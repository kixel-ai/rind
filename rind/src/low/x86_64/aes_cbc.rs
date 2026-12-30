// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::aes::{AesDecKey, AesKey, AesKey128, AesKey192, AesKey256, HwDecKey, HwKey};
use super::cpu::HaveVaesForAesCbc;
use super::curve25519_ifma::Scratch;

/// Encrypts whole blocks in place in CBC mode, the first chained from `iv`.
pub(crate) fn encrypt(key: &AesKey, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
    match key {
        AesKey::Hw(key) => hw_encrypt(key, iv, blocks),
        AesKey::Vpaes(key) => key.cbc_encrypt(iv, blocks),
        AesKey::Nohw(key) => key.cbc_encrypt(iv, blocks),
    }
}

/// Decrypts whole blocks in place in CBC mode, the first chained from `iv`:
/// with an AES-NI key, from [`VAES_MIN_BLOCKS`] on VAES where the CPU has it,
/// otherwise with aws-lc's AES-NI routine.
pub(crate) fn decrypt(key: &AesDecKey, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
    match key {
        AesDecKey::Hw(key) => {
            if blocks.len() >= VAES_MIN_BLOCKS
                && let Some(token) = HaveVaesForAesCbc::check()
            {
                return vaes_decrypt(key, token, iv, blocks);
            }
            hw_decrypt(key, iv, blocks)
        }
        AesDecKey::Vpaes(key) => key.cbc_decrypt(iv, blocks),
        AesDecKey::Nohw(key) => key.cbc_decrypt(iv, blocks),
    }
}

/// Encrypts whole blocks in place in CBC mode with aws-lc's AES-NI routine.
fn hw_encrypt(key: &HwKey, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
    // SAFETY: the key is an encryption schedule and the slice holds whole blocks.
    unsafe { hw_encrypt_unchecked(key, iv, blocks) }
}

#[expect(
    clippy::arithmetic_side_effects,
    reason = "blocks is in memory, so its 16 * len bytes fit in usize"
)]
unsafe fn hw_encrypt_unchecked(key: &HwKey, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
    let io = blocks.as_mut_ptr().cast::<u8>();
    // SAFETY: the routine permits exact aliasing, including zero blocks.
    // The key proves AES-NI and SSSE3. The updated IV is discarded.
    unsafe {
        asm_call!(unsafe extern "sysv64" aes_hw_cbc_encrypt(
            io, io,
            16 * blocks.len(),
            key.as_aes_key(),
            &mut { *iv },
            1,
        ))
    }
}

/// The fewest blocks the VAES routine takes: its 256-bit loop takes sixteen
/// at a time, and below that it runs the AES-NI loops aws-lc's routine,
/// whose tails interleave more, runs at least as fast.
const VAES_MIN_BLOCKS: usize = 16;

/// Decrypts whole blocks in place in CBC mode with aws-lc's AES-NI routine.
fn hw_decrypt(key: &HwDecKey, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
    // SAFETY: the key is a decryption schedule and the slice holds whole blocks.
    unsafe { hw_decrypt_unchecked(key, iv, blocks) }
}

#[expect(
    clippy::arithmetic_side_effects,
    reason = "blocks is in memory, so its 16 * len bytes fit in usize"
)]
unsafe fn hw_decrypt_unchecked(key: &HwDecKey, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
    let io = blocks.as_mut_ptr().cast::<u8>();
    // SAFETY: the routine permits exact aliasing, including zero blocks.
    // The key proves AES-NI and SSSE3. The updated IV is discarded.
    unsafe {
        asm_call!(unsafe extern "sysv64" aes_hw_cbc_encrypt(
            io, io,
            16 * blocks.len(),
            key.as_aes_key(),
            &mut { *iv },
            0,
        ))
    }
}

/// Decrypts whole blocks in place in CBC mode with rind's VAES routine, on
/// the equivalent inverse cipher's schedule `key` holds.
fn vaes_decrypt(key: &HwDecKey, token: HaveVaesForAesCbc, iv: &[u8; 16], blocks: &mut [[u8; 16]]) {
    // The routine leaves the next IV here; CBC callers here start afresh.
    let mut ivec = *iv;
    match key {
        HwDecKey::Aes128(k) => vaes_decrypt_128(k, token, &mut ivec, blocks),
        HwDecKey::Aes192(k) => vaes_decrypt_192(k, token, &mut ivec, blocks),
        HwDecKey::Aes256(k) => vaes_decrypt_256(k, token, &mut ivec, blocks),
    }
}

#[inline(always)]
fn vaes_decrypt_128(
    key: &AesKey128,
    _: HaveVaesForAesCbc,
    iv: &mut [u8; 16],
    blocks: &mut [[u8; 16]],
) {
    // Its contract, `aesDecryptInvContract`, is VG's signature, scratch
    // included, though it touches none.
    let mut scratch = Scratch::<272>::new();
    // SAFETY: `key` is 256 readable bytes holding the equivalent inverse
    // cipher's 10-round schedule in its first 176; `iv`, `blocks`, and
    // `scratch` are distinct Rust objects of 16 bytes, `blocks.len()` blocks,
    // and 2176 bytes. The token proves AVX, AES-NI, AVX2, and VAES.
    unsafe {
        asm_call!(unsafe extern "sysv64" aes_cbc_decrypt_vaes(
            core::ptr::from_ref(key).cast(),
            10,
            iv,
            blocks.as_mut_ptr(),
            blocks.len(),
            scratch.as_mut_ptr(),
        ))
    }
}

#[inline(always)]
fn vaes_decrypt_192(
    key: &AesKey192,
    _: HaveVaesForAesCbc,
    iv: &mut [u8; 16],
    blocks: &mut [[u8; 16]],
) {
    let mut scratch = Scratch::<272>::new();
    // SAFETY: as `vaes_decrypt_128`, for the 12-round schedule in the first
    // 208 of `key`'s 256 readable bytes.
    unsafe {
        asm_call!(unsafe extern "sysv64" aes_cbc_decrypt_vaes(
            core::ptr::from_ref(key).cast(),
            12,
            iv,
            blocks.as_mut_ptr(),
            blocks.len(),
            scratch.as_mut_ptr(),
        ))
    }
}

#[inline(always)]
fn vaes_decrypt_256(
    key: &AesKey256,
    _: HaveVaesForAesCbc,
    iv: &mut [u8; 16],
    blocks: &mut [[u8; 16]],
) {
    let mut scratch = Scratch::<272>::new();
    // SAFETY: as `vaes_decrypt_128`, for the 14-round schedule in the first
    // 240 of `key`'s 256 readable bytes.
    unsafe {
        asm_call!(unsafe extern "sysv64" aes_cbc_decrypt_vaes(
            core::ptr::from_ref(key).cast(),
            14,
            iv,
            blocks.as_mut_ptr(),
            blocks.len(),
            scratch.as_mut_ptr(),
        ))
    }
}

/// rind's AES-CBC decryption on VAES and AVX2, of the `n` blocks at `data`
/// from the chaining value at `iv`, which it replaces with the last
/// ciphertext block, by the equivalent inverse cipher's schedule of `rounds`
/// rounds at `schedule`. It is the machine code of its Lean program,
/// `proofs/verified-garbage/RindIsa/X86_64/AesCbcVaes.lean`, which says how
/// it differs from pyca/verified-garbage's routine it follows.
#[unsafe(naked)]
unsafe extern "sysv64" fn aes_cbc_decrypt_vaes(
    schedule: *const [u8; 240],
    rounds: usize,
    iv: *mut [u8; 16],
    data: *mut [u8; 16],
    n: usize,
    scratch: *mut [u64; 272],
) {
    core::arch::naked_asm!(include_str!("aes_cbc_vaes.s"));
}

// It takes the System V ABI on every OS, since its text is aws-lc's ELF and
// Mach-O flavors, which read their arguments from its registers.
#[unsafe(naked)]
#[cfg_attr(
    target_vendor = "apple",
    unsafe(link_section = "__TEXT,__text_aes_cbc")
)]
unsafe extern "sysv64" fn aes_hw_cbc_encrypt(
    input: *const u8,
    output: *mut u8,
    len: usize,
    key: *const u8,
    ivec: *mut [u8; 16],
    enc: i32,
) {
    #[cfg(not(target_vendor = "apple"))]
    core::arch::naked_asm!(
        include_str!("aws_lc/aes_hw_cbc_encrypt.linux.s"),
        options(att_syntax),
    );
    #[cfg(target_vendor = "apple")]
    core::arch::naked_asm!(
        include_str!("aws_lc/aes_hw_cbc_encrypt.apple.s"),
        options(att_syntax),
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::low::x86_64::aes_nohw::NohwKey;
    use crate::low::x86_64::cpu::HaveSsse3;
    use crate::low::x86_64::vpaes_x86_64::{VpaesDecKey, VpaesKey};

    // Every other test sees only the path the CPU picks, so each path is
    // compared here with a model chaining single blocks, for each key size,
    // at lengths around aws-lc's eight-block loop and each of its tails, and
    // the VAES routine's sixteen-block loop and its eight- and one-block
    // tails. aws-lc's and the VAES routine's decryption run at every length
    // too, whichever the dispatch picks.
    #[test]
    fn paths_match() {
        let bytes = |n: usize, seed: u32| -> Vec<u8> {
            (0..n as u32)
                .map(|i| (i.wrapping_add(seed).wrapping_mul(0x9e3779b9) >> 24) as u8)
                .collect()
        };
        for (key_len, seed) in [16, 24, 32].into_iter().zip(1..) {
            let key = bytes(key_len, seed);
            let mut paths = vec![(
                AesKey::Nohw(NohwKey::new(&key)),
                AesDecKey::Nohw(NohwKey::new(&key)),
            )];
            if let Some(ssse3) = HaveSsse3::check() {
                paths.push((
                    AesKey::Vpaes(VpaesKey::new(&key, ssse3)),
                    AesDecKey::Vpaes(VpaesDecKey::new(&key, ssse3)),
                ));
            }
            let enc = AesKey::new(&key);
            if matches!(enc, AesKey::Hw(_)) {
                paths.push((enc, AesDecKey::new(&key)));
            }
            let model = NohwKey::new(&key);
            let iv: [u8; 16] = bytes(16, seed + 7).try_into().unwrap();
            for blocks in [
                0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 23, 24, 25, 31, 32, 33, 40, 47, 48, 75,
                257,
            ] {
                let what = format!("{key_len}-byte key, {blocks} blocks");
                let msg: Vec<[u8; 16]> = bytes(16 * blocks, blocks as u32).as_chunks().0.to_vec();
                let mut want = msg.clone();
                let mut prev = iv;
                for block in &mut want {
                    for (b, p) in block.iter_mut().zip(prev) {
                        *b ^= p;
                    }
                    *block = model.encrypt_block(block);
                    prev = *block;
                }

                for (i, (enc, dec)) in paths.iter().enumerate() {
                    let mut got = msg.clone();
                    encrypt(enc, &iv, &mut got);
                    assert_eq!(got, want, "{what}, path {i} encrypts");
                    decrypt(dec, &iv, &mut got);
                    assert_eq!(got, msg, "{what}, path {i} decrypts");
                    let AesDecKey::Hw(dec) = dec else { continue };
                    let mut got = want.clone();
                    hw_decrypt(dec, &iv, &mut got);
                    assert_eq!(got, msg, "{what}, aws-lc decrypts");
                    if let Some(token) = HaveVaesForAesCbc::check() {
                        let mut got = want.clone();
                        vaes_decrypt(dec, token, &iv, &mut got);
                        assert_eq!(got, msg, "{what}, VAES decrypts");
                    }
                }
            }
        }
    }

    // The VAES routine, for each key size, on a secret key, chaining value,
    // and data: its sixteen-block loop, its eight-block tail, and three
    // single blocks.
    #[test]
    #[ignore = "admin/ct-sde runs it under Intel SDE"]
    fn ct_sde_aes_cbc_vaes_avx2() {
        use crate::low::x86_64::adx_mux::tests::Rng;
        use crate::low::x86_64::ct_sde;
        let mut rng = Rng(ct_sde::seed());
        let token = HaveVaesForAesCbc::check().expect("VAES");
        let mut bytes = |n: usize| -> Vec<u8> { (0..n).map(|_| rng.next() as u8).collect() };
        for key_len in [16, 24, 32] {
            let key = bytes(key_len);
            let key = ct_sde::traced(|| AesDecKey::new(&key));
            let AesDecKey::Hw(key) = &key else {
                panic!("AES-NI");
            };
            let iv: [u8; 16] = bytes(16).try_into().unwrap();
            let mut blocks: Vec<[u8; 16]> = bytes(16 * 27).as_chunks().0.to_vec();
            ct_sde::traced(|| vaes_decrypt(key, token, &iv, &mut blocks));
        }
    }
}
