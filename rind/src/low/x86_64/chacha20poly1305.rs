// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! ChaCha20-Poly1305 in one pass: pyca/verified-garbage's AVX-512 IFMA
//! routines, imported by `admin/import-vg`, run at the lengths
//! `cpu::runs_vg` selects on CPUs with AVX-512 IFMA. Short messages use
//! the faster AVX2 routines on Intel, Zen 4, and Zen 5.
//! Where the selector declines IFMA, rind uses its structured copies of
//! aws-lc's `chacha20_poly1305_x86_64`, written by
//! `admin/chacha20poly1305-x86/generate`. It runs `seal_avx2` and
//! `open_avx2` with the AVX2 features, or `seal_sse` and `open_sse` with
//! SSE4.1. Without a one-pass routine, ChaCha20 and Poly1305 run in
//! separate passes.
//!
//! VG proves in Lean that its routines meet RFC 8439 and take the same
//! branches and memory addresses whatever the key, nonce, and data, but for
//! whether open authenticated, which its contract lets it reveal. Those
//! proofs are over its models of the instructions, which `admin/prove vg`
//! cosimulates. `proofs/Rind/X86_64/VgChaCha20Poly1305.lean` takes those
//! theorems as axioms about `seal_ifma` and `open_ifma`, and
//! `proofs/Rind/X86_64/ChaCha20Poly1305.lean` proves `seal` and `open`, and
//! the AEAD API above them, from them where VG's routines run.
//! `proofs/Rind/X86_64/ChaCha20Poly1305Asm.lean` proves on rind's extension
//! of VG's model that the four copies take the same branches and addresses
//! whatever the key, nonce, and data, but not yet that they compute RFC
//! 8439's seal and open. Their correctness rests on aws-lc's use and testing
//! in BoringSSL and aws-lc, and on keeping aws-lc's instructions but for the
//! deliberate changes ALGORITHMS.md lists, which `paths_match` checks
//! against separate ChaCha20 and Poly1305 passes at every length to 1472
//! bytes. The AAD hash each inlines is rind's restructured copy of aws-lc's
//! `poly_hash_ad_internal`, which `proofs/Rind/X86_64/PolyHashAdProof.lean`
//! proves on that model hashes the AAD as RFC 8439 does, in constant time.
//! rind tests every path against RFC 8439, Wycheproof, aws-lc-rs, and
//! separate ChaCha20 and Poly1305 passes.
//!
//! VG's routines zero their stack scratch before returning, which AGENTS.md
//! allows an imported proven routine: VG defines each routine with that
//! wipe, offers none without it, and its proofs are of the instructions as
//! emitted. Where they run, they outrun aws-lc's code with that cost included.

use super::cpu::{HaveAvx2, HaveIfmaForVgChaCha20Poly1305, HaveSse41};
use super::vg::vg_chacha20_poly1305_open_ifma::vg_chacha20_poly1305_open_ifma;
use super::vg::vg_chacha20_poly1305_seal_ifma::vg_chacha20_poly1305_seal_ifma;
use crate::low::generic::chacha20poly1305 as separate;
use crate::low::{Mcdt, ct_equal};

/// Encrypts `inout` in place, returning the tag over `aad` and the ciphertext.
pub(crate) fn seal(key: &[u8; 32], nonce: &[u8; 12], aad: &[u8], inout: &mut [u8]) -> [u8; 16] {
    match (
        HaveIfmaForVgChaCha20Poly1305::check_seal(inout.len()),
        HaveSse41::check(),
    ) {
        (Some(ifma), _) => seal_ifma(ifma, key, nonce, aad, inout),
        (None, Some(sse41)) => one_pass(sse41, HaveAvx2::check(), key, nonce, aad, inout, true),
        (None, None) => separate::seal(key, nonce, aad, inout),
    }
}

/// Decrypts `inout` in place, and returns whether `tag` is its tag over
/// `aad` and the ciphertext, a secret.
pub(crate) fn open(
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    inout: &mut [u8],
    tag: &[u8; 16],
) -> bool {
    match (
        HaveIfmaForVgChaCha20Poly1305::check_open(inout.len()),
        HaveSse41::check(),
    ) {
        (Some(ifma), _) => open_ifma(ifma, key, nonce, aad, inout, tag),
        (None, Some(sse41)) => ct_equal(
            &one_pass(sse41, HaveAvx2::check(), key, nonce, aad, inout, false),
            tag,
        ),
        (None, None) => separate::open(key, nonce, aad, inout, tag),
    }
}

// VG's routines hash with `vpmadd52luq` and `vpmuludq`, which Intel's MXCSR
// mitigation covers. They enter it themselves where they run those, and
// leave MXCSR as they set it, so each wrapper holds a restoring `Mcdt`:
// never inlined, holding it throughout, as `low::mcdt` requires.

#[inline(never)]
fn seal_ifma(
    _: HaveIfmaForVgChaCha20Poly1305,
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    inout: &mut [u8],
) -> [u8; 16] {
    let _mcdt = Mcdt::enter_restoring();
    let mut tag = [0u8; 16];
    let (data, len) = (inout.as_mut_ptr(), inout.len());
    // SAFETY: each pointer is to a distinct Rust object of the length the
    // routine reads or writes, none of which overlaps the stack below the
    // return address or wraps the address space, as no object does, and the
    // token proves AVX, AVX2, AVX-512 F and VL, and AVX512_IFMA.
    unsafe {
        asm_call!(unsafe extern "sysv64" vg_chacha20_poly1305_seal_ifma(key, nonce, aad.as_ptr(), aad.len(), data, len, &mut tag))
    };
    tag
}

/// As `open`, and zeroes `inout` when `tag` is not its tag.
#[inline(never)]
fn open_ifma(
    _: HaveIfmaForVgChaCha20Poly1305,
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    inout: &mut [u8],
    tag: &[u8; 16],
) -> bool {
    let _mcdt = Mcdt::enter_restoring();
    let (data, len) = (inout.as_mut_ptr(), inout.len());
    // SAFETY: as in `seal_ifma`.
    let valid = unsafe {
        asm_call!(unsafe extern "sysv64" vg_chacha20_poly1305_open_ifma(key, nonce, aad.as_ptr(), aad.len(), data, len, tag))
    };
    valid == 1
}

/// The copies' argument block, which they only read: aws-lc's
/// `chacha20_poly1305_open_data`, the first 48 bytes of its seal's, whose
/// `extra_in` the copies drop.
#[repr(C, align(16))]
struct Data {
    key: [u8; 32],
    counter: u32,
    nonce: [u8; 12],
}

fn one_pass(
    _: HaveSse41,
    avx2: Option<HaveAvx2>,
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    inout: &mut [u8],
    seal: bool,
) -> [u8; 16] {
    let data = Data {
        key: *key,
        // Block 0 keys Poly1305.
        counter: 0,
        nonce: *nonce,
    };
    let ptr = inout.as_mut_ptr();
    // SAFETY: `inout` is `inout.len()` readable and writable bytes, which the
    // routines allow to alias exactly, `aad` is `aad.len()` readable bytes,
    // and `data` is the block they read. The tokens prove SSSE3 and SSE4.1,
    // and AVX2 and BMI2 for the AVX2 halves.
    let tag: u128 = unsafe {
        match (seal, avx2) {
            (true, Some(_)) => {
                asm_call!(unsafe extern "sysv64" seal_avx2(ptr, ptr, inout.len(), aad.as_ptr(), aad.len(), &data))
            }
            (false, Some(_)) => {
                asm_call!(unsafe extern "sysv64" open_avx2(ptr, ptr, inout.len(), aad.as_ptr(), aad.len(), &data))
            }
            (true, None) => {
                asm_call!(unsafe extern "sysv64" seal_sse(ptr, ptr, inout.len(), aad.as_ptr(), aad.len(), &data))
            }
            (false, None) => {
                asm_call!(unsafe extern "sysv64" open_sse(ptr, ptr, inout.len(), aad.as_ptr(), aad.len(), &data))
            }
        }
    };
    tag.to_le_bytes()
}

/// The ChaCha20 constant, rotation masks, counter increments, and Poly1305
/// clamp, which the routines load across, then the masks keeping the first
/// 1 to 16 bytes of a block, which the seal routines load, at
/// `{chacha20_consts}+192`, as
/// `proofs/verified-garbage/RindIsa/X86_64/ChaCha20Poly1305.lean` lays them
/// out.
#[repr(C, align(64))]
struct Consts {
    chacha20: [u8; 192],
    and_masks: [u8; 256],
}

static CONSTS: Consts = Consts {
    chacha20: include!("aws_lc/chacha20_poly1305_x86_64.chacha20_consts.rs"),
    and_masks: include!("aws_lc/chacha20_poly1305_x86_64.and_masks.rs"),
};

// The routines take the System V ABI on every OS, since their text is
// aws-lc's, in ELF and Mach-O flavors, which read their arguments from its
// registers.

/// Defines a naked function running rind's structured copy of a half of
/// aws-lc's `chacha20_poly1305_seal` or `_open`,
/// `chacha20poly1305/<file>.<os>.s`, which
/// `proofs/verified-garbage/RindIsa/X86_64/ChaCha20Poly1305.lean` lays out
/// and `proofs/Rind/X86_64/ChaCha20Poly1305Asm.lean` proves constant-time.
/// It encrypts or decrypts `len` bytes from `input` to `out` under `data`'s
/// key, counter, and nonce, the counter 0, and returns the tag over the AAD
/// and the ciphertext, its first eight bytes in the low half. It returns the
/// tag in `rax` and `rdx` where aws-lc writes it to `data`, which spares it
/// reloading `data`'s address from its frame.
macro_rules! routine {
    ($(#[$doc:meta])* $name:ident, $file:literal) => {
        $(#[$doc])*
        #[unsafe(naked)]
        unsafe extern "sysv64" fn $name(
            out: *mut u8,
            input: *const u8,
            len: usize,
            aad: *const u8,
            aad_len: usize,
            data: *const Data,
        ) -> u128 {
            // aws-lc's alignment, which raises the section's on ELF but
            // would pad after the label on Mach-O, whose functions share
            // one, as `admin/import-aws-lc` says; and its CFI, which Apple's
            // flavor lacks.
            #[cfg(not(target_vendor = "apple"))]
            core::arch::naked_asm!(
                ".align 64",
                ".cfi_startproc",
                ".cfi_def_cfa rsp, 8",
                include_str!(concat!("chacha20poly1305/", $file, ".linux.s")),
                ".cfi_endproc",
                chacha20_consts = sym CONSTS,
                options(att_syntax),
            );
            #[cfg(target_vendor = "apple")]
            core::arch::naked_asm!(
                include_str!(concat!("chacha20poly1305/", $file, ".apple.s")),
                chacha20_consts = sym CONSTS,
                options(att_syntax),
            );
        }
    };
}

routine!(
    /// Seals with the AVX2 half, `sealAvx2` in Lean.
    seal_avx2,
    "seal_avx2"
);
routine!(
    /// Opens with the AVX2 half, `openAvx2` in Lean.
    open_avx2,
    "open_avx2"
);
routine!(
    /// Seals with the SSE4.1 half, `sealSse` in Lean.
    seal_sse,
    "seal_sse"
);
routine!(
    /// Opens with the SSE4.1 half, `openSse` in Lean.
    open_sse,
    "open_sse"
);

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::low::ct;
    use crate::low::x86_64::adx_mux::tests::Rng;
    use crate::low::x86_64::ct_sde;

    type Seal = fn(&[u8; 32], &[u8; 12], &[u8], &mut [u8]) -> [u8; 16];
    type Open = fn(&[u8; 32], &[u8; 12], &[u8], &mut [u8], &[u8; 16]) -> bool;

    /// Each one-pass path the CPU can run, by name.
    fn paths() -> Vec<(&'static str, Seal, Open)> {
        let mut paths: Vec<(&'static str, Seal, Open)> = Vec::new();
        if HaveIfmaForVgChaCha20Poly1305::check().is_some() {
            paths.push((
                "vg ifma",
                |key, nonce, aad, inout| {
                    let t = HaveIfmaForVgChaCha20Poly1305::check().unwrap();
                    seal_ifma(t, key, nonce, aad, inout)
                },
                |key, nonce, aad, inout, tag| {
                    let t = HaveIfmaForVgChaCha20Poly1305::check().unwrap();
                    open_ifma(t, key, nonce, aad, inout, tag)
                },
            ));
        }
        if HaveSse41::check().is_some() && HaveAvx2::check().is_some() {
            paths.push((
                "avx2",
                |key, nonce, aad, inout| {
                    let (sse41, avx2) = (HaveSse41::check().unwrap(), HaveAvx2::check());
                    one_pass(sse41, avx2, key, nonce, aad, inout, true)
                },
                |key, nonce, aad, inout, tag| {
                    let (sse41, avx2) = (HaveSse41::check().unwrap(), HaveAvx2::check());
                    ct_equal(&one_pass(sse41, avx2, key, nonce, aad, inout, false), tag)
                },
            ));
        }
        if HaveSse41::check().is_some() {
            paths.push((
                "sse4.1",
                |key, nonce, aad, inout| {
                    one_pass(
                        HaveSse41::check().unwrap(),
                        None,
                        key,
                        nonce,
                        aad,
                        inout,
                        true,
                    )
                },
                |key, nonce, aad, inout, tag| {
                    let sse41 = HaveSse41::check().unwrap();
                    ct_equal(&one_pass(sse41, None, key, nonce, aad, inout, false), tag)
                },
            ));
        }
        paths
    }

    // The CPU's fastest path hides the others from every other test, so each
    // path the CPU runs is checked against separate passes directly, under a
    // key `admin/ctgrind` keeps secret: every message length through the
    // AVX2 halves' first 512-byte loops and each of their four tails after
    // them (lengths 961 to 1472 sealing, 577 to 1087 opening), which takes
    // the SSE4.1 halves' 256-byte loops through each of their tails, AAD
    // lengths around aws-lc's 13-byte TLS case and its 16-byte blocks, on the
    // short paths (100 bytes) and the long ones (300 bytes for SSE4.1, 400
    // for AVX2), each inlining its own copy of the AAD hash, and longer
    // messages through VG's wider loops, and opening under a tag one bit off,
    // which VG's routine answers by zeroing the message. Valgrind hides
    // AVX-512, so ctgrind checks only the AVX2 and SSE4.1 routines, and
    // `ct_sde_chacha20poly1305` VG's.
    #[test]
    fn paths_match() {
        let mut key = core::array::from_fn(|i| i as u8);
        ct::secret_slice(&mut key);
        let nonce = core::array::from_fn(|i| (i * 7) as u8);
        let input: Vec<u8> = (0..16384 + 15).map(|i| (i * 13 + 5) as u8).collect();
        let lens = (0..=1472)
            .map(|len| (len, 13))
            .chain((0..=48).flat_map(|aad| [(100, aad), (300, aad), (400, aad)]))
            .chain([2047, 4097, 8191, 16384 + 15].map(|len| (len, 13)));
        let before = crate::low::mcdt::mxcsr();
        for (len, aad_len) in lens {
            let aad = &input[..aad_len];
            let mut sealed = input[..len].to_vec();
            let tag = ct::into_public(separate::seal(&key, &nonce, aad, &mut sealed));
            ct::public_slice(&mut sealed);
            for (path, seal, open) in paths() {
                let mut ours = input[..len].to_vec();
                let ours_tag = ct::into_public(seal(&key, &nonce, aad, &mut ours));
                ct::public_slice(&mut ours);
                assert_eq!(
                    ours_tag, tag,
                    "{path} seal tag, {len} bytes, {aad_len} of AAD"
                );
                assert_eq!(ours, sealed, "{path} seal, {len} bytes, {aad_len} of AAD");
                let valid = ct::into_public(open(&key, &nonce, aad, &mut ours, &tag));
                ct::public_slice(&mut ours);
                assert!(valid, "{path} open, {len} bytes, {aad_len} of AAD");
                assert_eq!(
                    ours,
                    input[..len],
                    "{path} open, {len} bytes, {aad_len} of AAD"
                );

                let mut wrong = tag;
                wrong[len % 16] ^= 1 << (len % 8);
                let mut forged = sealed.clone();
                let valid = ct::into_public(open(&key, &nonce, aad, &mut forged, &wrong));
                assert!(!valid, "{path} forged, {len} bytes, {aad_len} of AAD");
            }
        }
        // VG's routines set MXCSR's status flags where they hash with
        // vectors, which their wrappers undo.
        assert_eq!(crate::low::mcdt::mxcsr(), before);
    }

    // Exercise the public-length dispatch on both sides of every cutoff.
    #[test]
    fn dispatch_matches() {
        let key = [7u8; 32];
        let nonce = [9u8; 12];
        let input: Vec<u8> = (0..1100).map(|i| (i * 13 + 5) as u8).collect();
        for len in 0..=1100 {
            let mut sealed = input[..len].to_vec();
            let tag = separate::seal(&key, &nonce, b"aad", &mut sealed);
            let mut ours = input[..len].to_vec();
            assert_eq!(seal(&key, &nonce, b"aad", &mut ours), tag, "{len} bytes");
            assert_eq!(ours, sealed, "{len} bytes");
            assert!(open(&key, &nonce, b"aad", &mut ours, &tag), "{len} bytes");
            assert_eq!(ours, input[..len], "{len} bytes");
        }
    }

    // Intel SDE runs VG's routines, which valgrind cannot, under
    // `admin/ct-sde`, with a secret key, nonce, AAD, message, and tag,
    // sealing, then opening under the right tag and a wrong one, which only
    // the result may tell apart. The routines branch on the lengths, which
    // are public, so these take the short and long AAD paths and each
    // message path: a partial block, the one-block-group and the four-group
    // loops with tails, a run long enough for the widest loop, and open's
    // AVX-512 VL body for 449 to 639 bytes, whole blocks and with a tail.
    #[test]
    #[ignore = "admin/ct-sde runs it under Intel SDE"]
    fn ct_sde_chacha20poly1305() {
        let t = HaveIfmaForVgChaCha20Poly1305::check().expect("AVX512_IFMA");
        let mut rng = Rng(ct_sde::seed());
        let mut bytes = |n| (0..n).map(|_| rng.next() as u8).collect::<Vec<u8>>();
        let key = bytes(32).try_into().unwrap();
        let nonce = bytes(12).try_into().unwrap();
        let wrong = bytes(16).try_into().unwrap();
        for (aad_len, msg_len) in [
            (0, 0),
            (13, 9),
            (5, 64),
            (29, 300),
            (13, 512),
            (7, 601),
            (13, 1350),
            (77, 4097),
        ] {
            let aad = bytes(aad_len);
            let mut msg = bytes(msg_len);
            let tag = ct_sde::traced(|| seal_ifma(t, &key, &nonce, &aad, &mut msg));
            let mut forged = msg.clone();
            assert!(ct_sde::traced(|| open_ifma(
                t, &key, &nonce, &aad, &mut msg, &tag
            )));
            assert!(!ct_sde::traced(|| open_ifma(
                t,
                &key,
                &nonce,
                &aad,
                &mut forged,
                &wrong
            )));
        }
    }
}
#[cfg(test)]
mod sweep {
    use super::*;
    use std::time::Instant;

    /// Throwaway: VG's IFMA seal and open time over aws-lc's AVX2 one-pass
    /// time, as `seal` and `open` call them, best of 150 blocks of 100 calls,
    /// interleaved. Open copies the ciphertext in first on both sides.
    #[test]
    fn sweep_ifma_vs_aws_lc() {
        let (Some(ifma), Some(sse41), Some(avx2)) = (
            HaveIfmaForVgChaCha20Poly1305::check(),
            HaveSse41::check(),
            HaveAvx2::check(),
        ) else {
            println!("sweep cp: no IFMA");
            return;
        };
        let key = [7u8; 32];
        let nonce = [9u8; 12];
        for aad in [&[1u8; 13][..], &[1u8; 32][..]] {
            let mut lens: Vec<usize> = (0..=1728).step_by(32).collect();
            lens.extend([
                321, 352, 448, 449, 480, 481, 512, 513, 576, 577, 704, 705, 736, 737, 768, 769,
                799, 800, 831, 832, 864, 865, 896, 897, 960, 961, 992, 1024, 1087, 1088, 1089,
                1152, 1200, 1400, 1408, 1472, 1536, 1600, 1601, 1664, 1728, 2048,
            ]);
            lens.extend([1350, 4096, 8192, 16384]);
            lens.sort_unstable();
            lens.dedup();
            for len in lens {
                let mut buf = vec![3u8; len];
                let mut ct = buf.clone();
                let tag = seal_ifma(ifma, &key, &nonce, &aad, &mut ct);
                let time = |f: &mut dyn FnMut()| {
                    let t = Instant::now();
                    for _ in 0..100 {
                        f();
                    }
                    t.elapsed().as_nanos() as f64 / 100.0
                };
                let (mut sv, mut sk, mut ov, mut ok) = (f64::MAX, f64::MAX, f64::MAX, f64::MAX);
                for _ in 0..150 {
                    sv = sv.min(time(&mut || {
                        core::hint::black_box(seal_ifma(
                            ifma,
                            &key,
                            &nonce,
                            &aad,
                            core::hint::black_box(&mut buf),
                        ));
                    }));
                    sk = sk.min(time(&mut || {
                        core::hint::black_box(one_pass(
                            sse41,
                            Some(avx2),
                            &key,
                            &nonce,
                            &aad,
                            core::hint::black_box(&mut buf),
                            true,
                        ));
                    }));
                    ov = ov.min(time(&mut || {
                        buf.copy_from_slice(&ct);
                        assert!(open_ifma(
                            ifma,
                            &key,
                            &nonce,
                            &aad,
                            core::hint::black_box(&mut buf),
                            &tag
                        ));
                    }));
                    ok = ok.min(time(&mut || {
                        buf.copy_from_slice(&ct);
                        let t = one_pass(
                            sse41,
                            Some(avx2),
                            &key,
                            &nonce,
                            &aad,
                            core::hint::black_box(&mut buf),
                            false,
                        );
                        assert!(ct_equal(&t, &tag));
                    }));
                }
                println!(
                    "sweep cp {} {len} seal vg={sv:.1} awslc={sk:.1} r={:.3} open vg={ov:.1} awslc={ok:.1} r={:.3}",
                    aad.len(),
                    sv / sk,
                    ov / ok
                );
            }
        }
    }
}
