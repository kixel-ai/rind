// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::aes::{AesKey, HwKey};
use super::aes_gcm::xor;
use super::aes_nohw::NohwKey;
use super::cpu::HaveVaesForAes;
use super::curve25519_ifma::Scratch;
use super::ghash;
use super::vg::vg_aes_ctr_vaes::vg_aes_ctr_vaes;
use super::vpaes_x86_64::VpaesKey;
use crate::low::generic::ctr::{self, Ctr8, Ctr32};

/// XORs AES-CTR keystream into `inout`.
///
/// The counter blocks are `nonce` followed by the big-endian `counter`,
/// `counter + 1`, and so on, wrapping within 32 bits.
pub(crate) fn apply(key: &AesKey, nonce: &[u8; 12], counter: u32, inout: &mut [u8]) {
    match key {
        AesKey::Hw(key) => ctr::blocks(key, nonce, counter, inout),
        AesKey::Vpaes(key) => ctr::blocks(key, nonce, counter, inout),
        AesKey::Nohw(key) => ctr::blocks(key, nonce, counter, inout),
    }
}

/// XORs AES-CTR keystream into `inout` as [`apply`] does, from a counter that
/// may be secret: it never takes VG's routine, whose runs end where the counter
/// wraps.
pub(crate) fn apply_from_secret(key: &AesKey, nonce: &[u8; 12], counter: u32, inout: &mut [u8]) {
    match key {
        AesKey::Hw(key) => ctr::blocks(&FromSecret(key), nonce, counter, inout),
        AesKey::Vpaes(key) => ctr::blocks(key, nonce, counter, inout),
        AesKey::Nohw(key) => ctr::blocks(key, nonce, counter, inout),
    }
}

/// aws-lc's AES-NI routine at every length, whose steps do not depend on the
/// counter.
struct FromSecret<'a>(&'a HwKey);

impl Ctr32 for FromSecret<'_> {
    fn ctr32(&self, ivec: &[u8; 16], blocks: &mut [[u8; 16]]) {
        hw_ctr32(self.0, ivec, blocks)
    }
}

/// The fewest blocks VG's VAES routine takes: below them aws-lc's AES-NI
/// routine, with less to set up, is faster. On a Zen 3+ CPU and an Arrow Lake
/// P-core, AES-128 took aws-lc's 17-18% less time than VG's over 12 blocks and
/// 9-16% more over 16. An Arrow Lake E-core ran aws-lc's faster at every count
/// timed, up to 63.
const VG_MIN_BLOCKS: usize = 16;

impl Ctr32 for HwKey {
    fn ctr32(&self, ivec: &[u8; 16], blocks: &mut [[u8; 16]]) {
        if blocks.len() >= VG_MIN_BLOCKS
            && let Some(token) = HaveVaesForAes::check()
        {
            return vg_ctr32(self, token, ivec, blocks);
        }
        hw_ctr32(self, ivec, blocks)
    }
}

impl Ctr32 for VpaesKey {
    fn ctr32(&self, ivec: &[u8; 16], blocks: &mut [[u8; 16]]) {
        Self::ctr32(self, ivec, blocks)
    }
}

impl Ctr32 for NohwKey {
    fn ctr32(&self, ivec: &[u8; 16], blocks: &mut [[u8; 16]]) {
        Self::ctr32(self, ivec, blocks)
    }
}

/// XORs AES-CTR keystream into `inout` as [`apply`] does, but on 128-bit
/// vectors alone, eight blocks at a time. It costs less to set up than
/// aws-lc's routine, which made a 128-byte seal a tenth slower on Zen 3.
pub(super) fn apply_by8(key: &HwKey, nonce: &[u8; 12], counter: u32, inout: &mut [u8]) {
    ctr::by8(key, nonce, counter, inout)
}

impl Ctr8 for HwKey {
    #[expect(clippy::indexing_slicing, reason = "i < chunks.len()")]
    #[expect(
        clippy::needless_range_loop,
        reason = "by index, as the proofs' other loops are, for Aeneas"
    )]
    fn ctr8(&self, nonce: &[u8; 12], counter: u32, chunks: &mut [[u8; 128]]) {
        let mut counter = counter;
        for i in 0..chunks.len() {
            let block = counter_block(nonce, counter);
            // SAFETY: only a `HaveAesHardware` token builds `self`, which
            // proves AES-NI and SSSE3, and these are all its round keys.
            unsafe { xor_ctr8(&mut chunks[i], &block, self.all_round_keys()) };
            counter = counter.wrapping_add(8);
        }
    }
}

/// The counter block of `nonce` and the big-endian `counter`.
///
/// Two words, which the AES-NI blocks load as they were stored.
#[expect(
    clippy::unwrap_used,
    reason = "the 12-byte nonce splits into 8 and 4 bytes"
)]
#[inline(always)]
pub(super) fn counter_block(nonce: &[u8; 12], counter: u32) -> [u8; 16] {
    let lo = u64::from_le_bytes(nonce[..8].try_into().unwrap());
    let hi = u32::from_le_bytes(nonce[8..].try_into().unwrap());
    let hi = u64::from(hi) | u64::from(u32::from_le_bytes(counter.to_be_bytes())) << 32;
    (u128::from(lo) | u128::from(hi) << 64).to_le_bytes()
}

/// XORs keystream into at least the first `n` blocks of `data`, from the
/// counter block `y0`, which is any 16 bytes, on.
///
/// Up to three blocks run without the other two, which took a 32-byte seal
/// about 5% more time on Intel's cores.
#[expect(clippy::indexing_slicing, reason = "five blocks hold a chunk of three")]
#[inline(always)]
pub(super) fn xor_first(key: &HwKey, y0: &[u8; 16], n: usize, data: &mut [[u8; 16]; 5]) {
    // SAFETY: only a `HaveAesHardware` token builds `key`, which proves AES-NI
    // and SSSE3, and these are all its round keys.
    unsafe {
        if n <= 3 {
            let (threes, _) = data.as_chunks_mut::<3>();
            xor_ctr3(&mut threes[0], y0, key.all_round_keys());
        } else {
            xor_ctr5(data, y0, key.all_round_keys());
        }
    }
}

/// XORs an AES-CTR tail of fewer than 128 bytes in one pass of AES, over
/// three, five, or eight blocks.
///
/// The keystream is XORed into the tail where it lies. Copying the tail to
/// whole blocks and back stalled the 16-byte loads that follow such a copy,
/// which took a 65-byte seal up to half as long again.
pub(super) fn xor_tail(key: &HwKey, nonce: &[u8; 12], counter: u32, tail: &mut [u8]) {
    let first = counter_block(nonce, counter);
    if tail.len() <= 80 {
        let mut keystream = [[0u8; 16]; 5];
        xor_first(key, &first, tail.len().div_ceil(16), &mut keystream);
        xor_blocks(tail, &keystream);
    } else {
        let mut keystream = [0u8; 128];
        // SAFETY: only a `HaveAesHardware` token builds `key`, which proves
        // AES-NI and SSSE3, and these are all its round keys.
        unsafe { xor_ctr8(&mut keystream, &first, key.all_round_keys()) };
        let (blocks, _) = keystream.as_chunks::<16>();
        xor_blocks(tail, blocks);
    }
}

/// XORs `keystream` into `data`, whose last block may be partial.
#[expect(
    clippy::indexing_slicing,
    reason = "xor_tail passes at least as many blocks of keystream as of data"
)]
#[inline(always)]
fn xor_blocks(data: &mut [u8], keystream: &[[u8; 16]]) {
    let (blocks, tail) = data.as_chunks_mut::<16>();
    let whole = blocks.len();
    for i in 0..whole {
        blocks[i] = xor(&blocks[i], &keystream[i]);
    }
    if !tail.is_empty() {
        let last = ghash::load_partial(tail);
        ghash::store_partial(tail, xor(&last, &keystream[whole]));
    }
}

/// XORs AES-CTR keystream into three blocks: the encryption of `counter`, then
/// of `counter` with its last four bytes, a big-endian counter, incremented with
/// 32-bit wrapping.
///
/// # Safety
///
/// `round_keys` must be all of a key's, so 11, 13, or 15.
#[target_feature(enable = "aes,ssse3")]
#[inline(never)]
unsafe fn xor_ctr3(data: &mut [[u8; 16]; 3], counter: &[u8; 16], round_keys: &[[u8; 16]]) {
    let counter = u128::from_ne_bytes(*counter);
    // SAFETY: the target features are enabled. The block reads and writes the
    // 48 bytes of `data`, and reads the `16 * round_keys.len()` bytes of
    // `round_keys`, at least 11 blocks. It leaves some of xmm0 to xmm15
    // alone, but its proof's calling rule allows it all sixteen.
    unsafe {
        core::arch::asm!(
            // The rounds between the first and the last.
            "sub rcx, 2",
            // xmm9 reverses the bytes of each half, and xmm10 adds one to the
            // counter while they are reversed.
            "movabs r8, 0x0001020304050607",
            "movq xmm9, r8",
            "movabs r8, 0x08090a0b0c0d0e0f",
            "movq xmm8, r8",
            "punpcklqdq xmm9, xmm8",
            "mov r8d, 1",
            "movq xmm8, r8",
            "pxor xmm10, xmm10",
            "punpcklqdq xmm10, xmm8",
            "movq xmm0, rax",
            "movq xmm8, rdx",
            "punpcklqdq xmm0, xmm8",
            "movdqa xmm8, xmm0",
            "pshufb xmm8, xmm9",
            "paddd xmm8, xmm10",
            "movdqa xmm1, xmm8",
            "pshufb xmm1, xmm9",
            "paddd xmm8, xmm10",
            "movdqa xmm2, xmm8",
            "pshufb xmm2, xmm9",
            "movdqu xmm8, [rsi]",
            "pxor xmm0, xmm8",
            "pxor xmm1, xmm8",
            "pxor xmm2, xmm8",
            "2:",
            "add rsi, 16",
            "movdqu xmm8, [rsi]",
            "aesenc xmm0, xmm8",
            "aesenc xmm1, xmm8",
            "aesenc xmm2, xmm8",
            "sub rcx, 1",
            "jnz 2b",
            "movdqu xmm8, [rsi + 16]",
            "aesenclast xmm0, xmm8",
            "aesenclast xmm1, xmm8",
            "aesenclast xmm2, xmm8",
            "movdqu xmm8, [rdi]",
            "pxor xmm0, xmm8",
            "movdqu xmm8, [rdi + 16]",
            "pxor xmm1, xmm8",
            "movdqu xmm8, [rdi + 32]",
            "pxor xmm2, xmm8",
            "movdqu [rdi], xmm0",
            "movdqu [rdi + 16], xmm1",
            "movdqu [rdi + 32], xmm2",
            in("rdi") data.as_mut_ptr(),
            inout("rsi") round_keys.as_ptr() => _,
            inout("rcx") round_keys.len() => _,
            in("rax") counter as u64,
            in("rdx") (counter >> 64) as u64,
            out("r8") _,
            out("xmm0") _,
            out("xmm1") _,
            out("xmm2") _,
            out("xmm3") _,
            out("xmm4") _,
            out("xmm5") _,
            out("xmm6") _,
            out("xmm7") _,
            out("xmm8") _,
            out("xmm9") _,
            out("xmm10") _,
            out("xmm11") _,
            out("xmm12") _,
            out("xmm13") _,
            out("xmm14") _,
            out("xmm15") _,
            options(nostack),
        );
    }
}

/// XORs AES-CTR keystream into five blocks: the encryption of `counter`, then
/// of `counter` with its last four bytes, a big-endian counter, incremented with
/// 32-bit wrapping.
///
/// # Safety
///
/// `round_keys` must be all of a key's, so 11, 13, or 15.
#[target_feature(enable = "aes,ssse3")]
#[inline(never)]
unsafe fn xor_ctr5(data: &mut [[u8; 16]; 5], counter: &[u8; 16], round_keys: &[[u8; 16]]) {
    let counter = u128::from_ne_bytes(*counter);
    // SAFETY: the target features are enabled. The block reads and writes the
    // 80 bytes of `data`, and reads the `16 * round_keys.len()` bytes of
    // `round_keys`, at least 11 blocks. It leaves some of xmm0 to xmm15
    // alone, but its proof's calling rule allows it all sixteen.
    unsafe {
        core::arch::asm!(
            // The rounds between the first and the last.
            "sub rcx, 2",
            // xmm9 reverses the bytes of each half, and xmm10 adds one to the
            // counter while they are reversed.
            "movabs r8, 0x0001020304050607",
            "movq xmm9, r8",
            "movabs r8, 0x08090a0b0c0d0e0f",
            "movq xmm8, r8",
            "punpcklqdq xmm9, xmm8",
            "mov r8d, 1",
            "movq xmm8, r8",
            "pxor xmm10, xmm10",
            "punpcklqdq xmm10, xmm8",
            "movq xmm0, rax",
            "movq xmm8, rdx",
            "punpcklqdq xmm0, xmm8",
            "movdqa xmm8, xmm0",
            "pshufb xmm8, xmm9",
            "paddd xmm8, xmm10",
            "movdqa xmm1, xmm8",
            "pshufb xmm1, xmm9",
            "paddd xmm8, xmm10",
            "movdqa xmm2, xmm8",
            "pshufb xmm2, xmm9",
            "paddd xmm8, xmm10",
            "movdqa xmm3, xmm8",
            "pshufb xmm3, xmm9",
            "paddd xmm8, xmm10",
            "movdqa xmm4, xmm8",
            "pshufb xmm4, xmm9",
            "movdqu xmm8, [rsi]",
            "pxor xmm0, xmm8",
            "pxor xmm1, xmm8",
            "pxor xmm2, xmm8",
            "pxor xmm3, xmm8",
            "pxor xmm4, xmm8",
            "2:",
            "add rsi, 16",
            "movdqu xmm8, [rsi]",
            "aesenc xmm0, xmm8",
            "aesenc xmm1, xmm8",
            "aesenc xmm2, xmm8",
            "aesenc xmm3, xmm8",
            "aesenc xmm4, xmm8",
            "sub rcx, 1",
            "jnz 2b",
            "movdqu xmm8, [rsi + 16]",
            "aesenclast xmm0, xmm8",
            "aesenclast xmm1, xmm8",
            "aesenclast xmm2, xmm8",
            "aesenclast xmm3, xmm8",
            "aesenclast xmm4, xmm8",
            "movdqu xmm8, [rdi]",
            "pxor xmm0, xmm8",
            "movdqu xmm8, [rdi + 16]",
            "pxor xmm1, xmm8",
            "movdqu xmm8, [rdi + 32]",
            "pxor xmm2, xmm8",
            "movdqu xmm8, [rdi + 48]",
            "pxor xmm3, xmm8",
            "movdqu xmm8, [rdi + 64]",
            "pxor xmm4, xmm8",
            "movdqu [rdi], xmm0",
            "movdqu [rdi + 16], xmm1",
            "movdqu [rdi + 32], xmm2",
            "movdqu [rdi + 48], xmm3",
            "movdqu [rdi + 64], xmm4",
            in("rdi") data.as_mut_ptr(),
            inout("rsi") round_keys.as_ptr() => _,
            inout("rcx") round_keys.len() => _,
            in("rax") counter as u64,
            in("rdx") (counter >> 64) as u64,
            out("r8") _,
            out("xmm0") _,
            out("xmm1") _,
            out("xmm2") _,
            out("xmm3") _,
            out("xmm4") _,
            out("xmm5") _,
            out("xmm6") _,
            out("xmm7") _,
            out("xmm8") _,
            out("xmm9") _,
            out("xmm10") _,
            out("xmm11") _,
            out("xmm12") _,
            out("xmm13") _,
            out("xmm14") _,
            out("xmm15") _,
            options(nostack),
        );
    }
}

/// A copy of [`xor_ctr8`] with a symbol, under which `admin/prove` finds the
/// instructions it checks.
#[used]
static XOR_CTR8: unsafe fn(&mut [u8; 128], &[u8; 16], &[[u8; 16]]) = xor_ctr8;

/// XORs AES-CTR keystream into eight blocks: the encryption of `counter`, then
/// of `counter` with its last four bytes, a big-endian counter, incremented with
/// 32-bit wrapping.
///
/// # Safety
///
/// The CPU must have AES-NI and SSSE3, and `round_keys` must be all of a key's,
/// so 11, 13, or 15.
// Inlined, since a call adds up to 20% to sealing 128 bytes on Intel's E cores.
#[inline(always)]
unsafe fn xor_ctr8(data: &mut [u8; 128], counter: &[u8; 16], round_keys: &[[u8; 16]]) {
    let counter = u128::from_ne_bytes(*counter);
    // SAFETY: the caller checked AES-NI and SSSE3. The block reads and writes the
    // 128 bytes of `data`, and reads the `16 * round_keys.len()` bytes of
    // `round_keys`, at least 11 blocks. It leaves some of xmm0 to xmm15
    // alone, but its proof's calling rule allows it all sixteen.
    unsafe {
        core::arch::asm!(
            // The rounds between the first and the last.
            "sub rcx, 2",
            // xmm9 reverses the bytes of each half, and xmm10 adds one to the
            // counter while they are reversed.
            "movabs r8, 0x0001020304050607",
            "movq xmm9, r8",
            "movabs r8, 0x08090a0b0c0d0e0f",
            "movq xmm8, r8",
            "punpcklqdq xmm9, xmm8",
            "mov r8d, 1",
            "movq xmm8, r8",
            "pxor xmm10, xmm10",
            "punpcklqdq xmm10, xmm8",
            "movq xmm0, rax",
            "movq xmm8, rdx",
            "punpcklqdq xmm0, xmm8",
            "movdqa xmm8, xmm0",
            "pshufb xmm8, xmm9",
            "paddd xmm8, xmm10",
            "movdqa xmm1, xmm8",
            "pshufb xmm1, xmm9",
            "paddd xmm8, xmm10",
            "movdqa xmm2, xmm8",
            "pshufb xmm2, xmm9",
            "paddd xmm8, xmm10",
            "movdqa xmm3, xmm8",
            "pshufb xmm3, xmm9",
            "paddd xmm8, xmm10",
            "movdqa xmm4, xmm8",
            "pshufb xmm4, xmm9",
            "paddd xmm8, xmm10",
            "movdqa xmm5, xmm8",
            "pshufb xmm5, xmm9",
            "paddd xmm8, xmm10",
            "movdqa xmm6, xmm8",
            "pshufb xmm6, xmm9",
            "paddd xmm8, xmm10",
            "movdqa xmm7, xmm8",
            "pshufb xmm7, xmm9",
            "movdqu xmm8, [rsi]",
            "pxor xmm0, xmm8",
            "pxor xmm1, xmm8",
            "pxor xmm2, xmm8",
            "pxor xmm3, xmm8",
            "pxor xmm4, xmm8",
            "pxor xmm5, xmm8",
            "pxor xmm6, xmm8",
            "pxor xmm7, xmm8",
            "2:",
            "add rsi, 16",
            "movdqu xmm8, [rsi]",
            "aesenc xmm0, xmm8",
            "aesenc xmm1, xmm8",
            "aesenc xmm2, xmm8",
            "aesenc xmm3, xmm8",
            "aesenc xmm4, xmm8",
            "aesenc xmm5, xmm8",
            "aesenc xmm6, xmm8",
            "aesenc xmm7, xmm8",
            "sub rcx, 1",
            "jnz 2b",
            "movdqu xmm8, [rsi + 16]",
            "aesenclast xmm0, xmm8",
            "aesenclast xmm1, xmm8",
            "aesenclast xmm2, xmm8",
            "aesenclast xmm3, xmm8",
            "aesenclast xmm4, xmm8",
            "aesenclast xmm5, xmm8",
            "aesenclast xmm6, xmm8",
            "aesenclast xmm7, xmm8",
            "movdqu xmm8, [rdi]",
            "pxor xmm0, xmm8",
            "movdqu xmm8, [rdi + 16]",
            "pxor xmm1, xmm8",
            "movdqu xmm8, [rdi + 32]",
            "pxor xmm2, xmm8",
            "movdqu xmm8, [rdi + 48]",
            "pxor xmm3, xmm8",
            "movdqu xmm8, [rdi + 64]",
            "pxor xmm4, xmm8",
            "movdqu xmm8, [rdi + 80]",
            "pxor xmm5, xmm8",
            "movdqu xmm8, [rdi + 96]",
            "pxor xmm6, xmm8",
            "movdqu xmm8, [rdi + 112]",
            "pxor xmm7, xmm8",
            "movdqu [rdi], xmm0",
            "movdqu [rdi + 16], xmm1",
            "movdqu [rdi + 32], xmm2",
            "movdqu [rdi + 48], xmm3",
            "movdqu [rdi + 64], xmm4",
            "movdqu [rdi + 80], xmm5",
            "movdqu [rdi + 96], xmm6",
            "movdqu [rdi + 112], xmm7",
            in("rdi") data.as_mut_ptr(),
            inout("rsi") round_keys.as_ptr() => _,
            inout("rcx") round_keys.len() => _,
            in("rax") counter as u64,
            in("rdx") (counter >> 64) as u64,
            out("r8") _,
            out("xmm0") _,
            out("xmm1") _,
            out("xmm2") _,
            out("xmm3") _,
            out("xmm4") _,
            out("xmm5") _,
            out("xmm6") _,
            out("xmm7") _,
            out("xmm8") _,
            out("xmm9") _,
            out("xmm10") _,
            out("xmm11") _,
            out("xmm12") _,
            out("xmm13") _,
            out("xmm14") _,
            out("xmm15") _,
            options(nostack),
        );
    }
}

/// XORs counter-mode keystream into whole blocks with aws-lc's AES-NI
/// routine, the fastest without VAES or for fewer than [`VG_MIN_BLOCKS`].
///
/// The counter blocks are `ivec`, then `ivec` with its last four bytes, a
/// big-endian counter, incremented with 32-bit wrapping.
fn hw_ctr32(key: &HwKey, ivec: &[u8; 16], inout: &mut [[u8; 16]]) {
    // SAFETY: the typed key and block slice give the required layout and features.
    unsafe { hw_ctr32_unchecked(key, ivec, inout) }
}

unsafe fn hw_ctr32_unchecked(key: &HwKey, ivec: &[u8; 16], inout: &mut [[u8; 16]]) {
    let io = inout.as_mut_ptr().cast::<u8>();
    // SAFETY: `inout` is `inout.len()` readable and writable blocks, which
    // aws-lc allows to alias, and `key` an `AES_KEY`. Only a `HaveAesHardware`
    // token builds `key`, proving the AES-NI and SSE4.1 the routine uses. It
    // returns at once for zero blocks.
    unsafe {
        asm_call!(unsafe extern "sysv64" aes_hw_ctr32_encrypt_blocks(
            io, io,
            inout.len(),
            key.as_aes_key(),
            ivec,
        ))
    }
}

/// XORs counter-mode keystream into whole blocks with pyca/verified-garbage's
/// VAES routine on 256-bit vectors, as `hw_ctr32` does.
///
/// VG's routine increments all 128 bits of the counter block, so this calls
/// it on each run of blocks up to where the 32-bit counter wraps, starting
/// the next run at `ivec`'s first 12 bytes again. The counter is public, as
/// VG's constant-time theorem lets it be: a secret counter goes through
/// `apply_from_secret` instead.
fn vg_ctr32(key: &HwKey, token: HaveVaesForAes, ivec: &[u8; 16], mut inout: &mut [[u8; 16]]) {
    let ivec = u128::from_be_bytes(*ivec);
    let nonce = ivec & !u128::from(u32::MAX);
    let mut counter = ivec as u32;
    while !inout.is_empty() {
        let len = vg_run_len(counter, inout.len());
        let (run, rest) = inout.split_at_mut(len);
        let ctr = (nonce | u128::from(counter)).to_be_bytes();
        vg_ctr128(key, token, ctr, run);
        counter = counter.wrapping_add(len as u32);
        inout = rest;
    }
}

/// Number of blocks in the next run, up to the 32-bit wrap.
#[inline(always)]
fn vg_run_len(counter: u32, blocks: usize) -> usize {
    // 2^32 - counter blocks, which cannot wrap a u64.
    let to_wrap = usize::try_from(u64::from(!counter).wrapping_add(1)).unwrap_or(usize::MAX);
    blocks.min(to_wrap)
}

/// XORs one run of whole blocks with VG's 128-bit counter.
#[inline(always)]
fn vg_ctr128(key: &HwKey, _: HaveVaesForAes, mut ctr: [u8; 16], run: &mut [[u8; 16]]) {
    let (schedule, rounds) = key.vg_schedule();
    let mut scratch = Scratch::<272>::new();
    // SAFETY: `schedule` is 240 readable bytes holding the FIPS 197 key
    // schedule for `rounds` rounds, 10, 12, or 14 (`HwKey::vg_schedule`);
    // `ctr`, `run`, and `scratch` are distinct Rust objects of 16 bytes,
    // `run.len()` blocks, and 2176 bytes, none of which overlaps another,
    // `schedule`, or the stack below the return address. The token
    // proves the CPU has AVX, SSSE3, AES-NI, AVX2, and VAES.
    unsafe {
        asm_call!(unsafe extern "sysv64" vg_aes_ctr_vaes(
            schedule,
            rounds,
            &mut ctr,
            run.as_mut_ptr(),
            run.len(),
            scratch.as_mut_ptr(),
        ))
    }
}

// It takes the System V ABI on every OS, since its text is aws-lc's ELF and
// Mach-O flavors, which read their arguments from its registers.
#[unsafe(naked)]
#[cfg_attr(
    target_vendor = "apple",
    unsafe(link_section = "__TEXT,__text_aes_ctr")
)]
unsafe extern "sysv64" fn aes_hw_ctr32_encrypt_blocks(
    input: *const u8,
    output: *mut u8,
    blocks: usize,
    key: *const u8,
    ivec: *const [u8; 16],
) {
    #[cfg(not(target_vendor = "apple"))]
    core::arch::naked_asm!(
        include_str!("aws_lc/aes_hw_ctr32_encrypt_blocks.linux.s"),
        options(att_syntax),
    );
    #[cfg(target_vendor = "apple")]
    core::arch::naked_asm!(
        include_str!("aws_lc/aes_hw_ctr32_encrypt_blocks.apple.s"),
        options(att_syntax),
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::low::x86_64::cpu::{HaveAesHardware, HaveSsse3};

    /// VG's VAES routine.
    struct Vg<'a>(&'a HwKey, HaveVaesForAes);

    impl Ctr32 for Vg<'_> {
        fn ctr32(&self, ivec: &[u8; 16], blocks: &mut [[u8; 16]]) {
            vg_ctr32(self.0, self.1, ivec, blocks)
        }
    }

    // The ABI check of the three-, five- and eight-block functions, which hold
    // their assembly themselves.
    #[cfg(all(rind_abi_check, rind_std))]
    #[test]
    fn xor_ctr_blocks_keep_the_abi() {
        if HaveAesHardware::check().is_none() {
            return;
        }
        // SAFETY: the CPU has AES-NI and SSSE3, and each key has 11 round keys.
        unsafe {
            crate::low::abi::call!(unsafe xor_ctr3, &mut [[0; 16]; 3], &[1; 16], [[1; 16]; 11].as_slice());
            crate::low::abi::call!(unsafe xor_ctr5, &mut [[0; 16]; 5], &[1; 16], [[1; 16]; 11].as_slice());
            crate::low::abi::call!(unsafe xor_ctr8, &mut [0; 128], &[1; 16], [[1; 16]; 11].as_slice());
        }
    }

    // The three-, five- and eight-block functions XOR in the encryptions of
    // successive counter blocks, for each key size, from a counter whose
    // other twelve bytes are all ones, so a carry out of its 32 bits would
    // show, across the wrap.
    #[test]
    fn xor_ctr_blocks() {
        if HaveAesHardware::check().is_none() {
            return;
        }
        for key_len in [16, 24, 32] {
            let key: Vec<u8> = (0..key_len).map(|i| i as u8 * 7 + 1).collect();
            let aes_key = AesKey::new(&key);
            let AesKey::Hw(hw) = &aes_key else {
                unreachable!("HaveAesHardware")
            };
            for start in [0, 1, 0xff, 0xffff_fffb, u32::MAX] {
                let y0 = counter_block(&[0xff; 12], start);
                let data: [u8; 128] = core::array::from_fn(|i| (i * 3) as u8);
                let mut expected = data;
                for (i, block) in expected.as_chunks_mut::<16>().0.iter_mut().enumerate() {
                    let mut stream = [0xff; 16];
                    stream[12..].copy_from_slice(&start.wrapping_add(i as u32).to_be_bytes());
                    let stream = aes_key.encrypt_block(&stream);
                    for (b, k) in block.iter_mut().zip(stream) {
                        *b ^= k;
                    }
                }

                let input: [[u8; 16]; 5] =
                    core::array::from_fn(|i| data[16 * i..][..16].try_into().unwrap());
                for n in 0..=5 {
                    let mut got = input;
                    xor_first(hw, &y0, n, &mut got);
                    let ran = if n <= 3 { 48 } else { 80 };
                    let got = got.as_flattened();
                    assert_eq!(got[..ran], expected[..ran], "{key_len} {start:#x} {n}");
                    assert_eq!(got[ran..], data[ran..80], "{key_len} {start:#x} {n}");
                }

                let mut eight = [data];
                hw.ctr8(&[0xff; 12], start, &mut eight);
                assert_eq!(eight, [expected], "{key_len} {start:#x}");
            }
        }
    }

    // Exercise every tail both alone and after a full eight-block chunk.
    // The second starting counter wraps at the start of the second chunk.
    // Check the unused suffix too, to catch writes past the tail.
    #[test]
    fn by8_tails() {
        let (Some(_), Some(ssse3)) = (HaveAesHardware::check(), HaveSsse3::check()) else {
            return;
        };
        let nonce = [0xff; 12];
        let input: [u8; 256] = core::array::from_fn(|i| i as u8);
        for key_len in [16, 24, 32] {
            let key = &input[..key_len];
            let aes_key = AesKey::new(key);
            let AesKey::Hw(hw) = &aes_key else {
                unreachable!("the CPU has AES-NI")
            };
            let vpaes = VpaesKey::new(key, ssse3);
            for counter in [2, u32::MAX - 7] {
                let mut expected = input;
                ctr::blocks(&vpaes, &nonce, counter, &mut expected);
                for len in 0..=input.len() {
                    let mut got = input;
                    apply_by8(hw, &nonce, counter, &mut got[..len]);
                    assert_eq!(got[..len], expected[..len], "{key_len} {counter} {len}");
                    assert_eq!(got[len..], input[len..], "{key_len} {counter} {len}");

                    // GCM splits off the tail before calling apply_by8.
                    let mut got = input;
                    let (chunks, tail) = got[..len].as_chunks_mut::<128>();
                    apply_by8(hw, &nonce, counter, chunks.as_flattened_mut());
                    if !tail.is_empty() {
                        let next = counter.wrapping_add(8 * chunks.len() as u32);
                        xor_tail(hw, &nonce, next, tail);
                    }
                    assert_eq!(got[..len], expected[..len], "{key_len} {counter} {len}");
                    assert_eq!(got[len..], input[len..], "{key_len} {counter} {len}");
                }
            }
        }
    }

    // Compare aws-lc's AES-NI routine and VG's VAES routine where available
    // with vpaes for each key size. Exercise the 32-bit counter's wrap,
    // including a run that ends at it, at lengths that take aws-lc's
    // single-block shortcut, each of its tails, and VG's loop and tails.
    #[test]
    fn paths_match() {
        let (Some(_), Some(ssse3)) = (HaveAesHardware::check(), HaveSsse3::check()) else {
            return;
        };
        let bytes = |n: usize, seed: u32| -> Vec<u8> {
            (0..n as u32)
                .map(|i| (i.wrapping_add(seed).wrapping_mul(0x9e3779b9) >> 24) as u8)
                .collect()
        };
        for (key_len, seed) in [16, 24, 32].into_iter().zip(1..) {
            let key = bytes(key_len, seed);
            let aes_key = AesKey::new(&key);
            let AesKey::Hw(hw) = &aes_key else {
                unreachable!("the CPU has AES-NI")
            };
            let vpaes = VpaesKey::new(&key, ssse3);
            let nonce: [u8; 12] = bytes(12, seed).try_into().unwrap();
            for counter in [0, 1, u32::MAX - 15, u32::MAX - 3, u32::MAX] {
                for len in [
                    1, 15, 16, 17, 32, 48, 64, 80, 96, 112, 127, 128, 129, 255, 256, 257, 300, 511,
                    512, 513, 1000, 4113,
                ] {
                    let what = format!("{key_len}-byte key, counter {counter}, {len} bytes");
                    let mut want = bytes(len, counter);
                    ctr::blocks(&vpaes, &nonce, counter, &mut want);

                    let mut got = bytes(len, counter);
                    ctr::blocks(&FromSecret(hw), &nonce, counter, &mut got);
                    assert_eq!(got, want, "aws-lc, {what}");

                    if let Some(token) = HaveVaesForAes::check() {
                        let mut got = bytes(len, counter);
                        ctr::blocks(&Vg(hw, token), &nonce, counter, &mut got);
                        assert_eq!(got, want, "VG, {what}");
                    }
                }
            }
        }
    }

    // VG's VAES routine, for each key size, on a secret key, nonce, and
    // data, from a public counter: its sixteen-block loop and the tails
    // after it.
    #[test]
    #[ignore = "admin/ct-sde runs it under Intel SDE"]
    fn ct_sde_aes_ctr_vaes_avx2() {
        use crate::low::x86_64::adx_mux::tests::Rng;
        use crate::low::x86_64::ct_sde;
        let mut rng = Rng(ct_sde::seed());
        let token = HaveVaesForAes::check().expect("VAES");
        let mut bytes = |n: usize| -> Vec<u8> { (0..n).map(|_| rng.next() as u8).collect() };
        for key_len in [16, 24, 32] {
            let key = bytes(key_len);
            let key = ct_sde::traced(|| AesKey::new(&key));
            let AesKey::Hw(key) = &key else {
                panic!("AES-NI");
            };
            let mut ivec: [u8; 16] = bytes(16).try_into().unwrap();
            ivec[12..].copy_from_slice(&7u32.to_be_bytes());
            let mut blocks: Vec<[u8; 16]> = bytes(16 * 27).as_chunks().0.to_vec();
            ct_sde::traced(|| vg_ctr32(key, token, &ivec, &mut blocks));
        }
    }

    // The path a secret counter takes, on a CPU that has VAES. One run's
    // counter wraps partway through the message, where VG's routine would
    // split it.
    #[test]
    #[ignore = "admin/ct-sde runs it under Intel SDE"]
    fn ct_sde_aes_ctr_vaes_avx2_from_secret() {
        use crate::low::x86_64::adx_mux::tests::Rng;
        use crate::low::x86_64::ct_sde;
        let mut rng = Rng(ct_sde::seed());
        HaveVaesForAes::check().expect("VAES");
        let mut bytes = |n: usize| -> Vec<u8> { (0..n).map(|_| rng.next() as u8).collect() };
        let counter = if ct_sde::extreme() { u32::MAX - 4 } else { 7 };
        for key_len in [16, 24, 32] {
            let key = AesKey::new(&bytes(key_len));
            let nonce = bytes(12).try_into().unwrap();
            let mut msg = bytes(16 * 27 + 5);
            ct_sde::traced(|| apply_from_secret(&key, &nonce, counter, &mut msg));
        }
    }

    // Valgrind and BINSEC cannot run VG's VAES routine. Its leakage is VG's
    // proven contract, which `Rind.X86_64.VgAesCtrCt` imports; this checks the
    // Rust around it, which `admin/ct-binsec` stubs by that contract
    // (`CONTRACTS`), for each key size, on a secret key, nonce, and data, from
    // a public counter that wraps partway, so that it splits into two runs.
    // The key schedule's AES-NI instructions are stubbed by fresh secrets.
    #[test]
    #[ignore = "admin/ct-binsec runs it under BINSEC"]
    fn ct_binsec_aes_ctr_vaes() {
        use super::super::aes::{AesKey128, AesKey192, AesKey256};
        use crate::low::ct::into_secret;
        use crate::low::ct_binsec::{checked, length};

        let t = crate::low::force_vg_contracts();
        checked(|| {
            // One for every key, since the paths of each would multiply.
            let len = length(9);
            for key in [
                HwKey::Aes128(AesKey128::new(&into_secret([1; 16]), t.aes)),
                HwKey::Aes192(AesKey192::new(&into_secret([1; 24]), t.aes)),
                HwKey::Aes256(AesKey256::new(&into_secret([1; 32]), t.aes)),
            ] {
                let mut ivec = into_secret([2; 16]);
                ivec[12..].copy_from_slice(&(u32::MAX - 4).to_be_bytes());
                let mut blocks = into_secret([[3; 16]; 9]);
                vg_ctr32(&key, t.aes_ctr, &ivec, &mut blocks[..len]);
                core::hint::black_box(&blocks);
            }
        });
    }
}
