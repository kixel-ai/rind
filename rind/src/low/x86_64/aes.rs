// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
//
// References:
// - https://iacr.org/archive/fse2009/56650054/56650054.pdf (or)
// - https://www.intel.com/content/dam/doc/white-paper/advanced-encryption-standard-new-instructions-set-paper.pdf

use core::arch::x86_64::*;
use core::mem::size_of;

use super::aes_nohw::NohwKey;
use super::cpu::{HaveAesHardware, HaveSsse3};
use super::vpaes_x86_64::{VpaesDecKey, VpaesKey};
use crate::low;

// Keep all-zero valid when drop wipes the whole enum.
#[repr(u8)]
#[derive(Clone)]
pub(crate) enum AesKey {
    /// AES-NI's, which the key picks when the CPU has AES-NI and PCLMULQDQ.
    Hw(HwKey),
    /// SSSE3's, without AES-NI.
    Vpaes(VpaesKey),
    /// SSE2's, which the key picks when the CPU also lacks SSSE3.
    Nohw(NohwKey),
}

impl AesKey {
    // Let the fixed-size callers specialize the key-length match.
    #[inline(always)]
    /// Expands `key`, which must be 16, 24, or 32 bytes.
    #[expect(
        clippy::unwrap_used,
        reason = "each arm's match on key.len() fixes the array length"
    )]
    pub(crate) fn new(key: &[u8]) -> Self {
        match (key.len(), HaveAesHardware::check(), HaveSsse3::check()) {
            (16, Some(token), _) => Self::Hw(HwKey::Aes128(AesKey128::new(
                key.try_into().unwrap(),
                token,
            ))),
            (24, Some(token), _) => Self::Hw(HwKey::Aes192(AesKey192::new(
                key.try_into().unwrap(),
                token,
            ))),
            (32, Some(token), _) => Self::Hw(HwKey::Aes256(AesKey256::new(
                key.try_into().unwrap(),
                token,
            ))),
            (16 | 24 | 32, None, Some(token)) => Self::Vpaes(VpaesKey::new(key, token)),
            (16 | 24 | 32, None, None) => Self::Nohw(NohwKey::new(key)),
            _ => unreachable!("callers check the AES key length"),
        }
    }

    /// Encrypts one block.
    #[must_use]
    #[inline]
    pub(crate) fn encrypt_block(&self, block: &[u8; 16]) -> [u8; 16] {
        // Every key writes this one block. Returning a block from each arm costs a
        // copy, whose reload adds over a tenth to QUIC's header protection.
        let mut out = [0; 16];
        match self {
            // SAFETY: only a `HaveAesHardware` token builds the round keys.
            Self::Hw(HwKey::Aes128(key)) => unsafe {
                aes128_encrypt(&mut out, block, &key.round_keys)
            },
            // SAFETY: as above.
            Self::Hw(HwKey::Aes192(key)) => unsafe {
                aes192_encrypt(&mut out, block, &key.round_keys)
            },
            // SAFETY: as above.
            Self::Hw(HwKey::Aes256(key)) => unsafe {
                aes256_encrypt(&mut out, block, &key.round_keys)
            },
            Self::Vpaes(key) => out = key.encrypt_block(block),
            Self::Nohw(key) => out = key.encrypt_block(block),
        }
        out
    }

    /// The key's length in bytes, 16, 24, or 32.
    pub(crate) fn key_len(&self) -> usize {
        match self {
            Self::Hw(key) => key.key_len(),
            Self::Vpaes(key) => key.key_len(),
            Self::Nohw(key) => key.key_len(),
        }
    }
}

impl Drop for AesKey {
    fn drop(&mut self) {
        low::zeroise_value(self);
    }
}

// SAFETY: all-zero is the `Hw` variant, at tag zero, of an all-zero key.
unsafe impl low::generic::zeroise::Zeroable for AesKey {}

/// An AES key that decrypts, on the path [`AesKey`] picks for the CPU.
#[repr(u8)]
pub(crate) enum AesDecKey {
    Hw(HwDecKey),
    Vpaes(VpaesDecKey),
    Nohw(NohwKey),
}

impl AesDecKey {
    /// Expands `key`, which must be 16, 24, or 32 bytes.
    #[expect(
        clippy::unwrap_used,
        reason = "each arm's match on key.len() fixes the array length"
    )]
    pub(crate) fn new(key: &[u8]) -> Self {
        match (key.len(), HaveAesHardware::check(), HaveSsse3::check()) {
            (16, Some(token), _) => Self::Hw(HwDecKey::Aes128(
                AesKey128::new(key.try_into().unwrap(), token).inverse(),
            )),
            (24, Some(token), _) => Self::Hw(HwDecKey::Aes192(
                AesKey192::new(key.try_into().unwrap(), token).inverse(),
            )),
            (32, Some(token), _) => Self::Hw(HwDecKey::Aes256(
                AesKey256::new(key.try_into().unwrap(), token).inverse(),
            )),
            (16 | 24 | 32, None, Some(token)) => Self::Vpaes(VpaesDecKey::new(key, token)),
            (16 | 24 | 32, None, None) => Self::Nohw(NohwKey::new(key)),
            _ => unreachable!("callers check the AES key length"),
        }
    }

    #[inline]
    pub(crate) fn decrypt_block(&self, inout: &mut [u8; 16]) {
        match self {
            // SAFETY: only a `HaveAesHardware` token builds the round keys.
            Self::Hw(HwDecKey::Aes128(key)) => unsafe {
                aes128_decrypt(inout, &{ *inout }, &key.round_keys)
            },
            // SAFETY: as above.
            Self::Hw(HwDecKey::Aes192(key)) => unsafe {
                aes192_decrypt(inout, &{ *inout }, &key.round_keys)
            },
            // SAFETY: as above.
            Self::Hw(HwDecKey::Aes256(key)) => unsafe {
                aes256_decrypt(inout, &{ *inout }, &key.round_keys)
            },
            Self::Vpaes(key) => key.decrypt_block(inout),
            Self::Nohw(key) => key.decrypt_block(inout),
        }
    }
}

impl Drop for AesDecKey {
    fn drop(&mut self) {
        low::zeroise_value(self);
    }
}

// SAFETY: all-zero is the `Hw` variant, at tag zero, of an all-zero key.
unsafe impl low::generic::zeroise::Zeroable for AesDecKey {}

/// AES-NI round keys for the equivalent inverse cipher, FIPS 197 section
/// 5.3.5, which only a `HaveAesHardware` token builds: the encryption round
/// keys reversed, all but the outer two through InvMixColumns, laid out as
/// aws-lc's `aes_hw_set_decrypt_key` writes them.
pub(crate) enum HwDecKey {
    Aes128(AesKey128),
    Aes192(AesKey192),
    Aes256(AesKey256),
}

impl HwDecKey {
    /// The equivalent inverse cipher's key schedule in the first
    /// `16 * (rounds + 1)` of these 240 bytes, and the number of rounds, 10,
    /// 12, or 14.
    pub(crate) fn schedule(&self) -> (*const [u8; 240], usize) {
        let rounds = match self {
            Self::Aes128(_) => 10,
            Self::Aes192(_) => 12,
            Self::Aes256(_) => 14,
        };
        (self.as_aes_key().cast(), rounds)
    }

    /// This key as BoringSSL's `AES_KEY`, for its CBC decryption.
    pub(crate) fn as_aes_key(&self) -> *const u8 {
        match self {
            Self::Aes128(a128) => (a128 as *const AesKey128).cast(),
            Self::Aes192(a192) => (a192 as *const AesKey192).cast(),
            Self::Aes256(a256) => (a256 as *const AesKey256).cast(),
        }
    }
}

/// A key for AES-NI.
#[derive(Clone)]
pub(crate) enum HwKey {
    Aes128(AesKey128),
    Aes192(AesKey192),
    Aes256(AesKey256),
}

impl HwKey {
    /// The key's length in bytes, 16, 24, or 32.
    pub(crate) fn key_len(&self) -> usize {
        match self {
            Self::Aes128(_) => 16,
            Self::Aes192(_) => 24,
            Self::Aes256(_) => 32,
        }
    }

    #[must_use]
    #[inline]
    pub(crate) fn encrypt_block(&self, block: &[u8; 16]) -> [u8; 16] {
        match self {
            Self::Aes128(a128) => a128.encrypt_block(block),
            Self::Aes192(a192) => a192.encrypt_block(block),
            Self::Aes256(a256) => a256.encrypt_block(block),
        }
    }

    pub(crate) fn round_keys(&self) -> ([u8; 16], &[[u8; 16]], [u8; 16]) {
        match self {
            Self::Aes128(a128) => (
                a128.round_keys[0],
                &a128.round_keys[1..10],
                a128.round_keys[10],
            ),
            Self::Aes192(a192) => (
                a192.round_keys[0],
                &a192.round_keys[1..12],
                a192.round_keys[12],
            ),
            Self::Aes256(a256) => (
                a256.round_keys[0],
                &a256.round_keys[1..14],
                a256.round_keys[14],
            ),
        }
    }

    /// All of the key's round keys: 11, 13, or 15.
    #[inline(always)]
    pub(crate) fn all_round_keys(&self) -> &[[u8; 16]] {
        match self {
            Self::Aes128(a128) => &a128.round_keys,
            Self::Aes192(a192) => &a192.round_keys,
            Self::Aes256(a256) => &a256.round_keys,
        }
    }

    /// This key as pyca/verified-garbage's AES routines take it: the 240
    /// bytes whose first `16 * (rounds + 1)` are the FIPS 197 key schedule,
    /// and the number of rounds, 10, 12, or 14.
    pub(crate) fn vg_schedule(&self) -> (*const [u8; 240], usize) {
        let rounds = match self {
            Self::Aes128(_) => 10,
            Self::Aes192(_) => 12,
            Self::Aes256(_) => 14,
        };
        (self.as_aes_key().cast(), rounds)
    }

    /// This key as BoringSSL's `AES_KEY`, for its AES-GCM kernels.
    pub(crate) fn as_aes_key(&self) -> *const u8 {
        match self {
            Self::Aes128(a128) => (a128 as *const AesKey128).cast(),
            Self::Aes192(a192) => (a192 as *const AesKey192).cast(),
            Self::Aes256(a256) => (a256 as *const AesKey256).cast(),
        }
    }

    #[target_feature(enable = "avx512f")]
    pub(crate) fn round_keys_512(&self) -> RoundKeys512 {
        match self {
            Self::Aes128(AesKey128 {
                round_keys: [a, b, c, d, e, f, g, h, i, j, k],
                ..
            }) => RoundKeys512::Aes128([
                broadcast_block(a),
                broadcast_block(b),
                broadcast_block(c),
                broadcast_block(d),
                broadcast_block(e),
                broadcast_block(f),
                broadcast_block(g),
                broadcast_block(h),
                broadcast_block(i),
                broadcast_block(j),
                broadcast_block(k),
            ]),
            Self::Aes192(a192) => {
                let mut rks = [_mm512_setzero_si512(); 13];
                for (out, rk) in rks.iter_mut().zip(&a192.round_keys) {
                    *out = broadcast_block(rk);
                }
                RoundKeys512::Aes192(rks)
            }
            Self::Aes256(AesKey256 {
                round_keys: [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o],
                ..
            }) => RoundKeys512::Aes256([
                broadcast_block(a),
                broadcast_block(b),
                broadcast_block(c),
                broadcast_block(d),
                broadcast_block(e),
                broadcast_block(f),
                broadcast_block(g),
                broadcast_block(h),
                broadcast_block(i),
                broadcast_block(j),
                broadcast_block(k),
                broadcast_block(l),
                broadcast_block(m),
                broadcast_block(n),
                broadcast_block(o),
            ]),
        }
    }
}

pub(crate) enum RoundKeys512 {
    Aes128([__m512i; 11]),
    Aes192([__m512i; 13]),
    Aes256([__m512i; 15]),
}

impl RoundKeys512 {
    pub(crate) fn split(&self) -> (__m512i, &[__m512i], __m512i) {
        match self {
            Self::Aes128(rks) => (rks[0], &rks[1..10], rks[10]),
            Self::Aes192(rks) => (rks[0], &rks[1..12], rks[12]),
            Self::Aes256(rks) => (rks[0], &rks[1..14], rks[14]),
        }
    }
}

/// An AES-128 key for AES-NI, which only a `HaveAesHardware` token builds.
///
/// Laid out as BoringSSL's `AES_KEY`: round key `i` at byte `16 * i`, and at
/// byte 240 the number of rounds less one, as AES-NI code counts them.
#[repr(C, align(16))]
#[derive(Clone)]
pub(crate) struct AesKey128 {
    round_keys: [[u8; 16]; 10 + 1],
    /// Opaque padding reserved by the `AES_KEY` assembly ABI.
    unused: [u8; 64],
    rounds: u32,
}

impl AesKey128 {
    #[expect(clippy::unwrap_used, reason = "the schedule has 15 round keys")]
    // Out of line, so that it writes the key in its place. Inlined, LLVM may
    // build the key aside and copy it, which adds about an eighth to the time.
    #[inline(never)]
    pub(crate) fn new(key: &[u8; 16], token: HaveAesHardware) -> Self {
        let mut schedule = [[0; 16]; 15];
        expand(&mut schedule, key, token);

        Self {
            round_keys: *schedule.first_chunk().unwrap(),
            unused: [0; 64],
            rounds: 9,
        }
    }

    #[must_use]
    #[inline]
    pub(crate) fn encrypt_block(&self, block: &[u8; 16]) -> [u8; 16] {
        let mut out = [0; 16];
        // SAFETY: only a `HaveAesHardware` token builds `self`.
        unsafe { aes128_encrypt(&mut out, block, &self.round_keys) };
        out
    }

    /// The inverse cipher's key, as [`HwDecKey`] holds it.
    fn inverse(&self) -> Self {
        let mut round_keys = [[0; 16]; 10 + 1];
        // SAFETY: only a `HaveAesHardware` token builds `self`.
        unsafe { aes128_invert(&mut round_keys, &self.round_keys) };
        Self {
            round_keys,
            unused: [0; 64],
            rounds: self.rounds,
        }
    }
}

/// An AES-192 key for AES-NI, which only a `HaveAesHardware` token builds.
///
/// Laid out as BoringSSL's `AES_KEY`, as [`AesKey128`] is.
#[repr(C, align(16))]
#[derive(Clone)]
pub(crate) struct AesKey192 {
    round_keys: [[u8; 16]; 12 + 1],
    /// Opaque padding reserved by the `AES_KEY` assembly ABI.
    unused: [u8; 32],
    rounds: u32,
}

impl AesKey192 {
    #[expect(clippy::unwrap_used, reason = "the schedule has 15 round keys")]
    // Out of line for the same reason as `AesKey128::new`.
    #[inline(never)]
    pub(crate) fn new(key: &[u8; 24], token: HaveAesHardware) -> Self {
        let mut schedule = [[0; 16]; 15];
        expand(&mut schedule, key, token);
        Self {
            round_keys: *schedule.first_chunk().unwrap(),
            unused: [0; 32],
            rounds: 11,
        }
    }

    #[must_use]
    #[inline]
    pub(crate) fn encrypt_block(&self, block: &[u8; 16]) -> [u8; 16] {
        let mut out = [0; 16];
        // SAFETY: only a `HaveAesHardware` token builds `self`.
        unsafe { aes192_encrypt(&mut out, block, &self.round_keys) };
        out
    }

    /// The inverse cipher's key, as [`HwDecKey`] holds it.
    fn inverse(&self) -> Self {
        let mut round_keys = [[0; 16]; 12 + 1];
        // SAFETY: only a `HaveAesHardware` token builds `self`.
        unsafe { aes192_invert(&mut round_keys, &self.round_keys) };
        Self {
            round_keys,
            unused: [0; 32],
            rounds: self.rounds,
        }
    }
}

#[target_feature(enable = "avx512f")]
fn broadcast_block(block: &[u8; 16]) -> __m512i {
    // SAFETY: the caller's feature token enables AVX-512 and `block` is a
    // complete round key.
    unsafe { _mm512_broadcast_i32x4(_mm_loadu_si128(block.as_ptr().cast())) }
}

/// An AES-256 key for AES-NI, which only a `HaveAesHardware` token builds.
///
/// Laid out as BoringSSL's `AES_KEY`, as [`AesKey128`] is.
#[repr(C, align(16))]
#[derive(Clone)]
pub(crate) struct AesKey256 {
    round_keys: [[u8; 16]; 14 + 1],
    rounds: u32,
}

const _: () = assert!(core::mem::offset_of!(AesKey128, rounds) == 240);
const _: () = assert!(core::mem::offset_of!(AesKey192, rounds) == 240);
const _: () = assert!(core::mem::offset_of!(AesKey256, rounds) == 240);
const _: () = assert!(size_of::<AesKey128>() == 256);
const _: () = assert!(size_of::<AesKey192>() == 256);
const _: () = assert!(size_of::<AesKey256>() == 256);

impl AesKey256 {
    // Out of line for the same reason as `AesKey128::new`.
    #[inline(never)]
    pub(crate) fn new(key: &[u8; 32], token: HaveAesHardware) -> Self {
        let mut schedule = [[0; 16]; 15];
        expand(&mut schedule, key, token);

        Self {
            round_keys: schedule,
            rounds: 13,
        }
    }

    #[must_use]
    #[inline]
    pub(crate) fn encrypt_block(&self, block: &[u8; 16]) -> [u8; 16] {
        let mut out = [0; 16];
        // SAFETY: only a `HaveAesHardware` token builds `self`.
        unsafe { aes256_encrypt(&mut out, block, &self.round_keys) };
        out
    }

    /// The inverse cipher's key, as [`HwDecKey`] holds it.
    fn inverse(&self) -> Self {
        let mut round_keys = [[0; 16]; 14 + 1];
        // SAFETY: only a `HaveAesHardware` token builds `self`.
        unsafe { aes256_invert(&mut round_keys, &self.round_keys) };
        Self {
            round_keys,
            rounds: self.rounds,
        }
    }
}

/// Expands a key of 16, 24, or 32 bytes into `schedule` as FIPS 197 section 5.2
/// does.
///
/// The round keys, 11, 13, or 15, come first, and what follows them is
/// unspecified.
#[expect(
    clippy::unwrap_used,
    reason = "each arm's match on key.len() fixes the array length"
)]
fn expand(schedule: &mut [[u8; 16]; 15], key: &[u8], _: HaveAesHardware) {
    match key.len() {
        // SAFETY: the token proves the CPU has AES-NI and SSSE3.
        16 => unsafe { aes128_expand(schedule, key.try_into().unwrap()) },
        // SAFETY: as above.
        24 => unsafe { aes192_expand(schedule, key.try_into().unwrap()) },
        // SAFETY: as above.
        32 => unsafe { aes256_expand(schedule, key.try_into().unwrap()) },
        _ => unreachable!("callers check the AES key length"),
    }
}

/// AES-128's round keys, the first 11 of `schedule`. The rest is left alone.
///
/// The instructions are those of pyca/verified-garbage's
/// `vg_aes_expand_key_scratch_aesni` (commit
/// c692639e134fb199aac147ef6883c4f064390d62), whose proof
/// `proofs/Rind/X86_64/AesNi.lean` reuses. Copyright (c) Individual
/// contributors, licensed Apache-2.0 OR BSD-3-Clause.
#[target_feature(enable = "aes,ssse3")]
#[inline(never)]
fn aes128_expand(schedule: &mut [[u8; 16]; 15], key: &[u8; 16]) {
    // SAFETY: the target features are enabled. The block reads the 16 bytes of
    // `key` and writes the first 176 of `schedule`'s 240.
    unsafe {
        core::arch::asm!(
            // Round constants 1 to 0x80, one in every word of each of xmm5 to xmm12.
            "pcmpeqd xmm5, xmm5",
            "psrld xmm5, 31",
            "movdqa xmm6, xmm5",
            "paddd xmm6, xmm6",
            "movdqa xmm7, xmm6",
            "paddd xmm7, xmm7",
            "movdqa xmm8, xmm7",
            "paddd xmm8, xmm8",
            "movdqa xmm9, xmm8",
            "paddd xmm9, xmm9",
            "movdqa xmm10, xmm9",
            "paddd xmm10, xmm10",
            "movdqa xmm11, xmm10",
            "paddd xmm11, xmm11",
            "movdqa xmm12, xmm11",
            "paddd xmm12, xmm12",
            // 0x1b in every word of xmm13, and 0x36 of xmm14.
            "movdqa xmm13, xmm5",
            "pxor xmm13, xmm6",
            "pxor xmm13, xmm8",
            "pxor xmm13, xmm9",
            "movdqa xmm14, xmm13",
            "paddd xmm14, xmm14",
            // xmm0 spreads word 3, rotated by a byte, to every word.
            "movabs rax, 0x0c0f0e0d0c0f0e0d",
            "movq xmm0, rax",
            "punpcklqdq xmm0, xmm0",
            "movdqu xmm1, [rdi]",
            "movdqu [rdx], xmm1",
            // Round key 1.
            "movdqa xmm3, xmm1",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm5",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 16], xmm1",
            // Round key 2.
            "movdqa xmm3, xmm1",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm6",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 32], xmm1",
            // Round key 3.
            "movdqa xmm3, xmm1",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm7",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 48], xmm1",
            // Round key 4.
            "movdqa xmm3, xmm1",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm8",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 64], xmm1",
            // Round key 5.
            "movdqa xmm3, xmm1",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm9",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 80], xmm1",
            // Round key 6.
            "movdqa xmm3, xmm1",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm10",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 96], xmm1",
            // Round key 7.
            "movdqa xmm3, xmm1",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm11",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 112], xmm1",
            // Round key 8.
            "movdqa xmm3, xmm1",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm12",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 128], xmm1",
            // Round key 9.
            "movdqa xmm3, xmm1",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm13",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 144], xmm1",
            // Round key 10.
            "movdqa xmm3, xmm1",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm14",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 160], xmm1",
            in("rdi") key.as_ptr(),
            in("rdx") schedule.as_mut_ptr(),
            out("rax") _,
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

/// AES-192's round keys, the first 13 of `schedule`. The rest is left alone.
///
/// The instructions are verified-garbage's, as [`aes128_expand`]'s are.
#[target_feature(enable = "aes,ssse3")]
#[inline(never)]
fn aes192_expand(schedule: &mut [[u8; 16]; 15], key: &[u8; 24]) {
    // SAFETY: the target features are enabled. The block reads the 24 bytes of
    // `key` and writes the first 208 of `schedule`'s 240.
    unsafe {
        core::arch::asm!(
            // Round constants 1 to 0x80, one in every word of each of xmm5 to xmm12.
            "pcmpeqd xmm5, xmm5",
            "psrld xmm5, 31",
            "movdqa xmm6, xmm5",
            "paddd xmm6, xmm6",
            "movdqa xmm7, xmm6",
            "paddd xmm7, xmm7",
            "movdqa xmm8, xmm7",
            "paddd xmm8, xmm8",
            "movdqa xmm9, xmm8",
            "paddd xmm9, xmm9",
            "movdqa xmm10, xmm9",
            "paddd xmm10, xmm10",
            "movdqa xmm11, xmm10",
            "paddd xmm11, xmm11",
            "movdqa xmm12, xmm11",
            "paddd xmm12, xmm12",
            // xmm0 spreads word 1, rotated by a byte, to every word.
            "movabs rax, 0x0407060504070605",
            "movq xmm0, rax",
            "punpcklqdq xmm0, xmm0",
            "movdqu xmm1, [rdi]",
            "movdqu xmm2, [rdi + 8]",
            "psrldq xmm2, 8",
            "movdqu [rdx], xmm1",
            "movdqu [rdx + 16], xmm2",
            // Words 6 to 11.
            "movdqa xmm3, xmm2",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm5",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 24], xmm1",
            "pshufd xmm3, xmm1, 0xff",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 4",
            "pxor xmm2, xmm4",
            "pxor xmm2, xmm3",
            "movdqu [rdx + 40], xmm2",
            // Words 12 to 17.
            "movdqa xmm3, xmm2",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm6",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 48], xmm1",
            "pshufd xmm3, xmm1, 0xff",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 4",
            "pxor xmm2, xmm4",
            "pxor xmm2, xmm3",
            "movdqu [rdx + 64], xmm2",
            // Words 18 to 23.
            "movdqa xmm3, xmm2",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm7",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 72], xmm1",
            "pshufd xmm3, xmm1, 0xff",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 4",
            "pxor xmm2, xmm4",
            "pxor xmm2, xmm3",
            "movdqu [rdx + 88], xmm2",
            // Words 24 to 29.
            "movdqa xmm3, xmm2",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm8",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 96], xmm1",
            "pshufd xmm3, xmm1, 0xff",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 4",
            "pxor xmm2, xmm4",
            "pxor xmm2, xmm3",
            "movdqu [rdx + 112], xmm2",
            // Words 30 to 35.
            "movdqa xmm3, xmm2",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm9",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 120], xmm1",
            "pshufd xmm3, xmm1, 0xff",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 4",
            "pxor xmm2, xmm4",
            "pxor xmm2, xmm3",
            "movdqu [rdx + 136], xmm2",
            // Words 36 to 41.
            "movdqa xmm3, xmm2",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm10",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 144], xmm1",
            "pshufd xmm3, xmm1, 0xff",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 4",
            "pxor xmm2, xmm4",
            "pxor xmm2, xmm3",
            "movdqu [rdx + 160], xmm2",
            // Words 42 to 47.
            "movdqa xmm3, xmm2",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm11",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 168], xmm1",
            "pshufd xmm3, xmm1, 0xff",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 4",
            "pxor xmm2, xmm4",
            "pxor xmm2, xmm3",
            "movdqu [rdx + 184], xmm2",
            // Words 48 to 51.
            "movdqa xmm3, xmm2",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm12",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 192], xmm1",
            in("rdi") key.as_ptr(),
            in("rdx") schedule.as_mut_ptr(),
            out("rax") _,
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

/// AES-256's 15 round keys.
///
/// The instructions are verified-garbage's, as [`aes128_expand`]'s are.
#[target_feature(enable = "aes,ssse3")]
#[inline(never)]
fn aes256_expand(schedule: &mut [[u8; 16]; 15], key: &[u8; 32]) {
    // SAFETY: the target features are enabled. The block reads the 32 bytes of
    // `key` and writes the 240 of `schedule`.
    unsafe {
        core::arch::asm!(
            // Round constants 1 to 0x80, one in every word of each of xmm5 to xmm12.
            "pcmpeqd xmm5, xmm5",
            "psrld xmm5, 31",
            "movdqa xmm6, xmm5",
            "paddd xmm6, xmm6",
            "movdqa xmm7, xmm6",
            "paddd xmm7, xmm7",
            "movdqa xmm8, xmm7",
            "paddd xmm8, xmm8",
            "movdqa xmm9, xmm8",
            "paddd xmm9, xmm9",
            "movdqa xmm10, xmm9",
            "paddd xmm10, xmm10",
            "movdqa xmm11, xmm10",
            "paddd xmm11, xmm11",
            "movdqa xmm12, xmm11",
            "paddd xmm12, xmm12",
            // xmm0 spreads word 3, rotated by a byte, to every word.
            "movabs rax, 0x0c0f0e0d0c0f0e0d",
            "movq xmm0, rax",
            "punpcklqdq xmm0, xmm0",
            "pxor xmm15, xmm15",
            "movdqu xmm1, [rdi]",
            "movdqu xmm2, [rdi + 16]",
            "movdqu [rdx], xmm1",
            "movdqu [rdx + 16], xmm2",
            // Round keys 2 and 3.
            "movdqa xmm3, xmm2",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm5",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 32], xmm1",
            "pshufd xmm3, xmm1, 0xff",
            "aesenclast xmm3, xmm15",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 4",
            "pxor xmm2, xmm4",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 8",
            "pxor xmm2, xmm4",
            "pxor xmm2, xmm3",
            "movdqu [rdx + 48], xmm2",
            // Round keys 4 and 5.
            "movdqa xmm3, xmm2",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm6",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 64], xmm1",
            "pshufd xmm3, xmm1, 0xff",
            "aesenclast xmm3, xmm15",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 4",
            "pxor xmm2, xmm4",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 8",
            "pxor xmm2, xmm4",
            "pxor xmm2, xmm3",
            "movdqu [rdx + 80], xmm2",
            // Round keys 6 and 7.
            "movdqa xmm3, xmm2",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm7",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 96], xmm1",
            "pshufd xmm3, xmm1, 0xff",
            "aesenclast xmm3, xmm15",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 4",
            "pxor xmm2, xmm4",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 8",
            "pxor xmm2, xmm4",
            "pxor xmm2, xmm3",
            "movdqu [rdx + 112], xmm2",
            // Round keys 8 and 9.
            "movdqa xmm3, xmm2",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm8",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 128], xmm1",
            "pshufd xmm3, xmm1, 0xff",
            "aesenclast xmm3, xmm15",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 4",
            "pxor xmm2, xmm4",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 8",
            "pxor xmm2, xmm4",
            "pxor xmm2, xmm3",
            "movdqu [rdx + 144], xmm2",
            // Round keys 10 and 11.
            "movdqa xmm3, xmm2",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm9",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 160], xmm1",
            "pshufd xmm3, xmm1, 0xff",
            "aesenclast xmm3, xmm15",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 4",
            "pxor xmm2, xmm4",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 8",
            "pxor xmm2, xmm4",
            "pxor xmm2, xmm3",
            "movdqu [rdx + 176], xmm2",
            // Round keys 12 and 13.
            "movdqa xmm3, xmm2",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm10",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 192], xmm1",
            "pshufd xmm3, xmm1, 0xff",
            "aesenclast xmm3, xmm15",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 4",
            "pxor xmm2, xmm4",
            "movdqa xmm4, xmm2",
            "pslldq xmm4, 8",
            "pxor xmm2, xmm4",
            "pxor xmm2, xmm3",
            "movdqu [rdx + 208], xmm2",
            // Round key 14.
            "movdqa xmm3, xmm2",
            "pshufb xmm3, xmm0",
            "aesenclast xmm3, xmm11",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 4",
            "pxor xmm1, xmm4",
            "movdqa xmm4, xmm1",
            "pslldq xmm4, 8",
            "pxor xmm1, xmm4",
            "pxor xmm1, xmm3",
            "movdqu [rdx + 224], xmm1",
            in("rdi") key.as_ptr(),
            in("rdx") schedule.as_mut_ptr(),
            out("rax") _,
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

/// The equivalent inverse cipher's AES-128 round keys, from the cipher's.
#[target_feature(enable = "aes")]
#[inline(never)]
fn aes128_invert(inverse: &mut [[u8; 16]; 11], round_keys: &[[u8; 16]; 11]) {
    // SAFETY: the target features are enabled. The block writes the 176
    // bytes of `inverse`, and reads as many of `round_keys`. It leaves some of
    // xmm0 to xmm15 alone, but its proof's calling rule allows it all sixteen.
    unsafe {
        core::arch::asm!(
            "movdqu xmm0, [rsi + 160]",
            "movdqu [rdi], xmm0",
            "movdqu xmm0, [rsi + 144]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 16], xmm0",
            "movdqu xmm0, [rsi + 128]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 32], xmm0",
            "movdqu xmm0, [rsi + 112]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 48], xmm0",
            "movdqu xmm0, [rsi + 96]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 64], xmm0",
            "movdqu xmm0, [rsi + 80]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 80], xmm0",
            "movdqu xmm0, [rsi + 64]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 96], xmm0",
            "movdqu xmm0, [rsi + 48]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 112], xmm0",
            "movdqu xmm0, [rsi + 32]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 128], xmm0",
            "movdqu xmm0, [rsi + 16]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 144], xmm0",
            "movdqu xmm0, [rsi]",
            "movdqu [rdi + 160], xmm0",
            in("rdi") inverse.as_mut_ptr(),
            in("rsi") round_keys.as_ptr(),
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

/// The equivalent inverse cipher's AES-192 round keys, from the cipher's.
#[target_feature(enable = "aes")]
#[inline(never)]
fn aes192_invert(inverse: &mut [[u8; 16]; 13], round_keys: &[[u8; 16]; 13]) {
    // SAFETY: the target features are enabled. The block writes the 208
    // bytes of `inverse`, and reads as many of `round_keys`. It leaves some of
    // xmm0 to xmm15 alone, but its proof's calling rule allows it all sixteen.
    unsafe {
        core::arch::asm!(
            "movdqu xmm0, [rsi + 192]",
            "movdqu [rdi], xmm0",
            "movdqu xmm0, [rsi + 176]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 16], xmm0",
            "movdqu xmm0, [rsi + 160]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 32], xmm0",
            "movdqu xmm0, [rsi + 144]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 48], xmm0",
            "movdqu xmm0, [rsi + 128]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 64], xmm0",
            "movdqu xmm0, [rsi + 112]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 80], xmm0",
            "movdqu xmm0, [rsi + 96]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 96], xmm0",
            "movdqu xmm0, [rsi + 80]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 112], xmm0",
            "movdqu xmm0, [rsi + 64]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 128], xmm0",
            "movdqu xmm0, [rsi + 48]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 144], xmm0",
            "movdqu xmm0, [rsi + 32]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 160], xmm0",
            "movdqu xmm0, [rsi + 16]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 176], xmm0",
            "movdqu xmm0, [rsi]",
            "movdqu [rdi + 192], xmm0",
            in("rdi") inverse.as_mut_ptr(),
            in("rsi") round_keys.as_ptr(),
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

/// The equivalent inverse cipher's AES-256 round keys, from the cipher's.
#[target_feature(enable = "aes")]
#[inline(never)]
fn aes256_invert(inverse: &mut [[u8; 16]; 15], round_keys: &[[u8; 16]; 15]) {
    // SAFETY: the target features are enabled. The block writes the 240
    // bytes of `inverse`, and reads as many of `round_keys`. It leaves some of
    // xmm0 to xmm15 alone, but its proof's calling rule allows it all sixteen.
    unsafe {
        core::arch::asm!(
            "movdqu xmm0, [rsi + 224]",
            "movdqu [rdi], xmm0",
            "movdqu xmm0, [rsi + 208]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 16], xmm0",
            "movdqu xmm0, [rsi + 192]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 32], xmm0",
            "movdqu xmm0, [rsi + 176]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 48], xmm0",
            "movdqu xmm0, [rsi + 160]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 64], xmm0",
            "movdqu xmm0, [rsi + 144]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 80], xmm0",
            "movdqu xmm0, [rsi + 128]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 96], xmm0",
            "movdqu xmm0, [rsi + 112]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 112], xmm0",
            "movdqu xmm0, [rsi + 96]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 128], xmm0",
            "movdqu xmm0, [rsi + 80]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 144], xmm0",
            "movdqu xmm0, [rsi + 64]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 160], xmm0",
            "movdqu xmm0, [rsi + 48]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 176], xmm0",
            "movdqu xmm0, [rsi + 32]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 192], xmm0",
            "movdqu xmm0, [rsi + 16]",
            "aesimc xmm0, xmm0",
            "movdqu [rdi + 208], xmm0",
            "movdqu xmm0, [rsi]",
            "movdqu [rdi + 224], xmm0",
            in("rdi") inverse.as_mut_ptr(),
            in("rsi") round_keys.as_ptr(),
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

/// Encrypts one block with AES-128.
#[target_feature(enable = "aes")]
#[inline(never)]
fn aes128_encrypt(out: &mut [u8; 16], block: &[u8; 16], round_keys: &[[u8; 16]; 11]) {
    let block = u128::from_ne_bytes(*block);
    // SAFETY: the target features are enabled. The block writes the 16 bytes
    // of `out`, and reads the 176 of `round_keys`. It leaves some of xmm0 to
    // xmm15 alone, but its proof's calling rule allows it all sixteen.
    unsafe {
        core::arch::asm!(
            "movq xmm0, rax",
            "movq xmm1, rcx",
            "punpcklqdq xmm0, xmm1",
            "movdqu xmm1, [rdx]",
            "pxor xmm0, xmm1",
            "movdqu xmm1, [rdx + 16]",
            "aesenc xmm0, xmm1",
            "movdqu xmm1, [rdx + 32]",
            "aesenc xmm0, xmm1",
            "movdqu xmm1, [rdx + 48]",
            "aesenc xmm0, xmm1",
            "movdqu xmm1, [rdx + 64]",
            "aesenc xmm0, xmm1",
            "movdqu xmm1, [rdx + 80]",
            "aesenc xmm0, xmm1",
            "movdqu xmm1, [rdx + 96]",
            "aesenc xmm0, xmm1",
            "movdqu xmm1, [rdx + 112]",
            "aesenc xmm0, xmm1",
            "movdqu xmm1, [rdx + 128]",
            "aesenc xmm0, xmm1",
            "movdqu xmm1, [rdx + 144]",
            "aesenc xmm0, xmm1",
            "movdqu xmm1, [rdx + 160]",
            "aesenclast xmm0, xmm1",
            "movdqu [rdi], xmm0",
            in("rdi") out.as_mut_ptr(),
            in("rdx") round_keys.as_ptr(),
            in("rax") block as u64,
            in("rcx") (block >> 64) as u64,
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

/// Encrypts one block with AES-192.
#[target_feature(enable = "aes")]
#[inline(never)]
fn aes192_encrypt(out: &mut [u8; 16], block: &[u8; 16], round_keys: &[[u8; 16]; 13]) {
    let block = u128::from_ne_bytes(*block);
    // SAFETY: the target features are enabled. The block writes the 16 bytes
    // of `out`, and reads the 208 of `round_keys`. It leaves some of xmm0 to
    // xmm15 alone, but its proof's calling rule allows it all sixteen.
    unsafe {
        core::arch::asm!(
            "movq xmm0, rax",
            "movq xmm1, rcx",
            "punpcklqdq xmm0, xmm1",
            "movdqu xmm1, [rdx]",
            "pxor xmm0, xmm1",
            "movdqu xmm1, [rdx + 16]",
            "aesenc xmm0, xmm1",
            "movdqu xmm1, [rdx + 32]",
            "aesenc xmm0, xmm1",
            "movdqu xmm1, [rdx + 48]",
            "aesenc xmm0, xmm1",
            "movdqu xmm1, [rdx + 64]",
            "aesenc xmm0, xmm1",
            "movdqu xmm1, [rdx + 80]",
            "aesenc xmm0, xmm1",
            "movdqu xmm1, [rdx + 96]",
            "aesenc xmm0, xmm1",
            "movdqu xmm1, [rdx + 112]",
            "aesenc xmm0, xmm1",
            "movdqu xmm1, [rdx + 128]",
            "aesenc xmm0, xmm1",
            "movdqu xmm1, [rdx + 144]",
            "aesenc xmm0, xmm1",
            "movdqu xmm1, [rdx + 160]",
            "aesenc xmm0, xmm1",
            "movdqu xmm1, [rdx + 176]",
            "aesenc xmm0, xmm1",
            "movdqu xmm1, [rdx + 192]",
            "aesenclast xmm0, xmm1",
            "movdqu [rdi], xmm0",
            in("rdi") out.as_mut_ptr(),
            in("rdx") round_keys.as_ptr(),
            in("rax") block as u64,
            in("rcx") (block >> 64) as u64,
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

/// Encrypts one block with AES-256.
#[target_feature(enable = "aes")]
#[inline(never)]
fn aes256_encrypt(out: &mut [u8; 16], block: &[u8; 16], round_keys: &[[u8; 16]; 15]) {
    let block = u128::from_ne_bytes(*block);
    // SAFETY: the target features are enabled. The block writes the 16 bytes
    // of `out`, and reads the 240 of `round_keys`. It leaves some of xmm0 to
    // xmm15 alone, but its proof's calling rule allows it all sixteen.
    unsafe {
        core::arch::asm!(
            "movq xmm0, rax",
            "movq xmm1, rcx",
            "punpcklqdq xmm0, xmm1",
            "movdqu xmm1, [rdx]",
            "pxor xmm0, xmm1",
            "movdqu xmm1, [rdx + 16]",
            "aesenc xmm0, xmm1",
            "movdqu xmm1, [rdx + 32]",
            "aesenc xmm0, xmm1",
            "movdqu xmm1, [rdx + 48]",
            "aesenc xmm0, xmm1",
            "movdqu xmm1, [rdx + 64]",
            "aesenc xmm0, xmm1",
            "movdqu xmm1, [rdx + 80]",
            "aesenc xmm0, xmm1",
            "movdqu xmm1, [rdx + 96]",
            "aesenc xmm0, xmm1",
            "movdqu xmm1, [rdx + 112]",
            "aesenc xmm0, xmm1",
            "movdqu xmm1, [rdx + 128]",
            "aesenc xmm0, xmm1",
            "movdqu xmm1, [rdx + 144]",
            "aesenc xmm0, xmm1",
            "movdqu xmm1, [rdx + 160]",
            "aesenc xmm0, xmm1",
            "movdqu xmm1, [rdx + 176]",
            "aesenc xmm0, xmm1",
            "movdqu xmm1, [rdx + 192]",
            "aesenc xmm0, xmm1",
            "movdqu xmm1, [rdx + 208]",
            "aesenc xmm0, xmm1",
            "movdqu xmm1, [rdx + 224]",
            "aesenclast xmm0, xmm1",
            "movdqu [rdi], xmm0",
            in("rdi") out.as_mut_ptr(),
            in("rdx") round_keys.as_ptr(),
            in("rax") block as u64,
            in("rcx") (block >> 64) as u64,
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

/// Decrypts one block with AES-128.
#[target_feature(enable = "aes")]
#[inline(never)]
fn aes128_decrypt(out: &mut [u8; 16], block: &[u8; 16], round_keys: &[[u8; 16]; 11]) {
    let block = u128::from_ne_bytes(*block);
    // SAFETY: the target features are enabled. The block writes the 16 bytes
    // of `out`, and reads the 176 of `round_keys`. It leaves some of xmm0 to
    // xmm15 alone, but its proof's calling rule allows it all sixteen.
    unsafe {
        core::arch::asm!(
            "movq xmm0, rax",
            "movq xmm1, rcx",
            "punpcklqdq xmm0, xmm1",
            "movdqu xmm1, [rdx]",
            "pxor xmm0, xmm1",
            "movdqu xmm1, [rdx + 16]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 32]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 48]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 64]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 80]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 96]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 112]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 128]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 144]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 160]",
            "aesdeclast xmm0, xmm1",
            "movdqu [rdi], xmm0",
            in("rdi") out.as_mut_ptr(),
            in("rdx") round_keys.as_ptr(),
            in("rax") block as u64,
            in("rcx") (block >> 64) as u64,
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

/// Decrypts one block with AES-192.
#[target_feature(enable = "aes")]
#[inline(never)]
fn aes192_decrypt(out: &mut [u8; 16], block: &[u8; 16], round_keys: &[[u8; 16]; 13]) {
    let block = u128::from_ne_bytes(*block);
    // SAFETY: the target features are enabled. The block writes the 16 bytes
    // of `out`, and reads the 208 of `round_keys`. It leaves some of xmm0 to
    // xmm15 alone, but its proof's calling rule allows it all sixteen.
    unsafe {
        core::arch::asm!(
            "movq xmm0, rax",
            "movq xmm1, rcx",
            "punpcklqdq xmm0, xmm1",
            "movdqu xmm1, [rdx]",
            "pxor xmm0, xmm1",
            "movdqu xmm1, [rdx + 16]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 32]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 48]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 64]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 80]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 96]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 112]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 128]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 144]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 160]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 176]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 192]",
            "aesdeclast xmm0, xmm1",
            "movdqu [rdi], xmm0",
            in("rdi") out.as_mut_ptr(),
            in("rdx") round_keys.as_ptr(),
            in("rax") block as u64,
            in("rcx") (block >> 64) as u64,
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

/// Decrypts one block with AES-256.
#[target_feature(enable = "aes")]
#[inline(never)]
fn aes256_decrypt(out: &mut [u8; 16], block: &[u8; 16], round_keys: &[[u8; 16]; 15]) {
    let block = u128::from_ne_bytes(*block);
    // SAFETY: the target features are enabled. The block writes the 16 bytes
    // of `out`, and reads the 240 of `round_keys`. It leaves some of xmm0 to
    // xmm15 alone, but its proof's calling rule allows it all sixteen.
    unsafe {
        core::arch::asm!(
            "movq xmm0, rax",
            "movq xmm1, rcx",
            "punpcklqdq xmm0, xmm1",
            "movdqu xmm1, [rdx]",
            "pxor xmm0, xmm1",
            "movdqu xmm1, [rdx + 16]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 32]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 48]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 64]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 80]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 96]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 112]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 128]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 144]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 160]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 176]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 192]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 208]",
            "aesdec xmm0, xmm1",
            "movdqu xmm1, [rdx + 224]",
            "aesdeclast xmm0, xmm1",
            "movdqu [rdi], xmm0",
            in("rdi") out.as_mut_ptr(),
            in("rdx") round_keys.as_ptr(),
            in("rax") block as u64,
            in("rcx") (block >> 64) as u64,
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

/// Read one round key without requiring an aligned reference.
#[inline]
pub(super) fn load_stored(block: &[u8; 16]) -> __m128i {
    // SAFETY: SSE2 is baseline and the array contains all 16 readable bytes.
    unsafe { _mm_loadu_si128(block.as_ptr().cast()) }
}

/// `v`'s bytes, the lowest first, as `_mm_storeu_si128` stores them.
#[inline]
pub(super) fn store(v: __m128i) -> [u8; 16] {
    // SAFETY: every x86_64 CPU has SSE2
    let (lo, hi) = unsafe {
        (
            _mm_cvtsi128_si64(v) as u64,
            _mm_cvtsi128_si64(_mm_unpackhi_epi64(v, v)) as u64,
        )
    };
    (u128::from(hi) << 64 | u128::from(lo)).to_le_bytes()
}

#[cfg(all(test, rind_abi_check, rind_std))]
#[test]
fn abi() {
    if HaveAesHardware::check().is_some() {
        // SAFETY: AES-NI and SSSE3 were checked above.
        unsafe {
            crate::low::abi::call!(unsafe aes128_expand, &mut [[0; 16]; 15], &[1; 16]);
            crate::low::abi::call!(unsafe aes128_invert, &mut [[0; 16]; 11], &[[1; 16]; 11]);
            crate::low::abi::call!(unsafe aes128_encrypt, &mut [0; 16], &[1; 16], &[[1; 16]; 11]);
            crate::low::abi::call!(unsafe aes128_decrypt, &mut [0; 16], &[1; 16], &[[1; 16]; 11]);
            crate::low::abi::call!(unsafe aes192_expand, &mut [[0; 16]; 15], &[1; 24]);
            crate::low::abi::call!(unsafe aes192_invert, &mut [[0; 16]; 13], &[[1; 16]; 13]);
            crate::low::abi::call!(unsafe aes192_encrypt, &mut [0; 16], &[1; 16], &[[1; 16]; 13]);
            crate::low::abi::call!(unsafe aes192_decrypt, &mut [0; 16], &[1; 16], &[[1; 16]; 13]);
            crate::low::abi::call!(unsafe aes256_expand, &mut [[0; 16]; 15], &[1; 32]);
            crate::low::abi::call!(unsafe aes256_invert, &mut [[0; 16]; 15], &[[1; 16]; 15]);
            crate::low::abi::call!(unsafe aes256_encrypt, &mut [0; 16], &[1; 16], &[[1; 16]; 15]);
            crate::low::abi::call!(unsafe aes256_decrypt, &mut [0; 16], &[1; 16], &[[1; 16]; 15]);
        }
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::low::ct::{into_public, into_secret};

    #[test]
    fn key_len() {
        for key in [&[0u8; 16][..], &[0u8; 24], &[0u8; 32]] {
            assert_eq!(AesKey::new(key).key_len(), key.len());
            if let Some(token) = HaveSsse3::check() {
                let vpaes = AesKey::Vpaes(VpaesKey::new(key, token));
                assert_eq!(vpaes.key_len(), key.len());
            }
            assert_eq!(AesKey::Nohw(NohwKey::new(key)).key_len(), key.len());
        }
    }

    fn to_u128(v: [u8; 16]) -> u128 {
        u128::from_le_bytes(v)
    }

    // these test vectors from FIPS-197 appendices A.1 - A.3.

    #[test]
    fn test_key_expansion_128() {
        let Some(token) = HaveAesHardware::check() else {
            return;
        };
        let context = AesKey128::new(
            &[
                0x2b, 0x7e, 0x15, 0x16, 0x28, 0xae, 0xd2, 0xa6, 0xab, 0xf7, 0x15, 0x88, 0x09, 0xcf,
                0x4f, 0x3c,
            ],
            token,
        );

        let expected = [
            0x2b7e1516_28aed2a6_abf71588_09cf4f3c,
            0xa0fafe17_88542cb1_23a33939_2a6c7605,
            0xf2c295f2_7a96b943_5935807a_7359f67f,
            0x3d80477d_4716fe3e_1e237e44_6d7a883b,
            0xef44a541_a8525b7f_b671253b_db0bad00,
            0xd4d1c6f8_7c839d87_caf2b8bc_11f915bc,
            0x6d88a37a_110b3efd_dbf98641_ca0093fd,
            0x4e54f70e_5f5fc9f3_84a64fb2_4ea6dc4f,
            0xead27321_b58dbad2_312bf560_7f8d292f,
            0xac7766f3_19fadc21_28d12941_575c006e,
            0xd014f9a8_c9ee2589_e13f0cc8_b6630ca6,
        ];

        for (i, expect) in expected.into_iter().enumerate() {
            assert_eq!(to_u128(context.round_keys[i]).swap_bytes(), expect);
        }
    }

    #[test]
    fn test_key_expansion_256() {
        let Some(token) = HaveAesHardware::check() else {
            return;
        };
        let context = AesKey256::new(
            &[
                0x60, 0x3d, 0xeb, 0x10, 0x15, 0xca, 0x71, 0xbe, 0x2b, 0x73, 0xae, 0xf0, 0x85, 0x7d,
                0x77, 0x81, 0x1f, 0x35, 0x2c, 0x07, 0x3b, 0x61, 0x08, 0xd7, 0x2d, 0x98, 0x10, 0xa3,
                0x09, 0x14, 0xdf, 0xf4,
            ],
            token,
        );

        let expected = [
            0x603deb10_15ca71be_2b73aef0_857d7781,
            0x1f352c07_3b6108d7_2d9810a3_0914dff4,
            0x9ba35411_8e6925af_a51a8b5f_2067fcde,
            0xa8b09c1a_93d194cd_be49846e_b75d5b9a,
            0xd59aecb8_5bf3c917_fee94248_de8ebe96,
            0xb5a9328a_2678a647_98312229_2f6c79b3,
            0x812c81ad_dadf48ba_24360af2_fab8b464,
            0x98c5bfc9_bebd198e_268c3ba7_09e04214,
            0x68007bac_b2df3316_96e939e4_6c518d80,
            0xc814e204_76a9fb8a_5025c02d_59c58239,
            0xde136967_6ccc5a71_fa256395_9674ee15,
            0x5886ca5d_2e2f31d7_7e0af1fa_27cf73c3,
            0x749c47ab_18501dda_e2757e4f_7401905a,
            0xcafaaae3_e4d59b34_9adf6ace_bd10190d,
            0xfe4890d1_e6188d0b_046df344_706c631e,
        ];

        for (i, expect) in expected.into_iter().enumerate() {
            assert_eq!(to_u128(context.round_keys[i]).swap_bytes(), expect);
        }
    }

    // FIPS-197 appendix A.2.
    #[test]
    fn test_key_expansion_192() {
        let Some(token) = HaveAesHardware::check() else {
            return;
        };
        let context = AesKey192::new(
            &[
                0x8e, 0x73, 0xb0, 0xf7, 0xda, 0x0e, 0x64, 0x52, 0xc8, 0x10, 0xf3, 0x2b, 0x80, 0x90,
                0x79, 0xe5, 0x62, 0xf8, 0xea, 0xd2, 0x52, 0x2c, 0x6b, 0x7b,
            ],
            token,
        );

        let expected = [
            0x8e73b0f7_da0e6452_c810f32b_809079e5,
            0x62f8ead2_522c6b7b_fe0c91f7_2402f5a5,
            0xec12068e_6c827f6b_0e7a95b9_5c56fec2,
            0x4db7b4bd_69b54118_85a74796_e92538fd,
            0xe75fad44_bb095386_485af057_21efb14f,
            0xa448f6d9_4d6dce24_aa326360_113b30e6,
            0xa25e7ed5_83b1cf9a_27f93943_6a94f767,
            0xc0a69407_d19da4e1_ec1786eb_6fa64971,
            0x485f7032_22cb8755_e26d1352_33f0b7b3,
            0x40beeb28_2f18a259_6747d26b_458c553e,
            0xa7e1466c_9411f1df_821f750a_ad07d753,
            0xca400538_8fcc5006_282d166a_bc3ce7b5,
            0xe98ba06f_448c773c_8ecc7204_01002202,
        ];

        for (i, expect) in expected.into_iter().enumerate() {
            assert_eq!(to_u128(context.round_keys[i]).swap_bytes(), expect);
        }
    }

    #[test]
    fn test_block_128() {
        let context = AesKey::new(&[
            0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d,
            0x0e, 0x0f,
        ]);
        let block = [
            0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd,
            0xee, 0xff,
        ];
        assert_eq!(
            context.encrypt_block(&block),
            [
                0x69, 0xc4, 0xe0, 0xd8, 0x6a, 0x7b, 0x04, 0x30, 0xd8, 0xcd, 0xb7, 0x80, 0x70, 0xb4,
                0xc5, 0x5a
            ]
        );
    }

    #[test]
    fn test_block_256() {
        let context = AesKey::new(&[
            0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d,
            0x0e, 0x0f, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x1b,
            0x1c, 0x1d, 0x1e, 0x1f,
        ]);
        let block = [
            0x00, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88, 0x99, 0xaa, 0xbb, 0xcc, 0xdd,
            0xee, 0xff,
        ];
        assert_eq!(
            context.encrypt_block(&block),
            [
                0x8e, 0xa2, 0xb7, 0xca, 0x51, 0x67, 0x45, 0xbf, 0xea, 0xfc, 0x49, 0x90, 0x4b, 0x49,
                0x60, 0x89
            ]
        );
    }

    // Every other test sees only the path the CPU picks, so AES-NI is checked
    // against vpaes here, for each key size, on secrets `admin/ctgrind` checks
    // it handles in constant time; `aes_ctr` and `aes_gcm` compare their modes.
    #[test]
    fn hw_matches_vpaes() {
        let (Some(_), Some(ssse3)) = (HaveAesHardware::check(), HaveSsse3::check()) else {
            return;
        };
        let bytes = |n: usize, seed: u32| -> Vec<u8> {
            (0..n as u32)
                .map(|i| (i.wrapping_add(seed).wrapping_mul(0x9e3779b9) >> 24) as u8)
                .collect()
        };
        for (key_len, seed) in [16, 24, 32].into_iter().zip(1..) {
            let mut key = bytes(key_len, seed);
            low::ct::secret_slice(&mut key);
            let hw = AesKey::new(&key);
            assert!(matches!(hw, AesKey::Hw(_)));
            let vpaes = AesKey::Vpaes(VpaesKey::new(&key, ssse3));
            let hw_dec = AesDecKey::new(&key);
            assert!(matches!(hw_dec, AesDecKey::Hw(_)));
            let vpaes_dec = AesDecKey::Vpaes(VpaesDecKey::new(&key, ssse3));
            for block_seed in 0..64 {
                let block: [u8; 16] = into_secret(bytes(16, block_seed).try_into().unwrap());
                assert_eq!(
                    into_public(vpaes.encrypt_block(&block)),
                    into_public(hw.encrypt_block(&block)),
                    "{key_len}-byte key, block {block_seed}"
                );
                let (mut by_vpaes, mut by_hw) = (block, block);
                vpaes_dec.decrypt_block(&mut by_vpaes);
                hw_dec.decrypt_block(&mut by_hw);
                assert_eq!(
                    into_public(by_vpaes),
                    into_public(by_hw),
                    "{key_len}-byte key, inverse of block {block_seed}"
                );
            }
        }
    }

    // Each decryption path the CPU offers must invert encryption, which the
    // tests above hold to AES on every path.
    #[test]
    fn every_path_decrypts() {
        let bytes = |n: usize, seed: u32| -> Vec<u8> {
            (0..n as u32)
                .map(|i| (i.wrapping_add(seed).wrapping_mul(0x9e3779b9) >> 24) as u8)
                .collect()
        };
        for (key_len, seed) in [16, 24, 32].into_iter().zip(1..) {
            let key = bytes(key_len, seed);
            let enc = AesKey::new(&key);
            let mut paths = vec![AesDecKey::Nohw(NohwKey::new(&key))];
            if let Some(token) = HaveSsse3::check() {
                paths.push(AesDecKey::Vpaes(VpaesDecKey::new(&key, token)));
            }
            if HaveAesHardware::check().is_some() {
                let hw = AesDecKey::new(&key);
                assert!(matches!(hw, AesDecKey::Hw(_)));
                paths.push(hw);
            }
            for block_seed in 0..4 {
                let block: [u8; 16] = bytes(16, block_seed).try_into().unwrap();
                let ct = enc.encrypt_block(&block);
                for (i, dec) in paths.iter().enumerate() {
                    let mut pt = ct;
                    dec.decrypt_block(&mut pt);
                    assert_eq!(
                        pt, block,
                        "{key_len}-byte key, path {i}, block {block_seed}"
                    );
                }
            }
        }
    }
}
