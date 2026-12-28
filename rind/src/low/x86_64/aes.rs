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
use super::ghash::u128_to_m128i;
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
    pub(crate) fn encrypt_block(&self, block: &[u8; 16]) -> [u8; 16] {
        match self {
            Self::Hw(key) => key.encrypt_block(block),
            Self::Vpaes(key) => key.encrypt_block(block),
            Self::Nohw(key) => key.encrypt_block(block),
        }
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

    pub(crate) fn decrypt_block(&self, inout: &mut [u8; 16]) {
        match self {
            // SAFETY: only a `HaveAesHardware` token builds the round keys.
            Self::Hw(HwDecKey::Aes128(key)) => unsafe { hw_decrypt_block(&key.round_keys, inout) },
            // SAFETY: as above.
            Self::Hw(HwDecKey::Aes192(key)) => unsafe { hw_decrypt_block(&key.round_keys, inout) },
            // SAFETY: as above.
            Self::Hw(HwDecKey::Aes256(key)) => unsafe { hw_decrypt_block(&key.round_keys, inout) },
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
    pub(crate) fn new(key: &[u8; 16], _: HaveAesHardware) -> Self {
        let mut expanded = [zero(); (10 + 1)];

        // SAFETY: the token proves the CPU has AES-NI and SSSE3.
        unsafe {
            aes128_expand(key, &mut expanded);
        }

        Self {
            round_keys: store_keys(&expanded),
            unused: [0; 64],
            rounds: 9,
        }
    }

    #[must_use]
    pub(crate) fn encrypt_block(&self, block: &[u8; 16]) -> [u8; 16] {
        // SAFETY: only a `HaveAesHardware` token builds `self`.
        unsafe { aes128_block_bytes(self, block) }
    }

    /// The inverse cipher's key, as [`HwDecKey`] holds it.
    fn inverse(&self) -> Self {
        Self {
            // SAFETY: only a `HaveAesHardware` token builds `self`.
            round_keys: store_keys(&unsafe { invert_round_keys(&load_keys(&self.round_keys)) }),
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
    pub(crate) fn new(key: &[u8; 24], _: HaveAesHardware) -> Self {
        // SAFETY: the token proves the CPU has AES-NI.
        let round_keys = store_keys(&unsafe { aes192_expand(key) });
        Self {
            round_keys,
            unused: [0; 32],
            rounds: 11,
        }
    }

    #[must_use]
    pub(crate) fn encrypt_block(&self, block: &[u8; 16]) -> [u8; 16] {
        // SAFETY: only a `HaveAesHardware` token builds `self`.
        unsafe { aes_block_bytes(&self.round_keys, block) }
    }

    /// The inverse cipher's key, as [`HwDecKey`] holds it.
    fn inverse(&self) -> Self {
        Self {
            // SAFETY: only a `HaveAesHardware` token builds `self`.
            round_keys: store_keys(&unsafe { invert_round_keys(&load_keys(&self.round_keys)) }),
            unused: [0; 32],
            rounds: self.rounds,
        }
    }
}

fn zero() -> __m128i {
    // SAFETY: every x86_64 CPU has SSE2
    unsafe { _mm_setzero_si128() }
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
    pub(crate) fn new(key: &[u8; 32], _: HaveAesHardware) -> Self {
        let mut expanded = [zero(); 14 + 1];

        // SAFETY: the token proves the CPU has AES-NI and SSSE3.
        unsafe {
            aes256_expand(key, &mut expanded);
        }

        Self {
            round_keys: store_keys(&expanded),
            rounds: 13,
        }
    }

    #[must_use]
    pub(crate) fn encrypt_block(&self, block: &[u8; 16]) -> [u8; 16] {
        // SAFETY: only a `HaveAesHardware` token builds `self`.
        unsafe { aes256_block_bytes(self, block) }
    }

    /// The inverse cipher's key, as [`HwDecKey`] holds it.
    fn inverse(&self) -> Self {
        Self {
            // SAFETY: only a `HaveAesHardware` token builds `self`.
            round_keys: store_keys(&unsafe { invert_round_keys(&load_keys(&self.round_keys)) }),
            rounds: self.rounds,
        }
    }
}

const RCON: [i32; 10] = [0x01, 0x02, 0x04, 0x08, 0x10, 0x20, 0x40, 0x80, 0x1b, 0x36];

// The expansions fill a local array, indexing their loops, and write `out`
// once: Aeneas translates neither a loop that writes through a reference nor
// one over an iterator of the round constants.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < 10 = RCON.len(), so i + 1 < 11 = rk.len()"
)]
#[target_feature(enable = "aes,ssse3")]
fn aes128_expand(key: &[u8; 16], out: &mut [__m128i; 11]) {
    let mut t = load(key);
    let mut rk = [t; 11];
    for i in 0..10 {
        t = _mm_xor_si128(xor_prefix(t), sub_rot_word(t, RCON[i]));
        rk[i + 1] = t;
    }
    *out = rk;
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    clippy::unwrap_used,
    reason = "i < 7 <= RCON.len(), so 2 * i + 2 <= 14, and 2 * i + 3 is written only for i <= 5, so at most 13, both below 15 = rk.len(); key's halves are 16 bytes"
)]
#[target_feature(enable = "aes,ssse3")]
fn aes256_expand(key: &[u8; 32], out: &mut [__m128i; 15]) {
    let mut a = load(key[..16].try_into().unwrap());
    let mut b = load(key[16..].try_into().unwrap());
    let mut rk = [a; 15];
    rk[1] = b;

    // Round keys alternate: the first of each pair takes RotWord and the
    // round constant, as AES-128's do, and the second only SubWord.
    for i in 0..7 {
        a = _mm_xor_si128(xor_prefix(a), sub_rot_word(b, RCON[i]));
        rk[2 * i + 2] = a;
        if i == 6 {
            break;
        }
        let sub = _mm_aesenclast_si128(_mm_shuffle_epi32(a, 0b11_11_11_11), zero());
        b = _mm_xor_si128(xor_prefix(b), sub);
        rk[2 * i + 3] = b;
    }
    *out = rk;
}

/// AES-192's schedule six words at a time: `a` holds each step's first four
/// words and `b` its last two, in its low half, so every other round key
/// straddles the two. Each step's first word takes RotWord, SubWord, and the
/// round constant of the step before's last, as `sub_rot_word` computes
/// them from a vector's last word.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    clippy::unwrap_used,
    reason = "1 <= step <= 8, so step - 1 < RCON.len(); an odd step writes 3 * (step - 1) / 2 + 1 and + 2, at most 11, and an even one 3 * step / 2, at most 12, below 13 = out.len(); key splits into 16 and 8 bytes"
)]
#[target_feature(enable = "aes,ssse3")]
fn aes192_expand(key: &[u8; 24]) -> [__m128i; 13] {
    let mut a = load(key[..16].try_into().unwrap());
    let mut b = u128_to_m128i(u128::from(u64::from_le_bytes(
        key[16..].try_into().unwrap(),
    )));
    let rot_word_1 = _mm_setr_epi8(5, 6, 7, 4, 5, 6, 7, 4, 5, 6, 7, 4, 5, 6, 7, 4);
    let mut out = [a; 13];
    for step in 1..9 {
        let sub = _mm_aesenclast_si128(
            _mm_shuffle_epi8(b, rot_word_1),
            _mm_set1_epi32(RCON[step - 1]),
        );
        a = _mm_xor_si128(xor_prefix(a), sub);
        if step % 2 == 1 {
            out[3 * (step - 1) / 2 + 1] = _mm_unpacklo_epi64(b, a);
        } else {
            out[3 * step / 2] = a;
        }
        if step == 8 {
            break;
        }
        let w3 = _mm_shuffle_epi32(a, 0b11_11_11_11);
        b = _mm_xor_si128(_mm_xor_si128(b, _mm_slli_si128(b, 4)), w3);
        if step % 2 == 1 {
            out[3 * (step - 1) / 2 + 2] = _mm_alignr_epi8(b, a, 8);
        }
    }
    out
}

/// SubWord(RotWord(w3)) XOR `rcon` in every word, where w3 is `t`'s last.
///
/// `aesenclast` on four equal columns is SubBytes alone, since ShiftRows
/// moves nothing, and then XORs its round key. `aeskeygenassist` computes
/// this too, but is slow on Intel cores: this form expands an AES-256 key in
/// under half the time on Skylake, and aws-lc prefers it on CPUs with AVX.
#[inline]
#[target_feature(enable = "aes,ssse3")]
fn sub_rot_word(t: __m128i, rcon: i32) -> __m128i {
    let rot_word_3 = _mm_setr_epi8(
        13, 14, 15, 12, 13, 14, 15, 12, 13, 14, 15, 12, 13, 14, 15, 12,
    );
    _mm_aesenclast_si128(_mm_shuffle_epi8(t, rot_word_3), _mm_set1_epi32(rcon))
}

/// Each word of `t` XORed with the words before it: the round key's words
/// before the SubWord term is added.
#[inline]
#[target_feature(enable = "sse2")]
fn xor_prefix(t: __m128i) -> __m128i {
    let t = _mm_xor_si128(t, _mm_slli_si128(t, 4));
    _mm_xor_si128(t, _mm_slli_si128(t, 8))
}

/// `block` as a vector, its first byte lowest, as `_mm_loadu_si128` loads it.
/// A value rather than a pointer, which Aeneas cannot translate.
#[inline]
pub(super) fn load(block: &[u8; 16]) -> __m128i {
    u128_to_m128i(u128::from_le_bytes(*block))
}

/// Each round key as [`load`] loads it.
#[inline]
#[expect(clippy::indexing_slicing, reason = "i < N, the length of both arrays")]
fn load_keys<const N: usize>(round_keys: &[[u8; 16]; N]) -> [__m128i; N] {
    let mut out = [zero(); N];
    for i in 0..N {
        out[i] = load(&round_keys[i]);
    }
    out
}

/// Each round key as [`store`] stores it.
#[inline]
#[expect(clippy::indexing_slicing, reason = "i < N, the length of both arrays")]
fn store_keys<const N: usize>(round_keys: &[__m128i; N]) -> [[u8; 16]; N] {
    let mut out = [[0; 16]; N];
    for i in 0..N {
        out[i] = store(round_keys[i]);
    }
    out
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

// Pass the aligned key through the target-feature boundary so LLVM can
// fold the loads into AESENC for the unrolled 128- and 256-bit schedules.
#[target_feature(enable = "aes")]
fn aes128_block_bytes(key: &AesKey128, block: &[u8; 16]) -> [u8; 16] {
    let round_keys = &key.round_keys;
    let block = load(block);
    let block = _mm_xor_si128(block, load_stored(&round_keys[0]));
    let block = _mm_aesenc_si128(block, load_stored(&round_keys[1]));
    let block = _mm_aesenc_si128(block, load_stored(&round_keys[2]));
    let block = _mm_aesenc_si128(block, load_stored(&round_keys[3]));
    let block = _mm_aesenc_si128(block, load_stored(&round_keys[4]));
    let block = _mm_aesenc_si128(block, load_stored(&round_keys[5]));
    let block = _mm_aesenc_si128(block, load_stored(&round_keys[6]));
    let block = _mm_aesenc_si128(block, load_stored(&round_keys[7]));
    let block = _mm_aesenc_si128(block, load_stored(&round_keys[8]));
    let block = _mm_aesenc_si128(block, load_stored(&round_keys[9]));
    let block = _mm_aesenclast_si128(block, load_stored(&round_keys[10]));
    store(block)
}

/// One block under any key size, by its number of round keys.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "N is 13, AES-192's round keys, so N - 1 indexes the last"
)]
#[target_feature(enable = "aes")]
fn aes_block_bytes<const N: usize>(round_keys: &[[u8; 16]; N], block: &[u8; 16]) -> [u8; 16] {
    let mut block = load(block);
    block = _mm_xor_si128(block, load_stored(&round_keys[0]));
    for round_key in &round_keys[1..N - 1] {
        block = _mm_aesenc_si128(block, load_stored(round_key));
    }
    block = _mm_aesenclast_si128(block, load_stored(&round_keys[N - 1]));
    store(block)
}

#[target_feature(enable = "aes")]
fn aes256_block_bytes(key: &AesKey256, block: &[u8; 16]) -> [u8; 16] {
    let round_keys = &key.round_keys;
    let block = load(block);
    let block = _mm_xor_si128(block, load_stored(&round_keys[0]));
    let block = _mm_aesenc_si128(block, load_stored(&round_keys[1]));
    let block = _mm_aesenc_si128(block, load_stored(&round_keys[2]));
    let block = _mm_aesenc_si128(block, load_stored(&round_keys[3]));
    let block = _mm_aesenc_si128(block, load_stored(&round_keys[4]));
    let block = _mm_aesenc_si128(block, load_stored(&round_keys[5]));
    let block = _mm_aesenc_si128(block, load_stored(&round_keys[6]));
    let block = _mm_aesenc_si128(block, load_stored(&round_keys[7]));
    let block = _mm_aesenc_si128(block, load_stored(&round_keys[8]));
    let block = _mm_aesenc_si128(block, load_stored(&round_keys[9]));
    let block = _mm_aesenc_si128(block, load_stored(&round_keys[10]));
    let block = _mm_aesenc_si128(block, load_stored(&round_keys[11]));
    let block = _mm_aesenc_si128(block, load_stored(&round_keys[12]));
    let block = _mm_aesenc_si128(block, load_stored(&round_keys[13]));
    let block = _mm_aesenclast_si128(block, load_stored(&round_keys[14]));
    store(block)
}

/// The round keys for `aesdec` from those for `aesenc`.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "N is 11, 13, or 15 round keys, and 1 <= i < N - 1, so N - 1 - i < N"
)]
#[target_feature(enable = "aes")]
fn invert_round_keys<const N: usize>(round_keys: &[__m128i; N]) -> [__m128i; N] {
    let mut out = [zero(); N];
    out[0] = round_keys[N - 1];
    for i in 1..N - 1 {
        out[i] = _mm_aesimc_si128(round_keys[N - 1 - i]);
    }
    out[N - 1] = round_keys[0];
    out
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "N is 11, 13, or 15 round keys, so N - 1 indexes the last"
)]
#[target_feature(enable = "aes")]
fn hw_decrypt_block<const N: usize>(round_keys: &[[u8; 16]; N], block_inout: &mut [u8; 16]) {
    let mut block = load(block_inout);
    block = _mm_xor_si128(block, load_stored(&round_keys[0]));
    for round_key in &round_keys[1..N - 1] {
        block = _mm_aesdec_si128(block, load_stored(round_key));
    }
    block = _mm_aesdeclast_si128(block, load_stored(&round_keys[N - 1]));
    *block_inout = store(block);
}

#[cfg(test)]
mod tests {
    use super::*;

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
    // against vpaes here, for each key size; `aes_ctr` and `aes_gcm` compare
    // their modes.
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
            let key = bytes(key_len, seed);
            let hw = AesKey::new(&key);
            assert!(matches!(hw, AesKey::Hw(_)));
            let vpaes = AesKey::Vpaes(VpaesKey::new(&key, ssse3));
            for block_seed in 0..4 {
                let block: [u8; 16] = bytes(16, block_seed).try_into().unwrap();
                assert_eq!(
                    vpaes.encrypt_block(&block),
                    hw.encrypt_block(&block),
                    "{key_len}-byte key, block {block_seed}"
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
