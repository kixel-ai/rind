module
public import Rind.Poly1305Lanes
@[expose] public section

/-!
# Four-lane Poly1305

The intrinsics are modeled at the level of integer lanes. The multiply,
accumulate and carry bounds in `Poly1305Lanes` justify treating the
widening operations as exact. The two layouts differ only in the mapping
of message blocks to physical lanes. The Rust below includes the dispatch
wrappers, key packing, loads, stores and both reduction schedules.

```rust
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Poly1305 on `x86_64`.
//!
//! One-shot separate-pass `Poly1305` (used only on CPUs without SSE4.1, which
//! also lack AVX2) stays on the Lean-proven scalar implementation in
//! `low::generic::poly1305`.
//!
//! [`Unbounded`], used by `aead::Sealer`, dispatches to a hybrid scalar +
//! 4-way 26-bit AVX2 kernel (`P <- P * r^8 + M1 * r^4 + M2` with an optional
//! final 4-block step `P <- P * r^4 + M`, inspired by RustCrypto's `poly1305`
//! AVX2 backend) when AVX2 is available. Calls under 1024 bytes delegate
//! directly to `low::generic::poly1305::Poly1305` with zero SIMD or Intel MCDT
//! overhead; longer calls hold [`crate::low::Mcdt`] around every `vpmuludq`.
//!
//! See `low::generic::poly1305_simd` for the exact reduction bounds and
//! correctness argument of the 4-way 26-bit representation.

use core::arch::x86_64::*;

use super::cpu::HaveAvx2;
pub(crate) use crate::low::generic::poly1305::Poly1305;
use crate::low::generic::poly1305_simd::State;

/// Poly1305 over any length, for a message sealed in pieces.
// All zeroes is the `Scalar` variant, discriminant 0, of an all-zero
// `Poly1305`, which `Zeroable` requires to be valid.
#[repr(u8)]
pub(crate) enum Unbounded {
    Scalar(Poly1305),
    Avx2(Avx2Poly1305),
}

impl crate::low::Zeroable for Unbounded {}

impl Unbounded {
    pub(crate) fn new(key: &[u8; 32]) -> Self {
        match HaveAvx2::check() {
            Some(token) => Self::Avx2(Avx2Poly1305::new(key, token)),
            None => Self::Scalar(Poly1305::new(key)),
        }
    }

    pub(crate) fn add_bytes(&mut self, bytes: &[u8]) {
        match self {
            Self::Scalar(p) => p.add_bytes(bytes),
            Self::Avx2(p) => p.add_bytes(bytes),
        }
    }

    pub(crate) fn finish(self) -> [u8; 16] {
        match self {
            Self::Scalar(p) => p.finish(),
            Self::Avx2(p) => p.finish(),
        }
    }
}

pub(crate) struct Avx2Poly1305 {
    state: State,
    token: HaveAvx2,
}

impl Avx2Poly1305 {
    fn new(key: &[u8; 32], token: HaveAvx2) -> Self {
        Self {
            state: State::new(key),
            token,
        }
    }

    #[inline]
    fn add_bytes(&mut self, bytes: &[u8]) {
        let token = self.token;
        self.state
            .add_bytes(bytes, |mut p, r4, r8, chunks8, extra4| {
                let _ = token;
                // SAFETY: `token` proves the `avx` and `avx2` CPU features.
                unsafe { run_avx2(&mut p, r4, r8, chunks8, extra4) };
                p
            });
    }

    fn finish(self) -> [u8; 16] {
        self.state.finish()
    }
}

/// Runs fused 8-block AVX2 steps `P <- P * r^8 + M1 * r^4 + M2` over `chunks8`,
/// followed by an optional 4-block step `P <- P * r^4 + M` on `extra4`.
///
/// Inside this function, lanes of `p0..p4` are kept in `[0, 2, 1, 3]` order so
/// `load_4blocks_avx2` needs only `vpunpck{l,h}qdq` and no cross-lane `vpermq`
/// inside the loop.
#[target_feature(enable = "avx2")]
#[inline(never)]
unsafe fn run_avx2(
    state: &mut [[u32; 4]; 5],
    r4: &[u32; 5],
    r8: &[u32; 5],
    chunks8: &[[u8; 128]],
    extra4: Option<&[u8; 64]>,
) {
    let _mcdt = crate::low::Mcdt::enter();

    #[inline]
    #[target_feature(enable = "avx2")]
    unsafe fn load_limb(src: &[u32; 4]) -> __m256i {
        // SAFETY: `src` is 16 readable bytes.
        let v = unsafe { _mm_loadu_si128(src.as_ptr().cast()) };
        _mm256_permute4x64_epi64::<0xd8>(_mm256_cvtepu32_epi64(v))
    }

    #[inline]
    #[target_feature(enable = "avx2")]
    unsafe fn store_limb(dst: &mut [u32; 4], v: __m256i) {
        let s = _mm256_shuffle_epi32::<0xd8>(v);
        let lo = _mm256_castsi256_si128(s);
        let hi = _mm256_extracti128_si256::<1>(s);
        let packed = _mm_unpacklo_epi32(lo, hi);
        // SAFETY: `dst` is 16 writable bytes.
        unsafe { _mm_storeu_si128(dst.as_mut_ptr().cast(), packed) };
    }

    let mut p = [
        // SAFETY: AVX2 enabled; each `state[i]` is 16 bytes.
        unsafe { load_limb(&state[0]) },
        // SAFETY: as above.
        unsafe { load_limb(&state[1]) },
        // SAFETY: as above.
        unsafe { load_limb(&state[2]) },
        // SAFETY: as above.
        unsafe { load_limb(&state[3]) },
        // SAFETY: as above.
        unsafe { load_limb(&state[4]) },
    ];

    let a = [
        _mm256_set1_epi64x(i64::from(r8[0])),
        _mm256_set1_epi64x(i64::from(r8[1])),
        _mm256_set1_epi64x(i64::from(r8[2])),
        _mm256_set1_epi64x(i64::from(r8[3])),
        _mm256_set1_epi64x(i64::from(r8[4])),
    ];
    let a5 = [
        _mm256_set1_epi64x(i64::from(r8[1].wrapping_mul(5))),
        _mm256_set1_epi64x(i64::from(r8[2].wrapping_mul(5))),
        _mm256_set1_epi64x(i64::from(r8[3].wrapping_mul(5))),
        _mm256_set1_epi64x(i64::from(r8[4].wrapping_mul(5))),
    ];
    let b = [
        _mm256_set1_epi64x(i64::from(r4[0])),
        _mm256_set1_epi64x(i64::from(r4[1])),
        _mm256_set1_epi64x(i64::from(r4[2])),
        _mm256_set1_epi64x(i64::from(r4[3])),
        _mm256_set1_epi64x(i64::from(r4[4])),
    ];
    let b5 = [
        _mm256_set1_epi64x(i64::from(r4[1].wrapping_mul(5))),
        _mm256_set1_epi64x(i64::from(r4[2].wrapping_mul(5))),
        _mm256_set1_epi64x(i64::from(r4[3].wrapping_mul(5))),
        _mm256_set1_epi64x(i64::from(r4[4].wrapping_mul(5))),
    ];
    let mask26 = _mm256_set1_epi64x(0x03ff_ffff);
    let hibit = _mm256_set1_epi64x(1 << 24);

    for chunk in chunks8 {
        // SAFETY: AVX2 enabled and `_mcdt` is held; `chunk` is 128 bytes.
        p = unsafe { step_8blocks(p, chunk, &a, &a5, &b, &b5, mask26, hibit) };
    }
    if let Some(chunk4) = extra4 {
        // SAFETY: AVX2 enabled and `_mcdt` is held; `chunk4` is 64 bytes.
        p = unsafe { step_4blocks(p, chunk4, &b, &b5, mask26, hibit) };
    }

    // SAFETY: AVX2 enabled; each `state[i]` is 16 bytes.
    unsafe {
        store_limb(&mut state[0], p[0]);
        store_limb(&mut state[1], p[1]);
        store_limb(&mut state[2], p[2]);
        store_limb(&mut state[3], p[3]);
        store_limb(&mut state[4], p[4]);
    }
}

/// Loads 4 full 16-byte blocks (64 bytes) into five 26-bit limbs in `[0, 2, 1, 3]`
/// lane order with the `2^128` bit set.
#[inline]
#[target_feature(enable = "avx2")]
unsafe fn load_4blocks_avx2(ptr: *const u8, mask26: __m256i, hibit: __m256i) -> [__m256i; 5] {
    // SAFETY: caller guarantees 64 readable bytes at `ptr`.
    let v0 = unsafe { _mm256_loadu_si256(ptr.cast()) };
    // SAFETY: caller guarantees 64 readable bytes at `ptr`.
    let v1 = unsafe { _mm256_loadu_si256(ptr.add(32).cast()) };

    let lo = _mm256_unpacklo_epi64(v0, v1);
    let hi = _mm256_unpackhi_epi64(v0, v1);

    let m0 = _mm256_and_si256(lo, mask26);
    let m1 = _mm256_and_si256(_mm256_srli_epi64::<26>(lo), mask26);
    let m2 = _mm256_and_si256(
        _mm256_or_si256(_mm256_srli_epi64::<52>(lo), _mm256_slli_epi64::<12>(hi)),
        mask26,
    );
    let m3 = _mm256_and_si256(_mm256_srli_epi64::<14>(hi), mask26);
    let m4 = _mm256_or_si256(_mm256_srli_epi64::<40>(hi), hibit);
    [m0, m1, m2, m3, m4]
}

#[inline]
#[target_feature(enable = "avx2")]
fn mul_add(acc: __m256i, x: __m256i, y: __m256i) -> __m256i {
    _mm256_add_epi64(acc, _mm256_mul_epu32(x, y))
}

/// Schoolbook 5x5 product `x * k (mod 2^130 - 5)` into five 64-bit accumulators.
#[inline]
#[target_feature(enable = "avx2")]
fn mul_5x5(x: [__m256i; 5], k: &[__m256i; 5], k5: &[__m256i; 4]) -> [__m256i; 5] {
    let d0 = _mm256_mul_epu32(x[0], k[0]);
    let d1 = _mm256_mul_epu32(x[0], k[1]);
    let d2 = _mm256_mul_epu32(x[0], k[2]);
    let d3 = _mm256_mul_epu32(x[0], k[3]);
    let d4 = _mm256_mul_epu32(x[0], k[4]);
    mac_tail([d0, d1, d2, d3, d4], x, k, k5)
}

/// Accumulates `x * k (mod 2^130 - 5)` into `d`.
#[inline]
#[target_feature(enable = "avx2")]
fn mac_5x5(
    mut d: [__m256i; 5],
    x: [__m256i; 5],
    k: &[__m256i; 5],
    k5: &[__m256i; 4],
) -> [__m256i; 5] {
    d[0] = mul_add(d[0], x[0], k[0]);
    d[1] = mul_add(d[1], x[0], k[1]);
    d[2] = mul_add(d[2], x[0], k[2]);
    d[3] = mul_add(d[3], x[0], k[3]);
    d[4] = mul_add(d[4], x[0], k[4]);
    mac_tail(d, x, k, k5)
}

#[inline]
#[target_feature(enable = "avx2")]
fn mac_tail(
    mut d: [__m256i; 5],
    x: [__m256i; 5],
    k: &[__m256i; 5],
    k5: &[__m256i; 4],
) -> [__m256i; 5] {
    d[0] = mul_add(d[0], x[1], k5[3]);
    d[1] = mul_add(d[1], x[1], k[0]);
    d[2] = mul_add(d[2], x[1], k[1]);
    d[3] = mul_add(d[3], x[1], k[2]);
    d[4] = mul_add(d[4], x[1], k[3]);

    d[0] = mul_add(d[0], x[2], k5[2]);
    d[1] = mul_add(d[1], x[2], k5[3]);
    d[2] = mul_add(d[2], x[2], k[0]);
    d[3] = mul_add(d[3], x[2], k[1]);
    d[4] = mul_add(d[4], x[2], k[2]);

    d[0] = mul_add(d[0], x[3], k5[1]);
    d[1] = mul_add(d[1], x[3], k5[2]);
    d[2] = mul_add(d[2], x[3], k5[3]);
    d[3] = mul_add(d[3], x[3], k[0]);
    d[4] = mul_add(d[4], x[3], k[1]);

    d[0] = mul_add(d[0], x[4], k5[0]);
    d[1] = mul_add(d[1], x[4], k5[1]);
    d[2] = mul_add(d[2], x[4], k5[2]);
    d[3] = mul_add(d[3], x[4], k5[3]);
    d[4] = mul_add(d[4], x[4], k[0]);
    d
}

#[inline]
#[target_feature(enable = "avx2")]
fn reduce_avx2(d: [__m256i; 5], mask26: __m256i) -> [__m256i; 5] {
    let [d0, mut d1, mut d2, d3, mut d4] = d;

    // 1) d0 -> d1 and d3 -> d4
    let c0 = _mm256_srli_epi64::<26>(d0);
    let mut h0 = _mm256_and_si256(d0, mask26);
    d1 = _mm256_add_epi64(d1, c0);

    let c3 = _mm256_srli_epi64::<26>(d3);
    let mut h3 = _mm256_and_si256(d3, mask26);
    d4 = _mm256_add_epi64(d4, c3);

    // 2) d1 -> d2 and d4 -> h0 (*5)
    let c1 = _mm256_srli_epi64::<26>(d1);
    let mut h1 = _mm256_and_si256(d1, mask26);
    d2 = _mm256_add_epi64(d2, c1);

    let c4 = _mm256_srli_epi64::<26>(d4);
    let mut h4 = _mm256_and_si256(d4, mask26);
    h0 = _mm256_add_epi64(h0, _mm256_add_epi64(c4, _mm256_slli_epi64::<2>(c4)));

    // 3) d2 -> h3 and h0 -> h1
    let c2 = _mm256_srli_epi64::<26>(d2);
    let h2 = _mm256_and_si256(d2, mask26);
    h3 = _mm256_add_epi64(h3, c2);

    let c0b = _mm256_srli_epi64::<26>(h0);
    h0 = _mm256_and_si256(h0, mask26);
    h1 = _mm256_add_epi64(h1, c0b);

    // 4) h3 -> h4
    let c3b = _mm256_srli_epi64::<26>(h3);
    h3 = _mm256_and_si256(h3, mask26);
    h4 = _mm256_add_epi64(h4, c3b);

    [h0, h1, h2, h3, h4]
}

/// Fused 8-block step: `P <- reduce(P * r^8 + M1 * r^4 + M2)`.
#[inline]
#[target_feature(enable = "avx2")]
unsafe fn step_8blocks(
    p: [__m256i; 5],
    chunk: &[u8; 128],
    a: &[__m256i; 5],
    a5: &[__m256i; 4],
    b: &[__m256i; 5],
    b5: &[__m256i; 4],
    mask26: __m256i,
    hibit: __m256i,
) -> [__m256i; 5] {
    let d = mul_5x5(p, a, a5);
    // SAFETY: `chunk` has 128 bytes; `chunk.as_ptr()` has 64 readable bytes.
    let m1 = unsafe { load_4blocks_avx2(chunk.as_ptr(), mask26, hibit) };
    let d = mac_5x5(d, m1, b, b5);
    // SAFETY: `chunk` has 128 bytes; offset 64 has 64 readable bytes.
    let m2 = unsafe { load_4blocks_avx2(chunk.as_ptr().add(64), mask26, hibit) };
    let d = [
        _mm256_add_epi64(d[0], m2[0]),
        _mm256_add_epi64(d[1], m2[1]),
        _mm256_add_epi64(d[2], m2[2]),
        _mm256_add_epi64(d[3], m2[3]),
        _mm256_add_epi64(d[4], m2[4]),
    ];
    reduce_avx2(d, mask26)
}

/// 4-block tail step: `P <- reduce(P * r^4 + M)`.
#[inline]
#[target_feature(enable = "avx2")]
unsafe fn step_4blocks(
    p: [__m256i; 5],
    chunk4: &[u8; 64],
    b: &[__m256i; 5],
    b5: &[__m256i; 4],
    mask26: __m256i,
    hibit: __m256i,
) -> [__m256i; 5] {
    let d = mul_5x5(p, b, b5);
    // SAFETY: `chunk4` has 64 readable bytes.
    let m = unsafe { load_4blocks_avx2(chunk4.as_ptr(), mask26, hibit) };
    let d = [
        _mm256_add_epi64(d[0], m[0]),
        _mm256_add_epi64(d[1], m[1]),
        _mm256_add_epi64(d[2], m[2]),
        _mm256_add_epi64(d[3], m[3]),
        _mm256_add_epi64(d[4], m[4]),
    ];
    reduce_avx2(d, mask26)
}
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Poly1305 on `aarch64`.
//!
//! One-shot ChaCha20-Poly1305 on `aarch64` always runs stitched assembly, so
//! `Poly1305` here is only the scalar reference used in tests.
//!
//! [`Unbounded`], used by `aead::Sealer`, runs a hybrid scalar + 4-way 26-bit
//! NEON kernel (`P <- P * r^8 + M1 * r^4 + M2` with an optional final 4-block
//! step `P <- P * r^4 + M`, inspired by RustCrypto's `poly1305` NEON backend).
//! Calls under 1024 bytes delegate directly to `low::generic::poly1305::Poly1305`.
//!
//! See `low::generic::poly1305_simd` for the exact reduction bounds and
//! correctness argument of the 4-way 26-bit representation.

use core::arch::aarch64::*;

#[cfg(test)]
pub(crate) use crate::low::generic::poly1305::Poly1305;
use crate::low::generic::poly1305_simd::State;

/// Poly1305 over any length, for a message sealed in pieces.
pub(crate) struct Unbounded {
    state: State,
}

impl crate::low::Zeroable for Unbounded {}

impl Unbounded {
    pub(crate) fn new(key: &[u8; 32]) -> Self {
        Self {
            state: State::new(key),
        }
    }

    #[inline]
    pub(crate) fn add_bytes(&mut self, bytes: &[u8]) {
        self.state
            .add_bytes(bytes, |mut p, r4, r8, chunks8, extra4| {
                // SAFETY: the `aarch64` backend requires NEON at compile time.
                unsafe { run_neon(&mut p, r4, r8, chunks8, extra4) };
                p
            });
    }

    pub(crate) fn finish(self) -> [u8; 16] {
        self.state.finish()
    }
}

/// Key limbs packed for indexed `umlal` / `umlal2`:
/// `k0123 = [k0, k1, k2, k3]`, `k4s = [k4, 5*k1, 5*k2, 5*k3]`, `k54 = [5*k4, 0, 0, 0]`.
#[derive(Clone, Copy)]
struct KeyVec {
    k0123: uint32x4_t,
    k4s: uint32x4_t,
    k54: uint32x4_t,
}

impl KeyVec {
    #[inline(always)]
    unsafe fn pack(k: &[u32; 5]) -> Self {
        let k0123_arr = [k[0], k[1], k[2], k[3]];
        let k4s_arr = [
            k[4],
            k[1].wrapping_mul(5),
            k[2].wrapping_mul(5),
            k[3].wrapping_mul(5),
        ];
        let k54_arr = [k[4].wrapping_mul(5), 0, 0, 0];
        // SAFETY: each array is 16 readable bytes and NEON is enabled.
        unsafe {
            Self {
                k0123: vld1q_u32(k0123_arr.as_ptr()),
                k4s: vld1q_u32(k4s_arr.as_ptr()),
                k54: vld1q_u32(k54_arr.as_ptr()),
            }
        }
    }
}

/// Runs fused 8-block NEON steps `P <- P * r^8 + M1 * r^4 + M2` over `chunks8`,
/// followed by an optional 4-block step `P <- P * r^4 + M` on `extra4`.
///
/// Each limb of `P` is a single `uint32x4_t` holding all four lanes in logical
/// block order `[0, 1, 2, 3]`, since every reduced limb stays `< 2^26 + 52 < 2^32`.
#[inline(never)]
unsafe fn run_neon(
    state: &mut [[u32; 4]; 5],
    r4: &[u32; 5],
    r8: &[u32; 5],
    chunks8: &[[u8; 128]],
    extra4: Option<&[u8; 64]>,
) {
    // SAFETY: each `state[i]` is 16 readable bytes and NEON is enabled.
    let mut p = unsafe {
        [
            vld1q_u32(state[0].as_ptr()),
            vld1q_u32(state[1].as_ptr()),
            vld1q_u32(state[2].as_ptr()),
            vld1q_u32(state[3].as_ptr()),
            vld1q_u32(state[4].as_ptr()),
        ]
    };

    // SAFETY: NEON is enabled.
    let (a, b, mask26_32, hibit_32, mask26_64) = unsafe {
        (
            KeyVec::pack(r8),
            KeyVec::pack(r4),
            vdupq_n_u32(0x03ff_ffff),
            vdupq_n_u32(1 << 24),
            vdupq_n_u64(0x03ff_ffff),
        )
    };

    for chunk in chunks8 {
        // SAFETY: `chunk` is 128 readable bytes and NEON is enabled.
        p = unsafe { step_8blocks(p, chunk, a, b, mask26_32, hibit_32, mask26_64) };
    }
    if let Some(chunk4) = extra4 {
        // SAFETY: `chunk4` is 64 readable bytes and NEON is enabled.
        p = unsafe { step_4blocks(p, chunk4, b, mask26_32, hibit_32, mask26_64) };
    }

    // SAFETY: each `state[i]` is 16 writable bytes and NEON is enabled.
    unsafe {
        vst1q_u32(state[0].as_mut_ptr(), p[0]);
        vst1q_u32(state[1].as_mut_ptr(), p[1]);
        vst1q_u32(state[2].as_mut_ptr(), p[2]);
        vst1q_u32(state[3].as_mut_ptr(), p[3]);
        vst1q_u32(state[4].as_mut_ptr(), p[4]);
    }
}

/// Loads 4 full 16-byte blocks (64 bytes) via `ld4` into five 26-bit limbs
/// (`uint32x4_t`, lanes `[0, 1, 2, 3]`) with the `2^128` bit set.
#[inline(always)]
unsafe fn load_4blocks_neon(
    ptr: *const u8,
    mask26: uint32x4_t,
    hibit: uint32x4_t,
) -> [uint32x4_t; 5] {
    // SAFETY: caller guarantees 64 readable bytes at `ptr`; `stdarch`'s
    // `vld4q_u32` lowers to an `align 1` load on AArch64.
    let w = unsafe { vld4q_u32(ptr.cast()) };
    let w0 = w.0;
    let w1 = w.1;
    let w2 = w.2;
    let w3 = w.3;

    // SAFETY: NEON is enabled on the `aarch64` backend.
    unsafe {
        let m0 = vandq_u32(w0, mask26);
        let m1 = vandq_u32(vsliq_n_u32::<6>(vshrq_n_u32::<26>(w0), w1), mask26);
        let m2 = vandq_u32(vsliq_n_u32::<12>(vshrq_n_u32::<20>(w1), w2), mask26);
        let m3 = vandq_u32(vsliq_n_u32::<18>(vshrq_n_u32::<14>(w2), w3), mask26);
        let m4 = vorrq_u32(vshrq_n_u32::<8>(w3), hibit);
        [m0, m1, m2, m3, m4]
    }
}

#[inline(always)]
unsafe fn mul_lane<const LANE: i32>(x: uint32x4_t, k: uint32x4_t) -> (uint64x2_t, uint64x2_t) {
    // SAFETY: NEON is enabled; `LANE` is in `0..4`.
    unsafe {
        (
            vmull_laneq_u32::<LANE>(vget_low_u32(x), k),
            vmull_high_laneq_u32::<LANE>(x, k),
        )
    }
}

#[inline(always)]
unsafe fn mla_lane<const LANE: i32>(
    acc: (uint64x2_t, uint64x2_t),
    x: uint32x4_t,
    k: uint32x4_t,
) -> (uint64x2_t, uint64x2_t) {
    // SAFETY: NEON is enabled; `LANE` is in `0..4`.
    unsafe {
        (
            vmlal_laneq_u32::<LANE>(acc.0, vget_low_u32(x), k),
            vmlal_high_laneq_u32::<LANE>(acc.1, x, k),
        )
    }
}

#[inline(always)]
unsafe fn addw(acc: (uint64x2_t, uint64x2_t), x: uint32x4_t) -> (uint64x2_t, uint64x2_t) {
    // SAFETY: NEON is enabled.
    unsafe { (vaddw_u32(acc.0, vget_low_u32(x)), vaddw_high_u32(acc.1, x)) }
}

/// Schoolbook 5x5 product `x * k (mod 2^130 - 5)` into five 64-bit accumulator pairs.
#[inline(always)]
unsafe fn mul_5x5(x: [uint32x4_t; 5], k: KeyVec) -> [(uint64x2_t, uint64x2_t); 5] {
    // SAFETY: NEON is enabled.
    unsafe {
        let d = [
            mul_lane::<0>(x[0], k.k0123),
            mul_lane::<1>(x[0], k.k0123),
            mul_lane::<2>(x[0], k.k0123),
            mul_lane::<3>(x[0], k.k0123),
            mul_lane::<0>(x[0], k.k4s),
        ];
        mac_tail(d, x, k)
    }
}

/// Accumulates `x * k (mod 2^130 - 5)` into `d`.
#[inline(always)]
unsafe fn mac_5x5(
    mut d: [(uint64x2_t, uint64x2_t); 5],
    x: [uint32x4_t; 5],
    k: KeyVec,
) -> [(uint64x2_t, uint64x2_t); 5] {
    // SAFETY: NEON is enabled.
    unsafe {
        d[0] = mla_lane::<0>(d[0], x[0], k.k0123);
        d[1] = mla_lane::<1>(d[1], x[0], k.k0123);
        d[2] = mla_lane::<2>(d[2], x[0], k.k0123);
        d[3] = mla_lane::<3>(d[3], x[0], k.k0123);
        d[4] = mla_lane::<0>(d[4], x[0], k.k4s);
        mac_tail(d, x, k)
    }
}

#[inline(always)]
unsafe fn mac_tail(
    mut d: [(uint64x2_t, uint64x2_t); 5],
    x: [uint32x4_t; 5],
    k: KeyVec,
) -> [(uint64x2_t, uint64x2_t); 5] {
    // SAFETY: NEON is enabled.
    unsafe {
        d[0] = mla_lane::<0>(d[0], x[1], k.k54);
        d[1] = mla_lane::<0>(d[1], x[1], k.k0123);
        d[2] = mla_lane::<1>(d[2], x[1], k.k0123);
        d[3] = mla_lane::<2>(d[3], x[1], k.k0123);
        d[4] = mla_lane::<3>(d[4], x[1], k.k0123);

        d[0] = mla_lane::<3>(d[0], x[2], k.k4s);
        d[1] = mla_lane::<0>(d[1], x[2], k.k54);
        d[2] = mla_lane::<0>(d[2], x[2], k.k0123);
        d[3] = mla_lane::<1>(d[3], x[2], k.k0123);
        d[4] = mla_lane::<2>(d[4], x[2], k.k0123);

        d[0] = mla_lane::<2>(d[0], x[3], k.k4s);
        d[1] = mla_lane::<3>(d[1], x[3], k.k4s);
        d[2] = mla_lane::<0>(d[2], x[3], k.k54);
        d[3] = mla_lane::<0>(d[3], x[3], k.k0123);
        d[4] = mla_lane::<1>(d[4], x[3], k.k0123);

        d[0] = mla_lane::<1>(d[0], x[4], k.k4s);
        d[1] = mla_lane::<2>(d[1], x[4], k.k4s);
        d[2] = mla_lane::<3>(d[2], x[4], k.k4s);
        d[3] = mla_lane::<0>(d[3], x[4], k.k54);
        d[4] = mla_lane::<0>(d[4], x[4], k.k0123);
        d
    }
}

#[inline(always)]
unsafe fn reduce_neon(d: [(uint64x2_t, uint64x2_t); 5], mask26_64: uint64x2_t) -> [uint32x4_t; 5] {
    let [d0, mut d1, mut d2, d3, mut d4] = d;
    // SAFETY: NEON is enabled.
    unsafe {
        // 1) d0 -> d1 and d3 -> d4
        let c0_lo = vshrq_n_u64::<26>(d0.0);
        let c0_hi = vshrq_n_u64::<26>(d0.1);
        let mut h0_lo = vandq_u64(d0.0, mask26_64);
        let mut h0_hi = vandq_u64(d0.1, mask26_64);
        d1.0 = vaddq_u64(d1.0, c0_lo);
        d1.1 = vaddq_u64(d1.1, c0_hi);

        let c3_lo = vshrq_n_u64::<26>(d3.0);
        let c3_hi = vshrq_n_u64::<26>(d3.1);
        let mut h3_lo = vandq_u64(d3.0, mask26_64);
        let mut h3_hi = vandq_u64(d3.1, mask26_64);
        d4.0 = vaddq_u64(d4.0, c3_lo);
        d4.1 = vaddq_u64(d4.1, c3_hi);

        // 2) d1 -> d2 and d4 -> h0 (*5)
        let c1_lo = vshrq_n_u64::<26>(d1.0);
        let c1_hi = vshrq_n_u64::<26>(d1.1);
        let mut h1_lo = vandq_u64(d1.0, mask26_64);
        let mut h1_hi = vandq_u64(d1.1, mask26_64);
        d2.0 = vaddq_u64(d2.0, c1_lo);
        d2.1 = vaddq_u64(d2.1, c1_hi);

        let c4_lo = vshrq_n_u64::<26>(d4.0);
        let c4_hi = vshrq_n_u64::<26>(d4.1);
        let mut h4_lo = vandq_u64(d4.0, mask26_64);
        let mut h4_hi = vandq_u64(d4.1, mask26_64);
        h0_lo = vaddq_u64(h0_lo, vaddq_u64(c4_lo, vshlq_n_u64::<2>(c4_lo)));
        h0_hi = vaddq_u64(h0_hi, vaddq_u64(c4_hi, vshlq_n_u64::<2>(c4_hi)));

        // 3) d2 -> h3 and h0 -> h1
        let c2_lo = vshrq_n_u64::<26>(d2.0);
        let c2_hi = vshrq_n_u64::<26>(d2.1);
        let h2_lo = vandq_u64(d2.0, mask26_64);
        let h2_hi = vandq_u64(d2.1, mask26_64);
        h3_lo = vaddq_u64(h3_lo, c2_lo);
        h3_hi = vaddq_u64(h3_hi, c2_hi);

        let c0b_lo = vshrq_n_u64::<26>(h0_lo);
        let c0b_hi = vshrq_n_u64::<26>(h0_hi);
        h0_lo = vandq_u64(h0_lo, mask26_64);
        h0_hi = vandq_u64(h0_hi, mask26_64);
        h1_lo = vaddq_u64(h1_lo, c0b_lo);
        h1_hi = vaddq_u64(h1_hi, c0b_hi);

        // 4) h3 -> h4
        let c3b_lo = vshrq_n_u64::<26>(h3_lo);
        let c3b_hi = vshrq_n_u64::<26>(h3_hi);
        h3_lo = vandq_u64(h3_lo, mask26_64);
        h3_hi = vandq_u64(h3_hi, mask26_64);
        h4_lo = vaddq_u64(h4_lo, c3b_lo);
        h4_hi = vaddq_u64(h4_hi, c3b_hi);

        [
            vuzp1q_u32(vreinterpretq_u32_u64(h0_lo), vreinterpretq_u32_u64(h0_hi)),
            vuzp1q_u32(vreinterpretq_u32_u64(h1_lo), vreinterpretq_u32_u64(h1_hi)),
            vuzp1q_u32(vreinterpretq_u32_u64(h2_lo), vreinterpretq_u32_u64(h2_hi)),
            vuzp1q_u32(vreinterpretq_u32_u64(h3_lo), vreinterpretq_u32_u64(h3_hi)),
            vuzp1q_u32(vreinterpretq_u32_u64(h4_lo), vreinterpretq_u32_u64(h4_hi)),
        ]
    }
}

/// Fused 8-block NEON step: `P <- reduce(P * r^8 + M1 * r^4 + M2)`.
#[inline(always)]
unsafe fn step_8blocks(
    p: [uint32x4_t; 5],
    chunk: &[u8; 128],
    a: KeyVec,
    b: KeyVec,
    mask26_32: uint32x4_t,
    hibit_32: uint32x4_t,
    mask26_64: uint64x2_t,
) -> [uint32x4_t; 5] {
    // SAFETY: NEON is enabled; `chunk` is 128 readable bytes.
    unsafe {
        let d = mul_5x5(p, a);
        let m1 = load_4blocks_neon(chunk.as_ptr(), mask26_32, hibit_32);
        let d = mac_5x5(d, m1, b);
        let m2 = load_4blocks_neon(chunk.as_ptr().add(64), mask26_32, hibit_32);
        let d = [
            addw(d[0], m2[0]),
            addw(d[1], m2[1]),
            addw(d[2], m2[2]),
            addw(d[3], m2[3]),
            addw(d[4], m2[4]),
        ];
        reduce_neon(d, mask26_64)
    }
}

/// 4-block tail step: `P <- reduce(P * r^4 + M)`.
#[inline(always)]
unsafe fn step_4blocks(
    p: [uint32x4_t; 5],
    chunk4: &[u8; 64],
    b: KeyVec,
    mask26_32: uint32x4_t,
    hibit_32: uint32x4_t,
    mask26_64: uint64x2_t,
) -> [uint32x4_t; 5] {
    // SAFETY: NEON is enabled; `chunk4` is 64 readable bytes.
    unsafe {
        let d = mul_5x5(p, b);
        let m = load_4blocks_neon(chunk4.as_ptr(), mask26_32, hibit_32);
        let d = [
            addw(d[0], m[0]),
            addw(d[1], m[1]),
            addw(d[2], m[2]),
            addw(d[3], m[3]),
            addw(d[4], m[4]),
        ];
        reduce_neon(d, mask26_64)
    }
}
```
-/

namespace rind.spec.poly1305.simd

/-- Physical index of each logical block, also the inverse permutation used
at the store. AVX2 unpacks within each 128-bit half. NEON uses vld4q. -/
inductive Layout where
  | avx2
  | neon

def Layout.index : Layout → Fin 4 → Fin 4
  | .avx2, 1 => 2
  | .avx2, 2 => 1
  | _, i => i

theorem Layout.inverse (o : Layout) : ∀ i, o.index (o.index i) = i := by
  cases o <;> decide

abbrev Group := Fin 4 → BitVec 128
abbrev Vector := Fin 4 → Lane

def block (m : Group) (i : Fin 4) := (m i).toNat + 2 ^ 128

def load (o : Layout) (m : Group) (i : Fin 4) := unpack (block m (o.index i))

structure Keys where
  r4 : Lane
  r8 : Lane

def Keys.Valid (k : Keys) (r : Nat) : Prop :=
  k.r4.tight ∧ k.r8.tight ∧ k.r4.value % (2^130 - 5) = r^4 % (2^130 - 5) ∧
    k.r8.value % (2^130 - 5) = r^8 % (2^130 - 5)

/-- Each product has five rows, the second accumulated directly into the
first. Both drivers add the last message vector before carrying. -/
def eight (o : Layout) (k : Keys) (p : Vector) (mn : Group × Group) : Vector :=
  fun i => (((p i).mul k.r8).add ((load o mn.1 i).mul k.r4) |>.add (load o mn.2 i)).reduce

def four (o : Layout) (k : Keys) (p : Vector) (m : Group) : Vector :=
  fun i => (((p i).mul k.r4).add (load o m i)).reduce

/-- The AVX2 caller holds Mcdt from before the first load through the last
store. It has no effect on the integer values. -/
def run (o : Layout) (k : Keys) (p : Vector) (chunks : List (Group × Group))
    (extra : Option Group) : Vector :=
  let q := chunks.foldl (eight o k) (p ∘ o.index)
  let z := match extra with
    | some m => four o k q m
    | none => q
  z ∘ o.index

def eval (r : Nat) (v : Fin 4 → Nat) := horner r (v 0) (v 1) (v 2) (v 3)

def serial (r h : Nat) (m : Group) :=
  horner r (h + block m 0) (block m 1) (block m 2) (block m 3)

def advance (r : Nat) (v : Fin 4 → Nat) (m : Group) : Fin 4 → Nat :=
  fun i => v i * r^4 + block m i

theorem advance_eval (r : Nat) (v : Fin 4 → Nat) (m : Group) :
    eval r (advance r v m) = serial r (eval r v) m := horner_four _ _ _ _ _ _ _ _ _

abbrev P := 2^130 - 5

private theorem product {x y u v : Nat} (h : x % P = y % P) (g : u % P = v % P) :
    x * u % P = y * v % P := by rw [Nat.mul_mod, h, g, ← Nat.mul_mod]

private theorem sum {x y u v : Nat} (h : x % P = y % P) (g : u % P = v % P) :
    (x + u) % P = (y + v) % P := by rw [Nat.add_mod, h, g, ← Nat.add_mod]

theorem eval_congr (r : Nat) {v w : Fin 4 → Nat} (h : ∀ i, v i % P = w i % P) :
    eval r v % P = eval r w % P :=
  product (sum (product (sum (product (sum (product (h 0) rfl) (h 1)) rfl)
    (h 2)) rfl) (h 3)) rfl

def Represents (o : Layout) (p : Vector) (v : Fin 4 → Nat) : Prop :=
  ∀ i, (p (o.index i)).bounded ∧ (p (o.index i)).value % P = v i % P

private theorem loaded (o : Layout) (m : Group) (i : Fin 4) :
    (load o m (o.index i)).tight ∧ (load o m (o.index i)).value = block m i := by
  rw [load, o.inverse]
  exact message (m i).isLt

theorem eight_spec {o : Layout} {r : Nat} {k : Keys} {p : Vector} {v : Fin 4 → Nat}
    (hk : k.Valid r) (hp : Represents o p v) (m n : Group) :
    Represents o (eight o k p (m,n)) (advance r (advance r v m) n) := by
  intro i
  obtain ⟨ht, he⟩ := loaded o m i
  obtain ⟨hu, hf⟩ := loaded o n i
  obtain ⟨hb, hv⟩ := fused_step (hp i).1 hk.2.1 ht hk.1 hu
  refine ⟨hb, hv.trans ?_⟩
  rw [he, hf, fuse_rhs]
  exact sum (sum (product (hp i).2 hk.2.2.2) (product rfl hk.2.2.1)) rfl
where
  fuse_rhs : ∀ i, advance r (advance r v m) n i =
      v i * r ^ 8 + block m i * r ^ 4 + block n i := fun _ => (fuse _ _ _ _).symm

theorem four_spec {o : Layout} {r : Nat} {k : Keys} {p : Vector} {v : Fin 4 → Nat}
    (hk : k.Valid r) (hp : Represents o p v) (m : Group) :
    Represents o (four o k p m) (advance r v m) := by
  intro i
  obtain ⟨ht, he⟩ := loaded o m i
  obtain ⟨hb, hv⟩ := tail_step (hp i).1 hk.1 ht
  refine ⟨hb, hv.trans ?_⟩
  rw [he]
  exact sum (product (hp i).2 hk.2.2.1) rfl

/-- One accumulated vector per pair of four-block groups. -/
theorem loop_spec {o : Layout} {r : Nat} {k : Keys} (hk : k.Valid r)
    (chunks : List (Group × Group)) {q : Vector} {v : Fin 4 → Nat} (hq : Represents o q v) :
    Represents o (chunks.foldl (eight o k) q)
      ((chunks.flatMap fun mn => [mn.1, mn.2]).foldl (advance r) v) := by
  induction chunks generalizing q v with
  | nil => exact hq
  | cons mn rest ih =>
    obtain ⟨m,n⟩ := mn
    simp only [List.foldl_cons, List.flatMap_cons, List.cons_append, List.nil_append]
    exact ih (eight_spec hk hq m n)

theorem serial_eval (r : Nat) (ms : List Group) (v : Fin 4 → Nat) :
    eval r (ms.foldl (advance r) v) = ms.foldl (serial r) (eval r v) := by
  induction ms generalizing v with
  | nil => rfl
  | cons m ms ih => rw [List.foldl_cons, List.foldl_cons, ih, advance_eval]

/-- Compare in message order, without permuting the serial specification. -/
theorem run_spec (o : Layout) {r : Nat} {k : Keys} (hk : k.Valid r)
    (chunks : List (Group × Group)) (extra : Option Group) (p : Vector) (hp : ∀ i, (p i).bounded) :
    let q := run o k p chunks extra
    (∀ i, (q i).bounded) ∧ eval r (Lane.value ∘ q) % P =
      ((chunks.flatMap fun mn => [mn.1, mn.2]) ++ extra.toList).foldl (serial r)
        (eval r (Lane.value ∘ p)) % P := by
  have hi : Represents o (p ∘ o.index) (Lane.value ∘ p) := by
    intro i
    simp only [Function.comp_apply, o.inverse]
    exact ⟨hp i, trivial⟩
  have hl := loop_spec hk chunks hi
  let ms := (chunks.flatMap fun mn => [mn.1, mn.2]) ++ extra.toList
  have ht : Represents o ((run o k p chunks extra) ∘ o.index)
      (ms.foldl (advance r) (Lane.value ∘ p)) := by
    have inv (q : Vector) : (q ∘ o.index) ∘ o.index = q := by
      funext i
      simp only [Function.comp_apply, o.inverse]
    unfold run ms
    rw [inv, List.foldl_append]
    cases extra with
    | none => exact hl
    | some m => exact four_spec hk hl m
  simp only [Represents, Function.comp_apply, o.inverse] at ht
  refine ⟨fun i => (ht i).1, ?_⟩
  rw [← serial_eval]
  exact eval_congr r (fun i => (ht i).2)

end rind.spec.poly1305.simd
