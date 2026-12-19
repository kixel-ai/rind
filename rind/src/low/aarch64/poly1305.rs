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
