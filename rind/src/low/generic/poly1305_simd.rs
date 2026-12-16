// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Shared scalar setup, buffering, and finalization for 4-way 26-bit SIMD
//! Poly1305 on `x86_64` (AVX2) and `aarch64` (NEON).
//!
//! # Strategy
//!
//! [`State`] wraps the Lean-proven scalar [`Poly1305`] from
//! `low::generic::poly1305`. Short inputs and small streaming pieces (`< 1024`
//! bytes per `add_bytes` call), trailing blocks, and `finish` delegate directly
//! to that scalar implementation, paying zero SIMD entry/exit, zero power
//! precomputation, and zero Intel MCDT overhead. Calls of 1024 bytes or more
//! fold the running scalar accumulator `h` into lane 0 of the first four
//! blocks, run fused 8-block steps (`P <- P * r^8 + M1 * r^4 + M2`) plus an
//! optional final 4-block step (`P <- P * r^4 + M`) in SIMD, and fold the four
//! lanes back into `h` via scalar Horner's rule using `poly1305::mul`. Key
//! powers `r^4` and `r^8` are computed lazily once and cached across calls.
//!
//! # Correctness and reduction bounds (modulo `p = 2^130 - 5`)
//!
//! Each lane holds an accumulator in five radix-`2^26` limbs `(p0, p1, p2, p3, p4)`
//! representing `sum_{i=0..4} p_i * 2^(26*i) (mod p)`.
//!
//! ## Key powers (`r^4`, `r^8`)
//!
//! [`mul26`] multiplies two values whose limbs are each strictly below `2^26`,
//! using `5 * b_i < 5 * 2^26 < 2^29` for terms at or above `2^130` (`2^130 == 5 mod p`).
//! Every partial sum satisfies `d_j < 21 * 2^52 < 2^57 << 2^64`. After the initial
//! carry sweep (`0 -> 1 -> 2 -> 3 -> 4 -> 0 -> 1`), limb 1 may reach `2^26 + 24`,
//! so one final carry sweep (`1 -> 2 -> 3 -> 4 -> 0 -> 1`) leaves every output limb
//! strictly below `2^26`: if the carry out of limb 4 is 1, then limb 1 wrapped to at
//! most `24`, limbs 2..=4 wrapped to 0, and adding `5` to limb 0 carries at most 1
//! into limb 1 (at most `25 < 2^26`). Hence every limb of `r^4` and `r^8` is
//! `< 2^26`, and every pre-scaled limb `5 * r_i < 5 * 2^26 < 2^29 < 2^32`, so no
//! 32x32->64 SIMD multiply truncates.
//!
//! ## Initial lane-0 fold (`h + m0`)
//!
//! The scalar accumulator satisfies `h < 5 * 2^128` (`h[2] <= 4`), and a full
//! message block satisfies `m0 < 2 * 2^128` (`m0[2] == 1`). Their sum has
//! `sum_hi <= 6`. Folding `q = sum_hi >> 2` (`<= 1`) back as `5 * q` yields
//! `(lo128, hi)` with either `hi <= 3` or (`hi == 4` and `lo128 < 5`).
//! Unpacking into five 26-bit limbs gives `p0..p3 < 2^26` and `p4 <= 2^26 < 2^26 + 28`.
//! Lanes 1..3 hold `m1..m3` directly with all limbs `< 2^26`.
//!
//! ## 8-block and 4-block SIMD steps
//!
//! Loop invariant: before each SIMD step, every lane satisfies
//! `p0, p2, p3 < 2^26`, `p1 < 2^26 + 52`, and `p4 < 2^26 + 28`. Every limb is
//! below `2^27 << 2^32`, so no 32x32->64 SIMD multiply truncates.
//!
//! With `A = r^8`, `B = r^4`, and message blocks `M1, M2` all having limbs `< 2^26`,
//! the fused 8-block dual-multiply-accumulate sums `P * r^8 + M1 * r^4 + M2` satisfy:
//! - `d0 < 42.001 * 2^52 < 2^58 << 2^64`
//! - `d1 < 34.001 * 2^52 < 2^58`
//! - `d2 < 26.001 * 2^52 < 2^57`
//! - `d3 < 18.001 * 2^52 < 2^57`
//! - `d4 < 10.001 * 2^52 < 2^56`
//!
//! Two parallel carry chains (`d0 -> d1 -> d2` and `d3 -> d4 -> h0` via `*5`,
//! then `d2 -> h3 -> h4` and `h0 -> h1`) preserve the value modulo `p` and produce:
//! - `c4 <= 10 * 2^26`, so `h0 + 5*c4 <= 51 * 2^26 - 1`, giving `c0' <= 50` and
//!   `h1' <= 2^26 + 49 < 2^26 + 52`;
//! - `c2 <= 26 * 2^26`, so `h3 + c2 <= 27 * 2^26 - 1`, giving `c3' <= 26` and
//!   `h4' <= 2^26 + 25 < 2^26 + 28`;
//! - `h0', h2', h3' < 2^26`.
//!
//! The optional final 4-block step `P * r^4 + M` has sums strictly below half
//! those of the 8-block step, so the same carry reduction closes the invariant
//! with `h1' <= 2^26 + 25` and `h4' <= 2^26 + 13`.
//!
//! ## Final Horner fold
//!
//! After absorbing `N = 4 * m` blocks (`m >= 3`) with initial lane 0 = `h + m_0`
//! and lanes 1..3 = `m_1..m_3`, lane `j` holds
//! `(j == 0 ? h * r^(N - 4) : 0) + sum_{t=0..m-1} m_{4t+j} * r^(4(m-1-t)) (mod p)`.
//! Evaluating `h' <- (h' + lane_j) * r (mod p)` for `j = 0, 1, 2, 3` produces
//! `h * r^N + sum_{i=0..N-1} m_i * r^(N-i) (mod p)`, matching sequential Poly1305.
//! Before each scalar multiply, folding `q = sum_hi >> 2` back as `5 * q` keeps
//! `h' < 5 * 2^128` (`h'[2] <= 4 < 8`), meeting `poly1305::mul`'s bound.

use super::poly1305::{Poly1305, mul as mul_scalar, read64};
use crate::low::ct;

const MASK26: u64 = 0x03ff_ffff;
const MASK26_U32: u32 = 0x03ff_ffff;

/// Minimum single-call input length (in bytes) to enter the 4-way SIMD kernel.
/// Shorter calls (`<= 768` B pieces and short AAD) stay on the proven scalar
/// path with zero SIMD or Intel MCDT overhead, avoiding the 512–768 B
/// regressions measured on Xeon 6973P-C and Neoverse V3 while winning from
/// 1024 B upward across Xeon 6973P-C, Apple M5 Pro, and Neoverse V3. After
/// completing up to 15 buffered bytes, at least 1009 bytes (63 whole blocks)
/// remain, amortizing SIMD entry, lazy key powers, and the 4-lane fold.
const MIN_SIMD_BYTES: usize = 1024;

/// Hybrid scalar + lazy 4-way 26-bit SIMD Poly1305 state.
pub(crate) struct State {
    /// Proven scalar Poly1305 state (`h < 5 * 2^128`, `h[2] <= 4`).
    scalar: Poly1305,
    /// `r^4 mod (2^130 - 5)` in canonical `< 2^26` limbs (valid when `has_powers`).
    r4: [u32; 5],
    /// `r^8 mod (2^130 - 5)` in canonical `< 2^26` limbs (valid when `has_powers`).
    r8: [u32; 5],
    /// Whether `r4` and `r8` have been computed.
    has_powers: bool,
}

// All zeroes is a valid empty state (`Poly1305` is `Zeroable`, `has_powers = false`).
impl crate::low::Zeroable for State {}

impl State {
    pub(crate) fn new(key: &[u8; 32]) -> Self {
        Self {
            scalar: Poly1305::new(key),
            r4: [0; 5],
            r8: [0; 5],
            has_powers: false,
        }
    }

    /// `kernel` takes the lanes, `r^4`, `r^8`, the 8-block chunks and the
    /// optional 4-block tail, and returns the lanes after them.
    // By value, not `&mut`: Aeneas drops what an `FnOnce` writes through a
    // borrowed argument.
    #[inline]
    pub(crate) fn add_bytes<F>(&mut self, bytes: &[u8], kernel: F)
    where
        F: FnOnce(
            [[u32; 4]; 5],
            &[u32; 5],
            &[u32; 5],
            &[[u8; 128]],
            Option<&[u8; 64]>,
        ) -> [[u32; 4]; 5],
    {
        if bytes.len() < MIN_SIMD_BYTES {
            self.scalar.add_bytes(bytes);
            return;
        }
        self.add_bytes_simd(bytes, kernel);
    }

    #[inline(never)]
    fn add_bytes_simd<F>(&mut self, bytes: &[u8], kernel: F)
    where
        F: FnOnce(
            [[u32; 4]; 5],
            &[u32; 5],
            &[u32; 5],
            &[[u8; 128]],
            Option<&[u8; 64]>,
        ) -> [[u32; 4]; 5],
    {
        let bytes = self.scalar.bw.add_leading(bytes);
        if let Some(block) = self.scalar.bw.take() {
            self.scalar.process_whole_block(&block);
        }

        // `add_bytes` ensures `bytes.len() >= MIN_SIMD_BYTES` (1024) on entry,
        // and `add_leading` consumes at most 15 bytes, leaving >= 1009 >= 192
        // bytes (4 initial blocks plus at least seven 8-block SIMD chunks).
        let (first4, rest) = bytes
            .split_first_chunk::<64>()
            .expect("add_bytes requires >= 1024 bytes and add_leading takes <= 15");

        if !self.has_powers {
            let (r4, r8) = compute_powers(self.scalar.r);
            self.r4 = r4;
            self.r8 = r8;
            self.has_powers = true;
        }

        let p = init_4lanes(&self.scalar.h, first4);
        let (chunks8, rem) = rest.as_chunks::<128>();
        // `rem` is under 128 bytes, so this is at most one chunk. Aeneas cannot
        // translate a `match` on `split_first_chunk` that rebinds both parts.
        let (extra4, tail_bytes) = rem.as_chunks::<64>();

        let p = kernel(p, &self.r4, &self.r8, chunks8, extra4.first());

        // Horner fold of the four lanes back into scalar `h`.
        let mut h = [0u64; 3];
        for lane in 0..4 {
            let (lo128, hi) = lane_to_u128_hi(&p, lane);
            add_and_fold(&mut h, lo128, hi);
            mul_scalar(&mut h, &self.scalar.r);
        }
        self.scalar.h = h;

        let (full_blocks, remainder) = tail_bytes.as_chunks::<16>();
        for block in full_blocks {
            self.scalar.process_whole_block(block);
        }
        self.scalar.bw.add_trailing(remainder);
    }

    pub(crate) fn finish(self) -> [u8; 16] {
        self.scalar.finish()
    }
}

#[inline]
fn read32(bytes: &[u8]) -> u32 {
    u32::from_le_bytes(bytes.try_into().expect("callers pass 4-byte ranges"))
}

/// Initializes the 4-lane accumulator: lane 0 = `fold(h + m0)`, lanes 1..3 = `m1..m3`.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "first4 has 64 bytes and lane is in 1..4, so lane * 16 + 16 <= 64"
)]
fn init_4lanes(h: &[u64; 3], first4: &[u8; 64]) -> [[u32; 4]; 5] {
    let mut p = [[0u32; 4]; 5];

    // Lane 0: fold `h + block[0]` into 5 x 26-bit limbs (`p0..p3 < 2^26`, `p4 <= 2^26`).
    let b0_lo = read64(&first4[0..8]);
    let b0_hi = read64(&first4[8..16]);
    let h_lo128 = u128::from(h[0]) | (u128::from(h[1]) << 64);
    let b_lo128 = u128::from(b0_lo) | (u128::from(b0_hi) << 64);
    let (sum_lo, c1) = h_lo128.overflowing_add(b_lo128);
    let sum_hi = h[2].wrapping_add(1).wrapping_add(u64::from(c1)); // <= 6
    let q = sum_hi >> 2; // <= 1
    let (lo128, c2) = sum_lo.overflowing_add(u128::from(q.wrapping_mul(5)));
    let hi = (sum_hi & 3).wrapping_add(u64::from(c2)); // <= 4 (if 4, lo128 < 5)

    let lo = lo128 as u64;
    let mid = (lo128 >> 64) as u64;
    p[0][0] = (lo as u32) & MASK26_U32;
    p[1][0] = ((lo >> 26) as u32) & MASK26_U32;
    p[2][0] = (((lo >> 52) | (mid << 12)) as u32) & MASK26_U32;
    p[3][0] = ((mid >> 14) as u32) & MASK26_U32;
    p[4][0] = ((mid >> 40) as u32) | ((hi as u32) << 24);

    // Lanes 1..3: unpack blocks 1..3 directly with `2^128` bit set.
    for lane in 1..4 {
        let b = &first4[lane * 16..(lane + 1) * 16];
        p[0][lane] = read32(&b[0..4]) & MASK26_U32;
        p[1][lane] = (read32(&b[3..7]) >> 2) & MASK26_U32;
        p[2][lane] = (read32(&b[6..10]) >> 4) & MASK26_U32;
        p[3][lane] = (read32(&b[9..13]) >> 6) & MASK26_U32;
        p[4][lane] = (read32(&b[12..16]) >> 8) | (1 << 24);
    }

    p
}

/// Computes `(r^4, r^8)` modulo `2^130 - 5`, with every limb strictly `< 2^26`.
fn compute_powers(r: [u64; 2]) -> ([u32; 5], [u32; 5]) {
    let r1 = [
        (r[0] as u32) & MASK26_U32,
        ((r[0] >> 26) as u32) & MASK26_U32,
        (((r[0] >> 52) | (r[1] << 12)) as u32) & MASK26_U32,
        ((r[1] >> 14) as u32) & MASK26_U32,
        ((r[1] >> 40) as u32) & MASK26_U32,
    ];
    let r2 = mul26(r1, r1);
    let r4 = mul26(r2, r2);
    let r8 = mul26(r4, r4);
    (r4, r8)
}

/// Each limb as a `u64`.
// Not `map(u64::from)`, a trait method as a value, which Aeneas cannot
// translate, so `proofs/` can prove `mul26`.
#[inline(always)]
fn widen(x: [u32; 5]) -> [u64; 5] {
    [
        u64::from(x[0]),
        u64::from(x[1]),
        u64::from(x[2]),
        u64::from(x[3]),
        u64::from(x[4]),
    ]
}

/// Multiplies two canonical `< 2^26`-limb numbers modulo `2^130 - 5`, returning
/// canonical `< 2^26` limbs (see module doc for proof).
fn mul26(a: [u32; 5], b: [u32; 5]) -> [u32; 5] {
    let a = widen(a);
    let b = widen(b);
    let s1 = b[1].wrapping_mul(5);
    let s2 = b[2].wrapping_mul(5);
    let s3 = b[3].wrapping_mul(5);
    let s4 = b[4].wrapping_mul(5);

    let d0 = a[0]
        .wrapping_mul(b[0])
        .wrapping_add(a[1].wrapping_mul(s4))
        .wrapping_add(a[2].wrapping_mul(s3))
        .wrapping_add(a[3].wrapping_mul(s2))
        .wrapping_add(a[4].wrapping_mul(s1));
    let d1 = a[0]
        .wrapping_mul(b[1])
        .wrapping_add(a[1].wrapping_mul(b[0]))
        .wrapping_add(a[2].wrapping_mul(s4))
        .wrapping_add(a[3].wrapping_mul(s3))
        .wrapping_add(a[4].wrapping_mul(s2));
    let d2 = a[0]
        .wrapping_mul(b[2])
        .wrapping_add(a[1].wrapping_mul(b[1]))
        .wrapping_add(a[2].wrapping_mul(b[0]))
        .wrapping_add(a[3].wrapping_mul(s4))
        .wrapping_add(a[4].wrapping_mul(s3));
    let d3 = a[0]
        .wrapping_mul(b[3])
        .wrapping_add(a[1].wrapping_mul(b[2]))
        .wrapping_add(a[2].wrapping_mul(b[1]))
        .wrapping_add(a[3].wrapping_mul(b[0]))
        .wrapping_add(a[4].wrapping_mul(s4));
    let d4 = a[0]
        .wrapping_mul(b[4])
        .wrapping_add(a[1].wrapping_mul(b[3]))
        .wrapping_add(a[2].wrapping_mul(b[2]))
        .wrapping_add(a[3].wrapping_mul(b[1]))
        .wrapping_add(a[4].wrapping_mul(b[0]));

    let mut h0 = d0 & MASK26;
    let d1 = d1.wrapping_add(d0 >> 26);
    let mut h1 = d1 & MASK26;
    let d2 = d2.wrapping_add(d1 >> 26);
    let mut h2 = d2 & MASK26;
    let d3 = d3.wrapping_add(d2 >> 26);
    let mut h3 = d3 & MASK26;
    let d4 = d4.wrapping_add(d3 >> 26);
    let mut h4 = d4 & MASK26;

    // Fold carry out of limb 4 (`<= 5 * 2^26`) back into limb 0 as `5 * c`.
    let d0 = h0.wrapping_add((d4 >> 26).wrapping_mul(5));
    h0 = d0 & MASK26;
    let d1 = h1.wrapping_add(d0 >> 26);
    h1 = d1 & MASK26;
    let d2 = h2.wrapping_add(d1 >> 26);
    h2 = d2 & MASK26;
    let d3 = h3.wrapping_add(d2 >> 26);
    h3 = d3 & MASK26;
    let d4 = h4.wrapping_add(d3 >> 26);
    h4 = d4 & MASK26;

    // Final carry `d4 >> 26` is 0 or 1; if 1, `h1 <= 24`, so adding `<= 1`
    // keeps every limb strictly `< 2^26`.
    let d0 = h0.wrapping_add((d4 >> 26).wrapping_mul(5));
    h0 = d0 & MASK26;
    h1 = h1.wrapping_add(d0 >> 26);

    debug_assert!(ct::into_public(h0) < (1 << 26));
    debug_assert!(ct::into_public(h1) < (1 << 26));
    debug_assert!(ct::into_public(h2) < (1 << 26));
    debug_assert!(ct::into_public(h3) < (1 << 26));
    debug_assert!(ct::into_public(h4) < (1 << 26));

    [h0 as u32, h1 as u32, h2 as u32, h3 as u32, h4 as u32]
}

/// Reassembles one 5-limb lane (`p0,p2,p3 < 2^26`, `p1 < 2^26 + 52`, `p4 < 2^26 + 28`)
/// into `(lo128, hi)` with `hi <= 5`.
#[expect(clippy::indexing_slicing, reason = "caller passes lane in 0..4")]
fn lane_to_u128_hi(p: &[[u32; 4]; 5], lane: usize) -> (u128, u64) {
    let p0 = u128::from(p[0][lane]);
    let p1 = u128::from(p[1][lane]);
    let p2 = u128::from(p[2][lane]);
    let p3 = u128::from(p[3][lane]);
    let p4 = u64::from(p[4][lane]);

    let p4_lo = u128::from(p4 & 0x00ff_ffff);
    let p4_hi = p4 >> 24; // <= (2^26 + 27) >> 24 = 4

    // `p0 + (p1 << 26) + (p2 << 52) + (p3 << 78) < 2^105 << 2^128`.
    let s0123 = p0
        .wrapping_add(p1 << 26)
        .wrapping_add(p2 << 52)
        .wrapping_add(p3 << 78);
    let (lo128, carry) = s0123.overflowing_add(p4_lo << 104);
    let hi = p4_hi.wrapping_add(u64::from(carry)); // <= 5
    (lo128, hi)
}

/// Adds `(lo128, hi)` (with `hi <= 5`) to `h` (with `h[2] <= 4`) and folds
/// modulo `2^130 - 5` so the result satisfies `h < 5 * 2^128` (`h[2] <= 4 < 8`).
fn add_and_fold(h: &mut [u64; 3], lo128: u128, hi: u64) {
    let h_lo128 = u128::from(h[0]) | (u128::from(h[1]) << 64);
    let (sum_lo, c1) = h_lo128.overflowing_add(lo128);
    let sum_hi = h[2].wrapping_add(hi).wrapping_add(u64::from(c1)); // <= 10

    let q = sum_hi >> 2; // <= 2
    let (folded_lo, c2) = sum_lo.overflowing_add(u128::from(q.wrapping_mul(5)));
    let folded_hi = (sum_hi & 3).wrapping_add(u64::from(c2)); // <= 4

    h[0] = folded_lo as u64;
    h[1] = (folded_lo >> 64) as u64;
    h[2] = folded_hi;
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::Poly1305;
    use crate::low::ct;
    use crate::low::poly1305::Unbounded;
    use crate::test::file_test;

    #[test]
    fn aws_lc() {
        for test in file_test::tests("aws-lc/crypto/poly1305/poly1305_tests.txt") {
            let key: [u8; 32] = test.bytes("Key").try_into().unwrap();
            let input = test.bytes("Input");
            let expected = test.bytes("MAC");

            let mut p = Unbounded::new(&key);
            p.add_bytes(&input);
            assert_eq!(p.finish(), &expected[..], "one-shot {test}");

            let (head, tail) = input.split_at(input.len() / 3);
            let mut p = Unbounded::new(&key);
            p.add_bytes(head);
            p.add_bytes(tail);
            assert_eq!(p.finish(), &expected[..], "split {test}");
        }
    }

    // Differential test of `Unbounded` (AVX2 on x86_64, NEON on aarch64) against
    // scalar `Poly1305` across short buffers, partial blocks, the 1024-byte SIMD
    // crossover, 4-block and 8-block tails, ragged piece splits mixing scalar
    // and SIMD calls on the same state, and all-0xff stress inputs. Key and
    // message are secret so `admin/ctgrind` checks constant-time execution.
    #[test]
    fn matches_scalar_ct() {
        let mut key: [u8; 32] = core::array::from_fn(|i| 0x5a ^ (i as u8).wrapping_mul(37));
        let mut msg: Vec<u8> = (0..4113u32)
            .map(|i| (i.wrapping_mul(0x9e37_79b9) >> 24) as u8)
            .collect();
        ct::secret_slice(&mut key);
        ct::secret_slice(&mut msg);

        for len in (0..=330).chain([1023, 1024, 1025, 1088, 1152, 1350, 2048, 4113]) {
            let m = &msg[..len];
            let mut want = Poly1305::new(&key);
            want.add_bytes(m);
            let want = ct::into_public(want.finish());

            for piece in [
                len.max(1),
                1,
                7,
                15,
                16,
                63,
                256,
                1023,
                1024,
                1025,
                1088,
                1152,
            ] {
                if len > 400 && piece < 15 {
                    continue;
                }
                let mut got = Unbounded::new(&key);
                for chunk in m.chunks(piece) {
                    got.add_bytes(chunk);
                }
                assert_eq!(
                    ct::into_public(got.finish()),
                    want,
                    "{len} bytes in pieces of {piece}"
                );
            }
        }

        // Mixed prefix (partial block in scalar) + large SIMD chunk + scalar tail.
        for prefix in 0..=33 {
            let m = &msg[..1500];
            let mut want = Poly1305::new(&key);
            want.add_bytes(m);
            let mut got = Unbounded::new(&key);
            got.add_bytes(&m[..prefix]);
            got.add_bytes(&m[prefix..prefix + 1100]);
            got.add_bytes(&m[prefix + 1100..]);
            assert_eq!(
                ct::into_public(got.finish()),
                ct::into_public(want.finish()),
                "prefix {prefix}"
            );
        }

        // All-ones key and message maximize limb and carry values across many
        // 8-block and 4-block steps, including with a non-zero initial `h`.
        let mut ones_key = [0xff; 32];
        let mut ones_msg = [0xff; 2064];
        ct::secret_slice(&mut ones_key);
        ct::secret_slice(&mut ones_msg);
        for len in [16, 255, 1023, 1024, 1025, 1088, 1152, 2048, 2063, 2064] {
            let mut want = Poly1305::new(&ones_key);
            want.add_bytes(&ones_msg[..len]);
            let want = ct::into_public(want.finish());

            let mut got = Unbounded::new(&ones_key);
            got.add_bytes(&ones_msg[..len]);
            assert_eq!(ct::into_public(got.finish()), want, "{len} bytes of 0xff");

            if len > 35 {
                let mut got = Unbounded::new(&ones_key);
                got.add_bytes(&ones_msg[..35]);
                got.add_bytes(&ones_msg[35..len]);
                assert_eq!(
                    ct::into_public(got.finish()),
                    want,
                    "{len} bytes of 0xff split at 35"
                );
            }
        }
    }
}
