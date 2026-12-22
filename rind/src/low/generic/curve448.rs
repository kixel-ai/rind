// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Portable Ed448 scalar and point arithmetic over the shared `low::p448` field.
//!
//! Field arithmetic over `p = 2^448 - 2^224 - 1` comes from `crate::low::p448`
//! (8×56-bit Solinas limbs with OpenSSL Karatsuba products on 64-bit targets,
//! 16×28-bit fiat-crypto limbs on 32-bit targets).
//!
//! Correctness argument: every scalar and point formula follows Hamburg's
//! Goldilocks/Decaf 4-isogeny construction and RFC 8032, and is proven in Lean 4
//! (`proofs/Rind/X86_64/Curve448*.lean`) and tested differentially against the
//! independent `num-bigint` reference in `rind-tests/tests/oracle/reference.rs`, RFC 8032
//! vectors, and Wycheproof vectors.

use core::fmt;
use core::hint::black_box;

use super::curve448_tables::{
    BASEPOINT_223_ODD_MULTIPLES, BASEPOINT_COMB_TABLE, BASEPOINT_ODD_MULTIPLES,
};
use crate::low::p448::Field;
use crate::low::{Zeroable, ct};

/// Subgroup order `L = 2^446 - 0x8335dc163bb124b65129c96fde933d8d723a70aadc873d6d54a7bb0d`
/// as 7 little-endian 64-bit words.
pub(crate) const ORDER_WORDS: [u64; 7] = [
    0x2378_c292_ab58_44f3,
    0x216c_c272_8dc5_8f55,
    0xc44e_db49_aed6_3690,
    0xffff_ffff_7cca_23e9,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0x3fff_ffff_ffff_ffff,
];

/// `c = 2^446 - L` as 4 little-endian 64-bit words (`c < 2^224`).
const ORDER_C: [u64; 4] = [
    0xdc87_3d6d_54a7_bb0d,
    0xde93_3d8d_723a_70aa,
    0x3bb1_24b6_5129_c96f,
    0x0000_0000_8335_dc16,
];

/// `2 * L` as 7 little-endian 64-bit words.
const ORDER_X2: [u64; 7] = [
    0x46f1_8525_56b0_89e6,
    0x42d9_84e5_1b8b_1eaa,
    0x889d_b693_5dac_6d20,
    0xffff_fffe_f994_47d3,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0x7fff_ffff_ffff_ffff,
];

/// `4 * L` as 7 little-endian 64-bit words (`4 * L < 2^448 < 5 * L`).
const ORDER_X4: [u64; 7] = [
    0x8de3_0a4a_ad61_13cc,
    0x85b3_09ca_3716_3d54,
    0x113b_6d26_bb58_da40,
    0xffff_fffd_f328_8fa7,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
];

/// `-d_edwards = 39081` (`d = -39081` on untwisted Ed448).
const NEG_EDWARDS_D: u16 = 39081;

/// `-d_twisted = 39082` (`d' = d - 1 = -39082` on the 4-isogenous twisted curve).
const NEG_TWISTED_D: u16 = 39082;
// ===========================================================================
// Scalar arithmetic modulo L (constant-time except half_gcd_split_448)
// ===========================================================================

#[inline]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "b has fixed length 56; each 8-byte slice i*8..i*8+8 is in bounds for i in 0..7"
)]
pub(crate) fn bytes56_to_words7(b: &[u8; 56]) -> [u64; 7] {
    let mut w = [0u64; 7];
    let mut i = 0usize;
    while i < 7 {
        let o = i * 8;
        w[i] = u64::from_le_bytes([
            b[o],
            b[o + 1],
            b[o + 2],
            b[o + 3],
            b[o + 4],
            b[o + 5],
            b[o + 6],
            b[o + 7],
        ]);
        i += 1;
    }
    w
}

#[inline]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "out has fixed length 56; each 8-byte slice i*8..i*8+8 is in bounds for i in 0..7"
)]
pub(crate) fn words7_to_bytes56(w: &[u64; 7]) -> [u8; 56] {
    let mut out = [0u8; 56];
    let mut i = 0usize;
    while i < 7 {
        out[i * 8..i * 8 + 8].copy_from_slice(&w[i].to_le_bytes());
        i += 1;
    }
    out
}

/// Constant-time conditional subtraction of `m` from `x` if `x >= m`.
#[inline]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "fixed 7-word arrays; i in 0..7"
)]
fn ct_sub_if_ge(x: &mut [u64; 7], m: &[u64; 7]) {
    let mut diff = [0u64; 7];
    let mut borrow = 0u64;
    let mut i = 0usize;
    while i < 7 {
        let (v1, b1) = x[i].overflowing_sub(m[i]);
        let (v2, b2) = v1.overflowing_sub(borrow);
        diff[i] = v2;
        borrow = u64::from(b1) | u64::from(b2);
        i += 1;
    }
    // borrow == 1 => x < m => keep x; borrow == 0 => x >= m => take diff.
    let keep = black_box(0u64.wrapping_sub(borrow));
    let mut i = 0usize;
    while i < 7 {
        x[i] = (x[i] & keep) | (diff[i] & !keep);
        i += 1;
    }
}

/// Constant-time reduction of any 448-bit little-endian scalar `< 2^448` modulo `L`.
pub(crate) fn scalar_reduce_u448(bytes: &[u8; 56]) -> [u8; 56] {
    let mut w = bytes56_to_words7(bytes);
    ct_sub_if_ge(&mut w, &ORDER_X4);
    ct_sub_if_ge(&mut w, &ORDER_X2);
    ct_sub_if_ge(&mut w, &ORDER_WORDS);
    words7_to_bytes56(&w)
}

/// Constant-time reduction of a wide 15-word integer (`< 2^912`) modulo `L = 2^446 - c`.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    clippy::needless_range_loop,
    reason = "fixed-size word arrays (15, 12, 8, 7) with bounded loop indices and u128 multiply-accumulate"
)]
fn reduce_wide15_mod_l(x: &[u64; 15]) -> [u64; 7] {
    const MASK62: u64 = (1u64 << 62) - 1;

    // Step 1: x = x_lo + 2^446 * x_hi (x_lo < 2^446, x_hi < 2^466, 8 words).
    let mut x_hi = [0u64; 8];
    for i in 0..8 {
        let lo_part = x[i + 6] >> 62;
        let hi_part = if i + 7 < 15 { x[i + 7] << 2 } else { 0 };
        x_hi[i] = lo_part | hi_part;
    }

    // y = x_lo + x_hi * c (< 2^691, fits in 12 words).
    let mut y = [0u64; 12];
    y[0..6].copy_from_slice(&x[0..6]);
    y[6] = x[6] & MASK62;
    for i in 0..8 {
        let xi = x_hi[i] as u128;
        let mut carry = 0u128;
        for j in 0..4 {
            let v = (y[i + j] as u128)
                .wrapping_add(xi.wrapping_mul(ORDER_C[j] as u128))
                .wrapping_add(carry);
            y[i + j] = v as u64;
            carry = v >> 64;
        }
        for k in (i + 4)..12 {
            let v = (y[k] as u128).wrapping_add(carry);
            y[k] = v as u64;
            carry = v >> 64;
        }
    }

    // Step 2: y = y_lo + 2^446 * y_hi (y_hi < 2^245, 4 words).
    let mut y_hi = [0u64; 5];
    for i in 0..5 {
        let lo_part = y[i + 6] >> 62;
        let hi_part = if i + 7 < 12 { y[i + 7] << 2 } else { 0 };
        y_hi[i] = lo_part | hi_part;
    }

    // z = y_lo + y_hi * c (< 2^470, fits in 9 words).
    let mut z = [0u64; 9];
    z[0..6].copy_from_slice(&y[0..6]);
    z[6] = y[6] & MASK62;
    for i in 0..5 {
        let yi = y_hi[i] as u128;
        let mut carry = 0u128;
        for j in 0..4 {
            let v = (z[i + j] as u128)
                .wrapping_add(yi.wrapping_mul(ORDER_C[j] as u128))
                .wrapping_add(carry);
            z[i + j] = v as u64;
            carry = v >> 64;
        }
        for k in (i + 4)..9 {
            let v = (z[k] as u128).wrapping_add(carry);
            z[k] = v as u64;
            carry = v >> 64;
        }
    }

    // Step 3: z = z_lo + 2^446 * z_hi (z_hi < 2^26, fits in one u64).
    let z_hi = (z[6] >> 62) | (z[7] << 2);
    let mut w = [z[0], z[1], z[2], z[3], z[4], z[5], z[6] & MASK62];
    let zh = z_hi as u128;
    let mut carry = 0u128;
    for j in 0..4 {
        let v = (w[j] as u128)
            .wrapping_add(zh.wrapping_mul(ORDER_C[j] as u128))
            .wrapping_add(carry);
        w[j] = v as u64;
        carry = v >> 64;
    }
    let mut k = 4usize;
    while k < 7 {
        let v = (w[k] as u128).wrapping_add(carry);
        w[k] = v as u64;
        carry = v >> 64;
        k += 1;
    }

    // w < 2^446 + 2^250 < 2 * L, so at most two subtractions of L suffice.
    ct_sub_if_ge(&mut w, &ORDER_WORDS);
    ct_sub_if_ge(&mut w, &ORDER_WORDS);
    w
}

/// Constant-time reduction of 114 little-endian bytes (912 bits) modulo `L`.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "input has fixed length 114; 14*8 = 112 plus 2 trailing bytes are in bounds"
)]
pub(crate) fn scalar_reduce_wide_114(input: &[u8; 114]) -> [u8; 56] {
    let mut words = [0u64; 15];
    let mut i = 0usize;
    while i < 14 {
        let o = i * 8;
        words[i] = u64::from_le_bytes([
            input[o],
            input[o + 1],
            input[o + 2],
            input[o + 3],
            input[o + 4],
            input[o + 5],
            input[o + 6],
            input[o + 7],
        ]);
        i += 1;
    }
    words[14] = u64::from(u16::from_le_bytes([input[112], input[113]]));
    words7_to_bytes56(&reduce_wide15_mod_l(&words))
}

/// Constant-time `(k * a + r) mod L` for 56-byte little-endian scalars.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "7x7 schoolbook multiply + 7-word add fits in 15 words (< 2^897)"
)]
pub(crate) fn scalar_madd(k: &[u8; 56], a: &[u8; 56], r: &[u8; 56]) -> [u8; 56] {
    let kw = bytes56_to_words7(k);
    let aw = bytes56_to_words7(a);
    let rw = bytes56_to_words7(r);
    let mut prod = [0u64; 15];
    prod[0..7].copy_from_slice(&rw);
    for i in 0..7 {
        let ki = kw[i] as u128;
        let mut carry = 0u128;
        for j in 0..7 {
            let v = (prod[i + j] as u128)
                .wrapping_add(ki.wrapping_mul(aw[j] as u128))
                .wrapping_add(carry);
            prod[i + j] = v as u64;
            carry = v >> 64;
        }
        // prod[i + 7] was never written before iteration i, so it is 0 and carry < 2^64.
        prod[i + 7] = carry as u64;
    }
    words7_to_bytes56(&reduce_wide15_mod_l(&prod))
}

/// Constant-time `(a * b) mod L`.
#[inline]
pub(crate) fn scalar_mul_mod_l(a: &[u8; 56], b: &[u8; 56]) -> [u8; 56] {
    scalar_madd(a, b, &[0u8; 56])
}

/// Constant-time `(-s) mod L` for a reduced scalar `s < L`.
#[expect(clippy::indexing_slicing, reason = "fixed 7-word arrays")]
pub(crate) fn scalar_neg_mod_l(s: &[u8; 56]) -> [u8; 56] {
    let w = bytes56_to_words7(s);
    let mut nz = 0u64;
    for &x in &w {
        nz |= x;
    }
    let is_zero = u64::from(nz == 0);
    let mut out = [0u64; 7];
    let mut borrow = 0u64;
    for i in 0..7 {
        let (d1, b1) = ORDER_WORDS[i].overflowing_sub(w[i]);
        let (d2, b2) = d1.overflowing_sub(borrow);
        out[i] = d2;
        borrow = u64::from(b1) | u64::from(b2);
    }
    let mask = black_box(0u64.wrapping_sub(is_zero));
    #[expect(
        clippy::arithmetic_side_effects,
        reason = "fixed 7-word array; i in 0..7"
    )]
    {
        let mut i = 0usize;
        while i < 7 {
            out[i] &= !mask;
            i += 1;
        }
    }
    words7_to_bytes56(&out)
}

/// Constant-time division by 2 modulo `L` for a reduced scalar `s < L`.
#[expect(clippy::indexing_slicing, reason = "fixed 7-word arrays")]
fn scalar_div_by_2_words(w: [u64; 7]) -> [u64; 7] {
    let odd_mask = black_box(0u64.wrapping_sub(w[0] & 1));
    let mut sum = [0u64; 7];
    let mut carry = 0u64;
    for i in 0..7 {
        let add = ORDER_WORDS[i] & odd_mask;
        let (s1, c1) = w[i].overflowing_add(add);
        let (s2, c2) = s1.overflowing_add(carry);
        sum[i] = s2;
        carry = u64::from(c1) | u64::from(c2);
    }
    let mut out = [0u64; 7];
    #[expect(clippy::arithmetic_side_effects, reason = "i in 0..6 => i + 1 < 7")]
    for i in 0..6 {
        out[i] = (sum[i] >> 1) | (sum[i + 1] << 63);
    }
    out[6] = (sum[6] >> 1) | (carry << 63);
    out
}

/// Constant-time division by 4 modulo `L` for a reduced scalar `s < L`.
pub(crate) fn scalar_div_by_4(s: &[u8; 56]) -> [u8; 56] {
    let w = bytes56_to_words7(s);
    let w = scalar_div_by_2_words(w);
    let w = scalar_div_by_2_words(w);
    words7_to_bytes56(&w)
}

/// Check whether a 57-byte Ed448 signature scalar `S` is strictly canonical (`S < L`).
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "fixed 7-word arrays; i in 0..7"
)]
pub(crate) fn scalar_is_canonical(s: &[u8; 57]) -> bool {
    if s[56] != 0 {
        return false;
    }
    let mut s56 = [0u8; 56];
    s56.copy_from_slice(&s[..56]);
    let w = bytes56_to_words7(&s56);
    let mut borrow = 0u64;
    let mut i = 0usize;
    while i < 7 {
        let (d1, b1) = w[i].overflowing_sub(ORDER_WORDS[i]);
        let (_, b2) = d1.overflowing_sub(borrow);
        borrow = u64::from(b1 || b2);
        i += 1;
    }
    borrow == 1
}

// ===========================================================================
// Division-free half-GCD scalar splitting (public inputs only, zero `div`!)
// ===========================================================================

#[inline(always)]
fn ge_2_223(r: &[u64; 7]) -> bool {
    (r[6] | r[5] | r[4]) != 0 || (r[3] >> 31) != 0
}

#[inline(always)]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i in 0..7 and leading_zeros <= 64"
)]
fn bit_len_7(r: &[u64; 7]) -> u32 {
    let mut i = 7usize;
    while i > 0 {
        i -= 1;
        if r[i] != 0 {
            return (i as u32) * 64 + (64 - r[i].leading_zeros());
        }
    }
    0
}

#[inline(always)]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "fixed 7-word arrays; i decrements from 7 to 0"
)]
fn cmp_gt_7(a: &[u64; 7], b: &[u64; 7]) -> bool {
    let mut i = 7usize;
    while i > 0 {
        i -= 1;
        if a[i] != b[i] {
            return a[i] > b[i];
        }
    }
    false
}

#[inline(always)]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "shift < 448; word_shift = shift / 64 < 7 and bit_shift = shift % 64 < 64"
)]
fn shl_7(x: &[u64; 7], shift: u32) -> [u64; 7] {
    let ws = (shift / 64) as usize;
    let bs = shift % 64;
    let mut out = [0u64; 7];
    if bs == 0 {
        out[ws..7].copy_from_slice(&x[..7 - ws]);
    } else {
        for i in ws..7 {
            let mut v = x[i - ws] << bs;
            if i > ws {
                v |= x[i - ws - 1] >> (64 - bs);
            }
            out[i] = v;
        }
    }
    out
}

#[inline(always)]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "shift < 224 in half-GCD; ws < 4 and bs < 64"
)]
fn shl_4(x: &[u64; 4], shift: u32) -> [u64; 4] {
    let ws = (shift / 64) as usize;
    let bs = shift % 64;
    let mut out = [0u64; 4];
    if bs == 0 {
        out[ws..4].copy_from_slice(&x[..4 - ws]);
    } else {
        for i in ws..4 {
            let mut v = x[i - ws] << bs;
            if i > ws {
                v |= x[i - ws - 1] >> (64 - bs);
            }
            out[i] = v;
        }
    }
    out
}

#[inline(always)]
#[expect(clippy::indexing_slicing, reason = "fixed 7-word arrays")]
fn sub_7(a: &[u64; 7], b: &[u64; 7]) -> [u64; 7] {
    let mut out = [0u64; 7];
    let mut borrow = 0u64;
    for i in 0..7 {
        let (d1, b1) = a[i].overflowing_sub(b[i]);
        let (d2, b2) = d1.overflowing_sub(borrow);
        out[i] = d2;
        borrow = u64::from(b1 || b2);
    }
    out
}

#[inline(always)]
#[expect(clippy::indexing_slicing, reason = "fixed 4-word arrays")]
fn add_4(a: &[u64; 4], b: &[u64; 4]) -> [u64; 4] {
    let mut out = [0u64; 4];
    let mut carry = 0u64;
    for i in 0..4 {
        let (s1, c1) = a[i].overflowing_add(b[i]);
        let (s2, c2) = s1.overflowing_add(carry);
        out[i] = s2;
        carry = u64::from(c1 || c2);
    }
    out
}

/// Division-free variable-time half-GCD split of `k < L`.
///
/// Returns `(c0, c1_abs, c1_neg)` with:
/// - `0 <= c0 < 2^223`
/// - `0 < c1_abs < 2^223`
/// - `c0 == (+c1_abs or -c1_abs) * k (mod L)`
///
/// Uses shift-and-subtract (as in `mid::half_size`) so zero division instructions
/// are emitted on any architecture.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "big_r >= small_r >= 2^223 in loop => bit_len(big_r) >= bit_len(small_r) and |t| < 2^223"
)]
pub(crate) fn half_gcd_split_448(k: &[u8; 56]) -> ([u64; 4], [u64; 4], bool) {
    let mut big_r = ORDER_WORDS;
    let mut small_r = bytes56_to_words7(k);
    let mut big_t = [0u64; 4];
    let mut small_t = [1u64, 0, 0, 0];
    let mut big_from_k = false;
    let mut small_from_k = true;

    while ge_2_223(&small_r) {
        let mut shift = bit_len_7(&big_r) - bit_len_7(&small_r);
        let mut shifted = shl_7(&small_r, shift);
        if cmp_gt_7(&shifted, &big_r) {
            shift -= 1;
            shifted = shl_7(&small_r, shift);
        }
        big_r = sub_7(&big_r, &shifted);
        big_t = add_4(&big_t, &shl_4(&small_t, shift));
        if cmp_gt_7(&small_r, &big_r) {
            core::mem::swap(&mut big_r, &mut small_r);
            core::mem::swap(&mut big_t, &mut small_t);
            core::mem::swap(&mut big_from_k, &mut small_from_k);
        }
    }

    // small_r < 2^223 <= big_r, and big_r * |small_t| + small_r * |big_t| = L < 2^446,
    // so 0 < small_t < 2^223 is guaranteed.
    let c0 = [small_r[0], small_r[1], small_r[2], small_r[3]];
    (c0, small_t, !small_from_k)
}

/// Compute width-`w` wNAF of a `< 2^223` unsigned integer (`2 <= w <= 8`).
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "pos < 224 => u64_idx < 4, bit_idx < 64, and w in 2..=8"
)]
pub(crate) fn non_adjacent_form_224(x: &[u64; 4], w: usize) -> [i8; 224] {
    let mut naf = [0i8; 224];
    let width = 1u64 << w;
    let window_mask = width - 1;

    let mut pos = 0usize;
    let mut carry = 0u64;
    while pos < 224 {
        let u64_idx = pos / 64;
        let bit_idx = pos % 64;
        let bit_buf = if bit_idx < 64 - w || u64_idx == 3 {
            x[u64_idx] >> bit_idx
        } else {
            (x[u64_idx] >> bit_idx) | (x[u64_idx + 1] << (64 - bit_idx))
        };

        let window = carry + (bit_buf & window_mask);
        if (window & 1) == 0 {
            pos += 1;
            continue;
        }
        if window < width / 2 {
            carry = 0;
            naf[pos] = window as i8;
        } else {
            carry = 1;
            naf[pos] = (window as i64 - width as i64) as i8;
        }
        pos += w;
    }
    naf
}

// ===========================================================================
// Twisted Edwards points (4-isogenous to untwisted Ed448: -x^2 + y^2 = 1 + d'*x^2*y^2)
// ===========================================================================

/// Precomputed affine Niels representation `(y + x, y - x, 2 * d' * x * y)` on the
/// 4-isogenous twisted Edwards curve.
#[derive(Clone, Copy)]
pub(crate) struct AffineNielsPoint {
    pub(crate) y_plus_x: Field,
    pub(crate) y_minus_x: Field,
    pub(crate) td: Field,
}

/// Extended projective point `(X, Y, Z, T)` on the 4-isogenous twisted Edwards curve.
#[derive(Clone, Copy)]
pub(crate) struct TwistedPoint {
    pub(crate) x: Field,
    pub(crate) y: Field,
    pub(crate) z: Field,
    pub(crate) t: Field,
}

impl fmt::Debug for TwistedPoint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TwistedPoint").finish_non_exhaustive()
    }
}

// SAFETY: integers only.
unsafe impl Zeroable for TwistedPoint {}

impl TwistedPoint {
    #[inline]
    pub(crate) fn negate(&self) -> Self {
        Self {
            x: self.x.neg(),
            y: self.y,
            z: self.z,
            t: self.t.neg(),
        }
    }

    #[inline]
    fn to_extensible(self) -> ExtensiblePoint {
        ExtensiblePoint {
            x: self.x,
            y: self.y,
            z: self.z,
            t1: self.t,
            t2: Field::ONE,
        }
    }

    #[inline]
    fn to_projective_niels(self) -> ProjectiveNielsPoint {
        let two_neg_d_tw = Field::small(NEG_TWISTED_D).add(Field::small(NEG_TWISTED_D));
        ProjectiveNielsPoint {
            y_plus_x: self.y.add(self.x).carry(),
            y_minus_x: self.y.sub(self.x).carry(),
            z: self.z.add(self.z).carry(),
            // TWO_TIMES_TWISTED_D = -78164
            td: self.t.loose().mul(two_neg_d_tw).neg(),
        }
    }
}

/// Projective Niels representation `(Y + X, Y - X, Z, 2 * d' * T)` for variable-time MSM.
#[derive(Clone, Copy)]
struct ProjectiveNielsPoint {
    y_plus_x: Field,
    y_minus_x: Field,
    z: Field,
    td: Field,
}

impl ProjectiveNielsPoint {
    const IDENTITY: Self = Self {
        y_plus_x: Field::ONE,
        y_minus_x: Field::ONE,
        z: Field::ONE,
        td: Field::ZERO,
    };
}

/// Working accumulator `(X, Y, Z, T1, T2)` with `T = T1 * T2` on the twisted Edwards curve.
#[derive(Clone, Copy)]
struct ExtensiblePoint {
    x: Field,
    y: Field,
    z: Field,
    t1: Field,
    t2: Field,
}

impl ExtensiblePoint {
    const IDENTITY: Self = Self {
        x: Field::ZERO,
        y: Field::ONE,
        z: Field::ONE,
        t1: Field::ZERO,
        t2: Field::ONE,
    };

    #[inline]
    fn double_assign(&mut self) {
        let a = self.x.loose().square();
        let b = self.y.loose().square();
        let c = self.z.loose().square();
        let h = a.add(b).carry();
        let g = b.sub(a);
        let e = self.x.add(self.y).square().sub(h).carry();
        let f = c.add(c).carry().add(a).carry().sub(b);
        self.x = e.loose().mul(f);
        self.y = g.mul(h.loose());
        self.z = f.mul(g);
        self.t1 = e;
        self.t2 = h;
    }

    #[inline]
    fn add_affine_niels_assign(&mut self, other: &AffineNielsPoint) {
        let t = self.t1.mul(self.t2);
        let a = self.y.sub(self.x).mul(other.y_minus_x.loose());
        let b = self.x.add(self.y).mul(other.y_plus_x.loose());
        let c = other.td.mul(t);
        let d = b.add(a).carry();
        let e = b.sub(a).carry();
        let f = self.z.sub(c);
        let g = self.z.add(c);
        self.x = e.loose().mul(f);
        self.y = g.mul(d.loose());
        self.z = f.mul(g);
        self.t1 = e;
        self.t2 = d;
    }

    #[inline]
    fn sub_affine_niels_assign(&mut self, other: &AffineNielsPoint) {
        let t = self.t1.mul(self.t2);
        let a = self.y.sub(self.x).mul(other.y_plus_x.loose());
        let b = self.x.add(self.y).mul(other.y_minus_x.loose());
        let c = other.td.mul(t);
        let d = b.add(a).carry();
        let e = b.sub(a).carry();
        let f = self.z.add(c);
        let g = self.z.sub(c);
        self.x = e.loose().mul(f);
        self.y = g.mul(d.loose());
        self.z = f.mul(g);
        self.t1 = e;
        self.t2 = d;
    }

    #[inline]
    fn add_projective_niels_assign(&mut self, other: &ProjectiveNielsPoint) {
        let t = self.t1.mul(self.t2);
        let z = self.z.mul(other.z);
        let a = self.y.sub(self.x).mul(other.y_minus_x.loose());
        let b = self.y.add(self.x).mul(other.y_plus_x.loose());
        let c = other.td.mul(t);
        let d = b.add(a).carry();
        let e = b.sub(a).carry();
        let f = z.sub(c);
        let g = z.add(c);
        self.x = e.loose().mul(f);
        self.y = g.mul(d.loose());
        self.z = f.mul(g);
        self.t1 = e;
        self.t2 = d;
    }

    #[inline]
    fn sub_projective_niels_assign(&mut self, other: &ProjectiveNielsPoint) {
        let t = self.t1.mul(self.t2);
        let z = self.z.mul(other.z);
        let a = self.y.sub(self.x).mul(other.y_plus_x.loose());
        let b = self.y.add(self.x).mul(other.y_minus_x.loose());
        let c = other.td.mul(t);
        let d = b.add(a).carry();
        let e = b.sub(a).carry();
        let f = z.add(c);
        let g = z.sub(c);
        self.x = e.loose().mul(f);
        self.y = g.mul(d.loose());
        self.z = f.mul(g);
        self.t1 = e;
        self.t2 = d;
    }

    #[inline]
    fn to_twisted(self) -> TwistedPoint {
        TwistedPoint {
            x: self.x,
            y: self.y,
            z: self.z,
            t: self.t1.mul(self.t2),
        }
    }
}

/// Map a twisted Edwards point `(X', Y', Z')` (`a = -1`) back to untwisted Ed448
/// `(X, Y, Z)` (`a = +1`) via the dual 4-isogeny (`scale = |f| -f`).
#[inline]
pub(crate) fn twisted_to_untwisted(x: &Field, y: &Field, z: &Field) -> (Field, Field, Field) {
    let a = x.loose().square(); // X^2
    let b = y.loose().square(); // Y^2
    let c = z.loose().square(); // Z^2
    let d = c.add(c).carry(); // 2 Z^2
    let yy_plus_axx = b.sub(a).carry(); // Y^2 - X^2 (a = -1)
    let yy_minus_axx = b.add(a).carry(); // Y^2 + X^2
    let y_denom = d.sub(yy_plus_axx); // 2 Z^2 - (Y^2 - X^2)
    let xy2 = x.add(*y).square().sub(yy_minus_axx); // 2 X Y

    let out_x = xy2.mul(y_denom);
    let out_y = yy_plus_axx.mul(yy_minus_axx);
    let out_z = yy_minus_axx.loose().mul(y_denom);
    (out_x, out_y, out_z)
}

/// Map an affine untwisted Ed448 point `(x, y)` (`z = 1`) to the 4-isogenous twisted
/// Edwards curve (kernel = the 4-torsion subgroup `{(0,1), (0,-1), (1,0), (-1,0)}`).
#[inline]
pub(crate) fn affine_untwisted_to_twisted(x: &Field, y: &Field) -> TwistedPoint {
    let xx = x.loose().square();
    let yy = y.loose().square();
    let e = yy.add(xx).carry(); // y^2 + x^2
    let f = yy.sub(xx).carry(); // y^2 - x^2
    let g = Field::small(2).sub(e); // 2 - (y^2 + x^2)
    let xy2 = x.add(*y).square().sub(e); // 2xy

    let tx = xy2.mul(g);
    let ty = e.mul(f);
    let tz = f.loose().mul(g);
    let tt = xy2.mul(e.loose());
    TwistedPoint {
        x: tx,
        y: ty,
        z: tz,
        t: tt,
    }
}

/// The last byte of a point's RFC 8032 encoding: the parity of `x` in bit 7.
/// Signing derives `x` from a secret, so the parity stays a hidden word: LLVM
/// can set the byte from a bool with a branch, as it does on s390x.
#[inline]
fn sign_byte(x: &Field) -> u8 {
    ct::opaque(x.encode()[0] & 1) << 7
}

/// Compress an untwisted Ed448 projective point `(X, Y, Z)` into 57 RFC 8032 bytes.
#[inline]
pub(crate) fn compress_untwisted(x: &Field, y: &Field, z: &Field) -> [u8; 57] {
    let inv_z = z.invert();
    let ax = x.mul(inv_z);
    let ay = y.mul(inv_z);
    let mut out = [0u8; 57];
    out[..56].copy_from_slice(&ay.encode());
    out[56] = sign_byte(&ax);
    out
}

/// Compress an untwisted Ed448 projective point `(X, Y, Z)` into 57 RFC 8032 bytes AND
/// simultaneously produce its 4-isogenous twisted verification point without re-decoding.
#[inline]
pub(crate) fn compress_untwisted_with_twisted(
    x: &Field,
    y: &Field,
    z: &Field,
) -> ([u8; 57], TwistedPoint) {
    let inv_z = z.invert();
    let ax = x.mul(inv_z);
    let ay = y.mul(inv_z);
    let mut out = [0u8; 57];
    out[..56].copy_from_slice(&ay.encode());
    out[56] = sign_byte(&ax);
    let tw = affine_untwisted_to_twisted(&ax, &ay);
    (out, tw)
}

// ===========================================================================
// Signed comb constant-time basepoint multiplication (t=5, k=9, d=10)
// ===========================================================================

/// Constant-time lookup of `table[idx]` with optional negation (`negate` in `{0, 1}`).
#[inline]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::cast_possible_truncation,
    clippy::indexing_slicing,
    reason = "table has length 16 and ct::is_zero returns 0 or 1"
)]
fn select_affine_niels(table: &[AffineNielsPoint; 16], idx: usize, negate: u8) -> AffineNielsPoint {
    let mut ypx = Field::ZERO;
    let mut ymx = Field::ZERO;
    let mut td = Field::ZERO;
    let idx = ct::opaque(idx as u64);
    let mut i = 0usize;
    while i < 16 {
        let eq = ct::is_zero(idx ^ (i as u64)) as u8;
        ypx = Field::select(ypx, table[i].y_plus_x, eq);
        ymx = Field::select(ymx, table[i].y_minus_x, eq);
        td = Field::select(td, table[i].td, eq);
        i += 1;
    }

    let neg = ct::opaque(negate);
    AffineNielsPoint {
        y_plus_x: Field::select(ypx, ymx, neg),
        y_minus_x: Field::select(ymx, ypx, neg),
        td: Field::select(td, td.neg(), neg),
    }
}

/// Extract signed comb `(idx, negate)` columns for `s_div_4` (`< L`), returning
/// `([u8; 90], [u8; 90], u64_was_even)`.
///
/// Uses Hamburg's odd-scalar signed comb recoding (`t=5, k=9, d=10`, 450 bits):
/// if `s` is even we compute `(s + 1) * B - B` (using constant-time conditional
/// subtraction of `B` at the end, or equivalently adding `L` which is odd!).
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "s_div_4 < L < 2^446; adding L gives s_odd < 2*L < 2^447 < 2^450, bit positions < 450"
)]
pub(crate) fn recode_signed_comb(s_div_4: &[u8; 56]) -> ([u8; 90], [u8; 90]) {
    // Make scalar odd by adding L (which is odd) iff scalar is even; since B has order L,
    // (s + L) * B = s * B identically!
    let w = bytes56_to_words7(s_div_4);
    let even_mask = black_box(0u64.wrapping_sub(1 ^ (w[0] & 1)));
    let mut s_odd = [0u64; 7];
    let mut carry = 0u64;
    for i in 0..7 {
        let add = ORDER_WORDS[i] & even_mask;
        let (s1, c1) = w[i].overflowing_add(add);
        let (s2, c2) = s1.overflowing_add(carry);
        s_odd[i] = s2;
        carry = u64::from(c1) | u64::from(c2);
    }
    // s_odd is odd and < 2 * L < 2^447; represent as 8 words so bit reads up to 449 are safe.
    let s8 = [
        s_odd[0], s_odd[1], s_odd[2], s_odd[3], s_odd[4], s_odd[5], s_odd[6], carry,
    ];
    let get_bit = |pos: usize| -> u8 {
        let wi = pos >> 6;
        let bi = pos & 63;
        ((s8[wi] >> bi) & 1) as u8
    };

    // For odd integer s_odd in [1, 2^450 - 1], its signed-bit representation
    // s_odd = sum_{i=0}^{449} d_i * 2^i with d_i in {-1, +1} satisfies:
    //   d_i = +1 iff bit_{i+1}(s_odd) == 1 (for i < 449), and d_449 = +1.
    // Proof: 1 + 2 * sum_{i=0}^{448} bit_{i+1} * 2^i = s_odd, and
    //   sum_{i=0}^{449} (2*b_i - 1) * 2^i = 2 * sum b_i 2^i - (2^450 - 1)
    //   with b_449 = 1 -> 2^450 + 2 * sum_{i=0}^{448} b_i 2^i - 2^450 + 1 = 1 + 2 * sum b_i 2^i!
    let mut idxs = [0u8; 90];
    let mut negs = [0u8; 90];

    // Column `col` in 0..10 (processed MSB-first: col = 9 down to 0),
    // comb `c` in 0..9. Tooth `j` in 0..5 sits at bit position `col + 10 * c + 90 * j`.
    // As in ed448-goldilocks, the top tooth sets the sign of the whole
    // table entry. Bit j of the index says whether tooth j has that sign.
    for col in 0..10usize {
        for c in 0..9usize {
            let base = col + 10 * c;
            let b_top = {
                let p = base + 360;
                if p == 449 { 1u8 } else { get_bit(p + 1) }
            };
            let neg = 1 ^ b_top;
            let mut idx = 0u8;
            for j in 0..4usize {
                let p = base + 90 * j;
                let bj = get_bit(p + 1);
                let same = 1 ^ (bj ^ b_top);
                idx |= same << j;
            }
            let slot = col * 9 + c;
            idxs[slot] = idx;
            negs[slot] = neg;
        }
    }
    (idxs, negs)
}

/// Constant-time basepoint multiplication `[scalar] * B_tw` on the 4-isogenous twisted
/// Edwards curve, where `scalar` is reduced (`< L`) and already divided by 4 mod `L`.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "col in 0..10, c in 0..9 => col*9 + c < 90"
)]
fn basepoint_mul_twisted(s_div_4: &[u8; 56]) -> (Field, Field, Field) {
    let (idxs, negs) = recode_signed_comb(s_div_4);
    let mut acc = ExtensiblePoint::IDENTITY;

    let mut col = 10usize;
    while col > 0 {
        col -= 1;
        if col < 9 {
            acc.double_assign();
        }
        let mut c = 0usize;
        while c < 9 {
            let slot = col * 9 + c;
            let pt = select_affine_niels(
                &BASEPOINT_COMB_TABLE[c],
                usize::from(idxs[slot]),
                negs[slot],
            );
            acc.add_affine_niels_assign(&pt);
            c += 1;
        }
    }

    twisted_to_untwisted(&acc.x, &acc.y, &acc.z)
}

/// Untwisted projective [scalar]B for a full-width X448 scalar.
/// The dual isogeny in the comb multiplies by four, so divide modulo L first.
pub(crate) fn x448_base_mul(scalar: &[u8; 56]) -> (Field, Field, Field) {
    let reduced = scalar_reduce_u448(scalar);
    basepoint_mul_twisted(&scalar_div_by_4(&reduced))
}

/// Constant-time `[scalar] * B` compressed to 57 RFC 8032 bytes (`scalar < L`).
pub(crate) fn ed448_base_mul_compress(out: &mut [u8; 57], scalar: &[u8; 56]) {
    let s_div_4 = scalar_div_by_4(scalar);
    let (x, y, z) = basepoint_mul_twisted(&s_div_4);
    *out = compress_untwisted(&x, &y, &z);
}

/// Constant-time `[scalar] * B` returning both compressed 57 bytes and twisted verification point.
pub(crate) fn ed448_base_mul_keypair(scalar: &[u8; 56]) -> ([u8; 57], TwistedPoint) {
    let s_div_4 = scalar_div_by_4(scalar);
    let (x, y, z) = basepoint_mul_twisted(&s_div_4);
    compress_untwisted_with_twisted(&x, &y, &z)
}

// ===========================================================================
// Ed448 point decoding & variable-time Half-GCD 4-base Straus verification
// ===========================================================================

/// Canonically decode a 57-byte Ed448 point `(x, y)` per RFC 8032 §5.2.7:
/// - `bytes[56]` must be `0x00` or `0x80`
/// - `y < p`
/// - `x^2 = (1 - y^2) / (1 - d * y^2)` has a square root
/// - if `x == 0`, the sign bit must be `0`
pub(crate) fn decode_canonical_affine(bytes: &[u8; 57]) -> Option<(Field, Field)> {
    let sign_byte = bytes[56];
    if sign_byte != 0x00 && sign_byte != 0x80 {
        return None;
    }
    let sign_bit = (sign_byte >> 7) == 1;

    let mut y_bytes = [0u8; 56];
    y_bytes.copy_from_slice(&bytes[..56]);
    let y = Field::canonical(&y_bytes)?;

    let yy = y.loose().square();
    // d = -39081, so 1 - d * y^2 = 1 + 39081 * y^2
    let neg_dyy = yy.mul(Field::small(NEG_EDWARDS_D));
    let num = Field::ONE.sub(yy).carry();
    let den = Field::ONE.add(neg_dyy).carry();

    let (mut x, is_res) = Field::sqrt_ratio(num, den);
    if !is_res {
        return None;
    }
    if x.is_zero() == 1 && sign_bit {
        return None;
    }
    if x.is_odd() != sign_bit {
        x = x.neg();
    }
    Some((x, y))
}

/// Decode an Ed448 public key into its 4-isogenous twisted Edwards point, refusing
/// non-canonical encodings, off-curve points, and all 4 small-order points.
pub(crate) fn ed448_decode_public_key(bytes: &[u8; 57]) -> Option<TwistedPoint> {
    let (x, y) = decode_canonical_affine(bytes)?;
    let tw = affine_untwisted_to_twisted(&x, &y);
    // The 4-isogeny maps the 4 small-order points {(0,1), (0,-1), (1,0), (-1,0)}
    // and ONLY those 4 points to the identity (X = 0, Y = Z) on the twisted curve.
    if tw.x.is_zero() == 1 {
        return None;
    }
    Some(tw)
}

/// Variable-time RFC 8032 §5.2.7 cofactored verification of
/// `[4]([s] * B - [k] * A - R) == O` using division-free half-GCD 4-base Straus
/// (at most 223 doublings, zero final inversion).
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "fixed-size 4-word/224-entry NAFs and 8/64-entry tables indexed by |NAF digit| >> 1"
)]
pub(crate) fn ed448_verify_vartime(
    a_tw: &TwistedPoint,
    r_bytes: &[u8; 57],
    s: &[u8; 56],
    k: &[u8; 56],
) -> bool {
    let Some((rx, ry)) = decode_canonical_affine(r_bytes) else {
        return false;
    };
    let r_tw = affine_untwisted_to_twisted(&rx, &ry);

    let (c0, c1_abs, c1_neg) = half_gcd_split_448(k);

    // Compute ss = (s * c1) mod L.
    let c1_bytes = words7_to_bytes56(&[c1_abs[0], c1_abs[1], c1_abs[2], c1_abs[3], 0, 0, 0]);
    let mut ss = scalar_mul_mod_l(s, &c1_bytes);
    if c1_neg {
        ss = scalar_neg_mod_l(&ss);
    }

    // Split ss (< L < 2^446) into 223-bit halves s0 and s1.
    let ss_w = bytes56_to_words7(&ss);
    const MASK31: u64 = (1u64 << 31) - 1;
    let s0 = [ss_w[0], ss_w[1], ss_w[2], ss_w[3] & MASK31];
    let s1 = [
        (ss_w[3] >> 31) | (ss_w[4] << 33),
        (ss_w[4] >> 31) | (ss_w[5] << 33),
        (ss_w[5] >> 31) | (ss_w[6] << 33),
        ss_w[6] >> 31,
    ];

    let p_a = a_tw.negate();
    let p_r = if c1_neg { r_tw } else { r_tw.negate() };

    let naf_a = non_adjacent_form_224(&c0, 5);
    let naf_r = non_adjacent_form_224(&c1_abs, 5);
    let naf_s0 = non_adjacent_form_224(&s0, 8);
    let naf_s1 = non_adjacent_form_224(&s1, 8);

    let mut top = 223usize;
    loop {
        if (naf_a[top] | naf_r[top] | naf_s0[top] | naf_s1[top]) != 0 {
            break;
        }
        if top == 0 {
            return true;
        }
        top -= 1;
    }

    // Precompute odd multiples [1P, 3P, ..., 15P] for p_a and p_r.
    let mut a2_ext = p_a.to_extensible();
    a2_ext.double_assign();
    let a2 = a2_ext.to_twisted();
    let mut table_a = [ProjectiveNielsPoint::IDENTITY; 8];
    table_a[0] = p_a.to_projective_niels();
    for i in 1..8 {
        let mut cur = a2.to_extensible();
        cur.add_projective_niels_assign(&table_a[i - 1]);
        table_a[i] = cur.to_twisted().to_projective_niels();
    }

    let mut r2_ext = p_r.to_extensible();
    r2_ext.double_assign();
    let r2 = r2_ext.to_twisted();
    let mut table_r = [ProjectiveNielsPoint::IDENTITY; 8];
    table_r[0] = p_r.to_projective_niels();
    for i in 1..8 {
        let mut cur = r2.to_extensible();
        cur.add_projective_niels_assign(&table_r[i - 1]);
        table_r[i] = cur.to_twisted().to_projective_niels();
    }

    let mut acc = ExtensiblePoint::IDENTITY;
    let mut rem = top + 1;
    while rem > 0 {
        rem -= 1;
        let j = rem;
        if j < top {
            acc.double_assign();
        }
        let da = naf_a[j];
        if da > 0 {
            acc.add_projective_niels_assign(&table_a[(da >> 1) as usize]);
        } else if da < 0 {
            acc.sub_projective_niels_assign(&table_a[((-da) >> 1) as usize]);
        }

        let dr = naf_r[j];
        if dr > 0 {
            acc.add_projective_niels_assign(&table_r[(dr >> 1) as usize]);
        } else if dr < 0 {
            acc.sub_projective_niels_assign(&table_r[((-dr) >> 1) as usize]);
        }

        let ds0 = naf_s0[j];
        if ds0 > 0 {
            acc.add_affine_niels_assign(&BASEPOINT_ODD_MULTIPLES[(ds0 >> 1) as usize]);
        } else if ds0 < 0 {
            acc.sub_affine_niels_assign(&BASEPOINT_ODD_MULTIPLES[((-ds0) >> 1) as usize]);
        }

        let ds1 = naf_s1[j];
        if ds1 > 0 {
            acc.add_affine_niels_assign(&BASEPOINT_223_ODD_MULTIPLES[(ds1 >> 1) as usize]);
        } else if ds1 < 0 {
            acc.sub_affine_niels_assign(&BASEPOINT_223_ODD_MULTIPLES[((-ds1) >> 1) as usize]);
        }
    }

    acc.x.is_zero() == 1 && acc.y.ct_eq(acc.z) == 1
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scalar_reduce_u448_above_4l() {
        // Regression test: ORDER_X4[2] previously had bit 0 flipped (off by 2^128),
        // causing scalar_reduce_u448(x) to return (x - 2^128) mod L for x >= 4*L.
        let mut x4l = words7_to_bytes56(&ORDER_X4);
        assert_eq!(scalar_reduce_u448(&x4l), [0u8; 56]);

        // 4*L + 1 == 1 (mod L)
        x4l[0] = x4l[0].wrapping_add(1);
        let mut one = [0u8; 56];
        one[0] = 1;
        assert_eq!(scalar_reduce_u448(&x4l), one);

        // 2^448 - 1 (all 0xff bytes) must match scalar_reduce_wide_114.
        let all_ff = [0xffu8; 56];
        let mut wide = [0u8; 114];
        wide[..56].copy_from_slice(&all_ff);
        assert_eq!(scalar_reduce_u448(&all_ff), scalar_reduce_wide_114(&wide));

        // 2*L and 2*L + 1 boundary checks.
        let mut x2l = words7_to_bytes56(&ORDER_X2);
        assert_eq!(scalar_reduce_u448(&x2l), [0u8; 56]);
        x2l[0] = x2l[0].wrapping_add(1);
        assert_eq!(scalar_reduce_u448(&x2l), one);
    }
}

#[cfg(test)]
mod test;
