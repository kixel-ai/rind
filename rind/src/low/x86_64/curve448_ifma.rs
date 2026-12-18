// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! 4-lane AVX-512 IFMA (`vpmadd52`, 256-bit `avx512ifma + avx512vl + avx512dq`)
//! Ed448 kernels.
//!
//! Field elements use a symmetric 10-limb mixed radix `(45, 45, 45, 45, 44 |
//! 45, 45, 45, 45, 44)` (224 + 224 = 448 bits), aligned on `phi = 2^224` with
//! `phi^2 = phi + 1 (mod p)`. Each 4-lane vector holds four parallel field
//! elements:
//! - Twisted Edwards points: `[X, Y, Z, T]` (1 squaring + 1 mul per doubling;
//!   2 muls per affine or projective Niels addition; SIMD constant-time select).
//! - Final inversions and square roots convert the 10-limb result back to the
//!   shared `low::p448::Field` and run its scalar inversion chain (~5.8 us).
//!
//! Every entry point that executes `vpmadd52` or `vpmullq` is `#[inline(never)]`
//! and holds `low::Mcdt::enter()` throughout, as `low::mcdt` and
//! `admin/ct-vartime` require.

use core::arch::x86_64::{
    __m256i, _mm256_add_epi64, _mm256_and_si256, _mm256_andnot_si256, _mm256_extract_epi64,
    _mm256_load_si256, _mm256_madd52hi_epu64, _mm256_madd52lo_epu64, _mm256_mask_blend_epi64,
    _mm256_mullo_epi64, _mm256_or_si256, _mm256_permute4x64_epi64, _mm256_set_epi64x,
    _mm256_set1_epi64x, _mm256_setzero_si256, _mm256_slli_epi64, _mm256_srai_epi64,
    _mm256_srli_epi64, _mm256_sub_epi64,
};

use super::cpu::HaveIfmaForCurve448;
use crate::low;
use crate::low::generic::curve448::{
    self, AffineNielsPoint, TwistedPoint, affine_untwisted_to_twisted, bytes56_to_words7,
    compress_untwisted, decode_canonical_affine, half_gcd_split_448, non_adjacent_form_224,
    recode_signed_comb, scalar_div_by_4, scalar_mul_mod_l, scalar_neg_mod_l, twisted_to_untwisted,
    words7_to_bytes56,
};
use crate::low::generic::curve448_tables::{
    BASEPOINT_223_ODD_MULTIPLES, BASEPOINT_COMB_TABLE, BASEPOINT_ODD_MULTIPLES,
};
use crate::low::p448::Field;

const MASK45: u64 = (1u64 << 45) - 1;
const MASK44: u64 = (1u64 << 44) - 1;
const MASK52: u64 = (1u64 << 52) - 1;

const P_LIMBS: [u64; 10] = [
    MASK45,
    MASK45,
    MASK45,
    MASK45,
    MASK44,
    MASK45 - 1,
    MASK45,
    MASK45,
    MASK45,
    MASK44,
];

/// Convert an 8×56 `Field` (each limb `< 2^62`) to canonical-width 10-limb
/// `(45,45,45,45,44)×2` with every limb strictly `< 2^45` (or `< 2^44` for 4, 9).
#[inline]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "two folded carry passes plus one final pass leave every limb strictly < 2^56 before bit-slicing"
)]
const fn fe8_to_limbs10(fe: &Field) -> [u64; 10] {
    const MASK56: u64 = (1u64 << 56) - 1;
    let mut a = fe.0;
    // Pass 1 & 2 (folded): after pass 2, c7 <= 1 and if c7 == 1 then a[7] == 0.
    let mut pass = 0usize;
    while pass < 2 {
        let mut c = 0u64;
        let mut i = 0usize;
        while i < 8 {
            let v = a[i] + c;
            a[i] = v & MASK56;
            c = v >> 56;
            i += 1;
        }
        a[0] += c;
        a[4] += c;
        pass += 1;
    }
    // Pass 3 (unfolded): since c7 <= 1 and c7 == 1 => a[7] == 0, final carry is 0
    // and every a[i] is strictly < 2^56 so all bit-slices below are disjoint.
    let mut c = 0u64;
    let mut i = 0usize;
    while i < 8 {
        let v = a[i] + c;
        a[i] = v & MASK56;
        c = v >> 56;
        i += 1;
    }

    [
        a[0] & MASK45,
        ((a[0] >> 45) | (a[1] << 11)) & MASK45,
        ((a[1] >> 34) | (a[2] << 22)) & MASK45,
        ((a[2] >> 23) | (a[3] << 33)) & MASK45,
        a[3] >> 12,
        a[4] & MASK45,
        ((a[4] >> 45) | (a[5] << 11)) & MASK45,
        ((a[5] >> 34) | (a[6] << 22)) & MASK45,
        ((a[6] >> 23) | (a[7] << 33)) & MASK45,
        a[7] >> 12,
    ]
}

/// Convert 10-limb `(45,45,45,45,44)×2` back to tight 8×56 `Field`.
#[inline]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "two folded carry passes plus one final pass leave every limb strictly < 2^45/2^44 before bit-packing"
)]
fn limbs10_to_fe8(mut l: [u64; 10]) -> Field {
    let mut pass = 0usize;
    while pass < 2 {
        let mut c = 0u64;
        let mut i = 0usize;
        while i < 5 {
            let v = l[i] + c;
            let (m, sh) = if i == 4 { (MASK44, 44) } else { (MASK45, 45) };
            l[i] = v & m;
            c = v >> sh;
            i += 1;
        }
        let mut c2 = c;
        let mut i = 5usize;
        while i < 10 {
            let v = l[i] + c2;
            let (m, sh) = if i == 9 { (MASK44, 44) } else { (MASK45, 45) };
            l[i] = v & m;
            c2 = v >> sh;
            i += 1;
        }
        l[0] += c2;
        l[5] += c2;
        pass += 1;
    }
    // Pass 3: since after pass 2, c2 <= 1 and c2 == 1 => l[9] == 0, final carry is 0
    // and every l[i] is strictly < 2^45 (or < 2^44 for 4, 9) so bit-packing is disjoint.
    let mut c = 0u64;
    let mut i = 0usize;
    while i < 5 {
        let v = l[i] + c;
        let (m, sh) = if i == 4 { (MASK44, 44) } else { (MASK45, 45) };
        l[i] = v & m;
        c = v >> sh;
        i += 1;
    }
    let mut i = 5usize;
    while i < 10 {
        let v = l[i] + c;
        let (m, sh) = if i == 9 { (MASK44, 44) } else { (MASK45, 45) };
        l[i] = v & m;
        c = v >> sh;
        i += 1;
    }
    const M11: u64 = (1u64 << 11) - 1;
    const M22: u64 = (1u64 << 22) - 1;
    const M33: u64 = (1u64 << 33) - 1;
    Field::from_u56_limbs([
        l[0] | ((l[1] & M11) << 45),
        (l[1] >> 11) | ((l[2] & M22) << 34),
        (l[2] >> 22) | ((l[3] & M33) << 23),
        (l[3] >> 33) | (l[4] << 12),
        l[5] | ((l[6] & M11) << 45),
        (l[6] >> 11) | ((l[7] & M22) << 34),
        (l[7] >> 22) | ((l[8] & M33) << 23),
        (l[8] >> 33) | (l[9] << 12),
    ])
}

/// 32-byte-aligned precomputed 4-lane Niels point `[y_minus_x, y_plus_x, td, 1]`.
#[repr(C, align(32))]
#[derive(Clone, Copy)]
struct Niels4Data([[u64; 4]; 10]);

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "fixed 10-limb array"
)]
#[cfg_attr(coverage_nightly, coverage(off))] // const-evaluated only
const fn affine_niels_to_niels4(p: &AffineNielsPoint) -> Niels4Data {
    let ymx = fe8_to_limbs10(&p.y_minus_x);
    let ypx = fe8_to_limbs10(&p.y_plus_x);
    let td = fe8_to_limbs10(&p.td);
    let mut rows = [[0u64; 4]; 10];
    let mut i = 0;
    while i < 10 {
        rows[i] = [ymx[i], ypx[i], td[i], if i == 0 { 1 } else { 0 }];
        i += 1;
    }
    Niels4Data(rows)
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "fixed-size comb table [9][16]"
)]
#[cfg_attr(coverage_nightly, coverage(off))] // const-evaluated only
const fn build_comb_ifma() -> [[Niels4Data; 16]; 9] {
    let mut out = [[Niels4Data([[0; 4]; 10]); 16]; 9];
    let mut c = 0;
    while c < 9 {
        let mut i = 0;
        while i < 16 {
            out[c][i] = affine_niels_to_niels4(&BASEPOINT_COMB_TABLE[c][i]);
            i += 1;
        }
        c += 1;
    }
    out
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "fixed-size odd multiples table [64]"
)]
#[cfg_attr(coverage_nightly, coverage(off))] // const-evaluated only
const fn build_odd_ifma(src: &[AffineNielsPoint; 64]) -> [Niels4Data; 64] {
    let mut out = [Niels4Data([[0; 4]; 10]); 64];
    let mut i = 0;
    while i < 64 {
        out[i] = affine_niels_to_niels4(&src[i]);
        i += 1;
    }
    out
}

static COMB_IFMA: [[Niels4Data; 16]; 9] = build_comb_ifma();
static ODD_IFMA: [Niels4Data; 64] = build_odd_ifma(&BASEPOINT_ODD_MULTIPLES);
static ODD_223_IFMA: [Niels4Data; 64] = build_odd_ifma(&BASEPOINT_223_ODD_MULTIPLES);

#[derive(Clone, Copy)]
struct Fe4([__m256i; 10]);

#[target_feature(enable = "avx512ifma,avx512vl,avx512dq")]
#[inline]
fn load_niels4(data: &Niels4Data) -> Fe4 {
    let z = _mm256_setzero_si256();
    let mut out = [z; 10];
    for (dst, row) in out.iter_mut().zip(&data.0) {
        let ptr = row.as_ptr().cast::<__m256i>();
        // SAFETY: Niels4Data is `repr(C, align(32))` and each row is 4 * u64 = 32 bytes.
        *dst = unsafe { _mm256_load_si256(ptr) };
    }
    Fe4(out)
}

#[target_feature(enable = "avx512ifma,avx512vl,avx512dq")]
#[inline]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "streaming 5x5 Karatsuba over 10-limb 45/44-bit vectors; inputs <= 5*2^45 => sa,sb < 2^49 < 2^52"
)]
fn fe4_mul(a: &Fe4, b: &Fe4) -> Fe4 {
    let a = &a.0;
    let b = &b.0;
    let sa = [
        _mm256_add_epi64(a[0], a[5]),
        _mm256_add_epi64(a[1], a[6]),
        _mm256_add_epi64(a[2], a[7]),
        _mm256_add_epi64(a[3], a[8]),
        _mm256_add_epi64(a[4], a[9]),
    ];
    let sb = [
        _mm256_add_epi64(b[0], b[5]),
        _mm256_add_epi64(b[1], b[6]),
        _mm256_add_epi64(b[2], b[7]),
        _mm256_add_epi64(b[3], b[8]),
        _mm256_add_epi64(b[4], b[9]),
    ];
    let z = _mm256_setzero_si256();
    let m52 = _mm256_set1_epi64x(MASK52 as i64);
    let m45 = _mm256_set1_epi64x(MASK45 as i64);
    let m44 = _mm256_set1_epi64x(MASK44 as i64);

    macro_rules! diag4 {
        ($x:expr, $y:expr, $d:expr) => {{
            let mut lo = z;
            let mut hi = z;
            let i_lo = if $d >= 5 { $d - 4 } else { 0 };
            let i_hi = if $d < 5 { $d } else { 4 };
            let mut i = i_lo;
            while i <= i_hi {
                let j = $d - i;
                lo = _mm256_madd52lo_epu64(lo, $x[i], $y[j]);
                hi = _mm256_madd52hi_epu64(hi, $x[i], $y[j]);
                i += 1;
            }
            (lo, hi)
        }};
    }
    macro_rules! sub52_4 {
        ($a_lo:expr, $a_hi:expr, $b_lo:expr, $b_hi:expr) => {{
            let dl = _mm256_sub_epi64($a_lo, $b_lo);
            let br = _mm256_srai_epi64(dl, 52);
            (
                _mm256_and_si256(dl, m52),
                _mm256_add_epi64(_mm256_sub_epi64($a_hi, $b_hi), br),
            )
        }};
    }

    let a_lo = [a[0], a[1], a[2], a[3], a[4]];
    let a_hi = [a[5], a[6], a[7], a[8], a[9]];
    let b_lo = [b[0], b[1], b[2], b[3], b[4]];
    let b_hi = [b[5], b[6], b[7], b[8], b[9]];

    let (p0_4l, p0_4h) = diag4!(a_lo, b_lo, 4);
    let (p1_4l, p1_4h) = diag4!(a_hi, b_hi, 4);
    let (p2_4l, p2_4h) = diag4!(sa, sb, 4);
    let (d4l, d4h) = sub52_4!(p2_4l, p2_4h, p0_4l, p0_4h);
    let l4_raw = _mm256_add_epi64(p0_4l, p1_4l);
    let h4_raw = _mm256_add_epi64(p0_4h, p1_4h);
    let r4_part = _mm256_and_si256(l4_raw, m44);
    let carry4 = _mm256_add_epi64(_mm256_srli_epi64(l4_raw, 44), _mm256_slli_epi64(h4_raw, 8));
    let r9_part = _mm256_and_si256(d4l, m44);
    let carry9 = _mm256_add_epi64(_mm256_srli_epi64(d4l, 44), _mm256_slli_epi64(d4h, 8));

    let mut r = [z; 10];
    let mut c_lo = carry9;
    let mut c_hi = _mm256_add_epi64(carry4, carry9);

    macro_rules! stage4 {
        ($k:expr) => {{
            let (p0l, p0h) = diag4!(a_lo, b_lo, $k);
            let (p1l, p1h) = diag4!(a_hi, b_hi, $k);
            let (p2l, p2h) = diag4!(sa, sb, $k);
            let (dl, dh) = sub52_4!(p2l, p2h, p0l, p0h);

            let (p0hl, p0hh) = diag4!(a_lo, b_lo, $k + 5);
            let (p1hl, p1hh) = diag4!(a_hi, b_hi, $k + 5);
            let (p2hl, p2hh) = diag4!(sa, sb, $k + 5);
            let (dhl, dhh) = sub52_4!(p2hl, p2hh, p0hl, p0hh);

            let lo_k = _mm256_add_epi64(
                _mm256_add_epi64(_mm256_add_epi64(p0l, p1l), _mm256_add_epi64(dhl, dhl)),
                c_lo,
            );
            let hi_k = _mm256_add_epi64(_mm256_add_epi64(p0h, p1h), _mm256_add_epi64(dhh, dhh));
            r[$k] = _mm256_and_si256(lo_k, m45);
            c_lo = _mm256_add_epi64(_mm256_srli_epi64(lo_k, 45), _mm256_slli_epi64(hi_k, 7));

            let s12l = _mm256_add_epi64(p1hl, p2hl);
            let s12h = _mm256_add_epi64(p1hh, p2hh);
            let lo_k5 = _mm256_add_epi64(_mm256_add_epi64(dl, _mm256_add_epi64(s12l, s12l)), c_hi);
            let hi_k5 = _mm256_add_epi64(dh, _mm256_add_epi64(s12h, s12h));
            r[$k + 5] = _mm256_and_si256(lo_k5, m45);
            c_hi = _mm256_add_epi64(_mm256_srli_epi64(lo_k5, 45), _mm256_slli_epi64(hi_k5, 7));
        }};
    }

    stage4!(0);
    stage4!(1);
    stage4!(2);
    stage4!(3);

    let v4 = _mm256_add_epi64(r4_part, c_lo);
    r[4] = _mm256_and_si256(v4, m44);
    let c4_2 = _mm256_srli_epi64(v4, 44);

    let v9 = _mm256_add_epi64(r9_part, c_hi);
    r[9] = _mm256_and_si256(v9, m44);
    let c9_2 = _mm256_srli_epi64(v9, 44);

    let f0 = _mm256_add_epi64(r[0], c9_2);
    r[0] = _mm256_and_si256(f0, m45);
    r[1] = _mm256_add_epi64(r[1], _mm256_srli_epi64(f0, 45));

    let f5 = _mm256_add_epi64(r[5], _mm256_add_epi64(c4_2, c9_2));
    r[5] = _mm256_and_si256(f5, m45);
    r[6] = _mm256_add_epi64(r[6], _mm256_srli_epi64(f5, 45));

    Fe4(r)
}

#[target_feature(enable = "avx512ifma,avx512vl,avx512dq")]
#[inline]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "streaming 5x5 Karatsuba squaring over 10-limb 45/44-bit vectors; inputs <= 2*2^45"
)]
fn fe4_sq(a: &Fe4) -> Fe4 {
    let x = &a.0;
    let sa = [
        _mm256_add_epi64(x[0], x[5]),
        _mm256_add_epi64(x[1], x[6]),
        _mm256_add_epi64(x[2], x[7]),
        _mm256_add_epi64(x[3], x[8]),
        _mm256_add_epi64(x[4], x[9]),
    ];
    let z = _mm256_setzero_si256();
    let m52 = _mm256_set1_epi64x(MASK52 as i64);
    let m45 = _mm256_set1_epi64x(MASK45 as i64);
    let m44 = _mm256_set1_epi64x(MASK44 as i64);

    macro_rules! sqdiag4 {
        ($v:expr, $d:expr) => {{
            let mut lo = z;
            let mut hi = z;
            let i_lo: usize = if $d >= 5 { $d - 4 } else { 0 };
            let mut i = i_lo;
            #[allow(
                unused_comparisons,
                reason = "macro instantiates with d = 0 where unsigned 2 * i < 0 is false"
            )]
            while 2 * i < $d {
                let j = $d - i;
                let dbl = _mm256_add_epi64($v[i], $v[i]);
                lo = _mm256_madd52lo_epu64(lo, dbl, $v[j]);
                hi = _mm256_madd52hi_epu64(hi, dbl, $v[j]);
                i += 1;
            }
            if 2 * i == $d {
                lo = _mm256_madd52lo_epu64(lo, $v[i], $v[i]);
                hi = _mm256_madd52hi_epu64(hi, $v[i], $v[i]);
            }
            (lo, hi)
        }};
    }
    macro_rules! sub52_4 {
        ($a_lo:expr, $a_hi:expr, $b_lo:expr, $b_hi:expr) => {{
            let dl = _mm256_sub_epi64($a_lo, $b_lo);
            let br = _mm256_srai_epi64(dl, 52);
            (
                _mm256_and_si256(dl, m52),
                _mm256_add_epi64(_mm256_sub_epi64($a_hi, $b_hi), br),
            )
        }};
    }

    let x_lo = [x[0], x[1], x[2], x[3], x[4]];
    let x_hi = [x[5], x[6], x[7], x[8], x[9]];

    let (p0_4l, p0_4h) = sqdiag4!(x_lo, 4);
    let (p1_4l, p1_4h) = sqdiag4!(x_hi, 4);
    let (p2_4l, p2_4h) = sqdiag4!(sa, 4);
    let (d4l, d4h) = sub52_4!(p2_4l, p2_4h, p0_4l, p0_4h);
    let l4_raw = _mm256_add_epi64(p0_4l, p1_4l);
    let h4_raw = _mm256_add_epi64(p0_4h, p1_4h);
    let r4_part = _mm256_and_si256(l4_raw, m44);
    let carry4 = _mm256_add_epi64(_mm256_srli_epi64(l4_raw, 44), _mm256_slli_epi64(h4_raw, 8));
    let r9_part = _mm256_and_si256(d4l, m44);
    let carry9 = _mm256_add_epi64(_mm256_srli_epi64(d4l, 44), _mm256_slli_epi64(d4h, 8));

    let mut r = [z; 10];
    let mut c_lo = carry9;
    let mut c_hi = _mm256_add_epi64(carry4, carry9);

    macro_rules! sqstage4 {
        ($k:expr) => {{
            let (p0l, p0h) = sqdiag4!(x_lo, $k);
            let (p1l, p1h) = sqdiag4!(x_hi, $k);
            let (p2l, p2h) = sqdiag4!(sa, $k);
            let (dl, dh) = sub52_4!(p2l, p2h, p0l, p0h);

            let (p0hl, p0hh) = sqdiag4!(x_lo, $k + 5);
            let (p1hl, p1hh) = sqdiag4!(x_hi, $k + 5);
            let (p2hl, p2hh) = sqdiag4!(sa, $k + 5);
            let (dhl, dhh) = sub52_4!(p2hl, p2hh, p0hl, p0hh);

            let lo_k = _mm256_add_epi64(
                _mm256_add_epi64(_mm256_add_epi64(p0l, p1l), _mm256_add_epi64(dhl, dhl)),
                c_lo,
            );
            let hi_k = _mm256_add_epi64(_mm256_add_epi64(p0h, p1h), _mm256_add_epi64(dhh, dhh));
            r[$k] = _mm256_and_si256(lo_k, m45);
            c_lo = _mm256_add_epi64(_mm256_srli_epi64(lo_k, 45), _mm256_slli_epi64(hi_k, 7));

            let s12l = _mm256_add_epi64(p1hl, p2hl);
            let s12h = _mm256_add_epi64(p1hh, p2hh);
            let lo_k5 = _mm256_add_epi64(_mm256_add_epi64(dl, _mm256_add_epi64(s12l, s12l)), c_hi);
            let hi_k5 = _mm256_add_epi64(dh, _mm256_add_epi64(s12h, s12h));
            r[$k + 5] = _mm256_and_si256(lo_k5, m45);
            c_hi = _mm256_add_epi64(_mm256_srli_epi64(lo_k5, 45), _mm256_slli_epi64(hi_k5, 7));
        }};
    }

    sqstage4!(0);
    sqstage4!(1);
    sqstage4!(2);
    sqstage4!(3);

    let v4 = _mm256_add_epi64(r4_part, c_lo);
    r[4] = _mm256_and_si256(v4, m44);
    let c4_2 = _mm256_srli_epi64(v4, 44);
    let v9 = _mm256_add_epi64(r9_part, c_hi);
    r[9] = _mm256_and_si256(v9, m44);
    let c9_2 = _mm256_srli_epi64(v9, 44);

    let f0 = _mm256_add_epi64(r[0], c9_2);
    r[0] = _mm256_and_si256(f0, m45);
    r[1] = _mm256_add_epi64(r[1], _mm256_srli_epi64(f0, 45));
    let f5 = _mm256_add_epi64(r[5], _mm256_add_epi64(c4_2, c9_2));
    r[5] = _mm256_and_si256(f5, m45);
    r[6] = _mm256_add_epi64(r[6], _mm256_srli_epi64(f5, 45));

    Fe4(r)
}

// ===========================================================================
// 4-lane Twisted Edwards point operations: P = [X, Y, Z, T]
// ===========================================================================

#[target_feature(enable = "avx512ifma,avx512vl,avx512dq")]
#[inline]
fn tw4_identity() -> Fe4 {
    let z = _mm256_setzero_si256();
    let mut r = [z; 10];
    // [X=0, Y=1, Z=1, T=0]
    r[0] = _mm256_set_epi64x(0, 1, 1, 0);
    Fe4(r)
}

#[target_feature(enable = "avx512ifma,avx512vl,avx512dq")]
#[inline]
#[expect(clippy::indexing_slicing, reason = "fixed 10-limb array")]
fn twisted_to_fe4(pt: &TwistedPoint) -> Fe4 {
    let x = fe8_to_limbs10(&pt.x);
    let y = fe8_to_limbs10(&pt.y);
    let z = fe8_to_limbs10(&pt.z);
    let t = fe8_to_limbs10(&pt.t);
    let mut out = [_mm256_setzero_si256(); 10];
    for i in 0..10 {
        out[i] = _mm256_set_epi64x(t[i] as i64, z[i] as i64, y[i] as i64, x[i] as i64);
    }
    Fe4(out)
}

#[target_feature(enable = "avx512ifma,avx512vl,avx512dq")]
#[inline]
#[expect(clippy::indexing_slicing, reason = "fixed 10-limb array")]
fn fe4_to_xyz_fe8(p: &Fe4) -> (Field, Field, Field) {
    let mut x = [0u64; 10];
    let mut y = [0u64; 10];
    let mut z = [0u64; 10];
    for i in 0..10 {
        x[i] = _mm256_extract_epi64(p.0[i], 0) as u64;
        y[i] = _mm256_extract_epi64(p.0[i], 1) as u64;
        z[i] = _mm256_extract_epi64(p.0[i], 2) as u64;
    }
    (limbs10_to_fe8(x), limbs10_to_fe8(y), limbs10_to_fe8(z))
}

/// Twisted Edwards doubling in 1 `fe4_sq` + 1 `fe4_mul`:
/// `[X, Y, Z, T] -> [E*F, G*H, F*G, E*H]`.
#[target_feature(enable = "avx512ifma,avx512vl,avx512dq")]
#[inline]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "fixed 10-limb vectors; 2*P_LIMBS and 3*P_LIMBS keep all subtractions positive"
)]
fn tw4_double(p: &Fe4) -> Fe4 {
    let z = _mm256_setzero_si256();
    let mut in_sq = [z; 10];
    for (dst, &pi) in in_sq.iter_mut().zip(&p.0) {
        let px = _mm256_permute4x64_epi64(pi, 0b00_00_00_00);
        let py = _mm256_permute4x64_epi64(pi, 0b01_01_01_01);
        let xpy = _mm256_add_epi64(px, py);
        *dst = _mm256_mask_blend_epi64(0b1000, pi, xpy);
    }
    // sq = [A=X^2, B=Y^2, C=Z^2, S=(X+Y)^2]
    let sq = fe4_sq(&Fe4(in_sq));

    let mut u = [z; 10];
    let mut v = [z; 10];
    for i in 0..10 {
        let p2 = _mm256_set1_epi64x((2 * P_LIMBS[i]) as i64);
        let p3 = _mm256_set1_epi64x((3 * P_LIMBS[i]) as i64);
        let a = _mm256_permute4x64_epi64(sq.0[i], 0b00_00_00_00);
        let b = _mm256_permute4x64_epi64(sq.0[i], 0b01_01_01_01);
        let c = _mm256_permute4x64_epi64(sq.0[i], 0b10_10_10_10);
        let s = _mm256_permute4x64_epi64(sq.0[i], 0b11_11_11_11);

        let h = _mm256_add_epi64(a, b);
        let g = _mm256_sub_epi64(_mm256_add_epi64(b, p2), a);
        let e = _mm256_sub_epi64(_mm256_add_epi64(s, p3), h);
        let c2 = _mm256_add_epi64(c, c);
        let f = _mm256_sub_epi64(_mm256_add_epi64(_mm256_add_epi64(c2, a), p2), b);

        // u = [E, G, F, E], v = [F, H, G, H]
        let ef = _mm256_mask_blend_epi64(0b0100, e, f);
        u[i] = _mm256_mask_blend_epi64(0b0010, ef, g);
        let fh = _mm256_mask_blend_epi64(0b1010, f, h);
        v[i] = _mm256_mask_blend_epi64(0b0100, fh, g);
    }

    fe4_mul(&Fe4(u), &Fe4(v))
}

/// Twisted Edwards Niels addition in 2 `fe4_mul`s:
/// `p = [X, Y, Z, T]`, `q = [y_minus_x, y_plus_x, 2*d'*T_q, Z_q]`.
#[target_feature(enable = "avx512ifma,avx512vl,avx512dq")]
#[inline]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "fixed 10-limb vectors; 2*P_LIMBS keeps all subtractions positive"
)]
fn tw4_add_niels(p: &Fe4, q: &Fe4) -> Fe4 {
    let z = _mm256_setzero_si256();
    let mut in1 = [z; 10];
    for i in 0..10 {
        let p2 = _mm256_set1_epi64x((2 * P_LIMBS[i]) as i64);
        let px = _mm256_permute4x64_epi64(p.0[i], 0b00_00_00_00);
        let py = _mm256_permute4x64_epi64(p.0[i], 0b01_01_01_01);
        let ymx = _mm256_sub_epi64(_mm256_add_epi64(py, p2), px);
        let ypx = _mm256_add_epi64(py, px);
        // [Y-X, Y+X, T (lane 3 of p), Z (lane 2 of p)]
        let zt = _mm256_permute4x64_epi64(p.0[i], 0b10_11_00_00);
        let l01 = _mm256_mask_blend_epi64(0b0010, ymx, ypx);
        in1[i] = _mm256_mask_blend_epi64(0b1100, l01, zt);
    }
    // m1 = [A=(Y-X)(y-x), B=(Y+X)(y+x), C=T*td, ZZ=Z*Zq]
    let m1 = fe4_mul(&Fe4(in1), q);

    let mut u = [z; 10];
    let mut v = [z; 10];
    for i in 0..10 {
        let p2 = _mm256_set1_epi64x((2 * P_LIMBS[i]) as i64);
        let a = _mm256_permute4x64_epi64(m1.0[i], 0b00_00_00_00);
        let b = _mm256_permute4x64_epi64(m1.0[i], 0b01_01_01_01);
        let c = _mm256_permute4x64_epi64(m1.0[i], 0b10_10_10_10);
        let zz = _mm256_permute4x64_epi64(m1.0[i], 0b11_11_11_11);

        let d = _mm256_add_epi64(b, a);
        let e = _mm256_sub_epi64(_mm256_add_epi64(b, p2), a);
        let f = _mm256_sub_epi64(_mm256_add_epi64(zz, p2), c);
        let g = _mm256_add_epi64(zz, c);

        // u = [E, G, F, E], v = [F, D, G, D]
        let ef = _mm256_mask_blend_epi64(0b0100, e, f);
        u[i] = _mm256_mask_blend_epi64(0b0010, ef, g);
        let fd = _mm256_mask_blend_epi64(0b1010, f, d);
        v[i] = _mm256_mask_blend_epi64(0b0100, fd, g);
    }

    fe4_mul(&Fe4(u), &Fe4(v))
}

/// Negate a `Niels4` point: swap lanes `0 <-> 1` (`y-x <-> y+x`) and negate lane `2` (`2p - td`).
#[target_feature(enable = "avx512ifma,avx512vl,avx512dq")]
#[inline]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "fixed 10-limb vectors; td <= 2^45 < 2*P_LIMBS"
)]
fn tw4_neg_niels(q: &Fe4) -> Fe4 {
    let mut out = [_mm256_setzero_si256(); 10];
    for i in 0..10 {
        let p2 = _mm256_set1_epi64x((2 * P_LIMBS[i]) as i64);
        let swapped = _mm256_permute4x64_epi64(q.0[i], 0b11_10_00_01);
        let neg_td = _mm256_sub_epi64(p2, q.0[i]);
        out[i] = _mm256_mask_blend_epi64(0b0100, swapped, neg_td);
    }
    Fe4(out)
}

/// Convert a 4-lane `TwistedPoint` (`[X, Y, Z, T]`) to projective `Niels4`
/// `[Y - X, Y + X, 2*d'*T, Z]` (for variable-time verification precomputation).
#[target_feature(enable = "avx512ifma,avx512vl,avx512dq")]
#[inline]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "fixed 10-limb vectors; 78164 * limb < 2^62 fits in u64"
)]
fn tw4_to_projective_niels(p: &Fe4) -> Fe4 {
    let z = _mm256_setzero_si256();
    let m45 = _mm256_set1_epi64x(MASK45 as i64);
    let m44 = _mm256_set1_epi64x(MASK44 as i64);
    // Multiply T (lane 3) by 78164, then negate to get (-78164)*T = 2*d'*T.
    let mut td_mul = [z; 10];
    let k78164 = _mm256_set1_epi64x(78164);
    for (dst, &pi) in td_mul.iter_mut().zip(&p.0) {
        let pt = _mm256_permute4x64_epi64(pi, 0b11_11_11_11);
        *dst = _mm256_mullo_epi64(pt, k78164);
    }
    let mut c0 = z;
    let mut c1 = z;
    for i in 0..4 {
        let v0 = _mm256_add_epi64(td_mul[i], c0);
        td_mul[i] = _mm256_and_si256(v0, m45);
        c0 = _mm256_srli_epi64(v0, 45);
        let v1 = _mm256_add_epi64(td_mul[i + 5], c1);
        td_mul[i + 5] = _mm256_and_si256(v1, m45);
        c1 = _mm256_srli_epi64(v1, 45);
    }
    let v4 = _mm256_add_epi64(td_mul[4], c0);
    td_mul[4] = _mm256_and_si256(v4, m44);
    let c4 = _mm256_srli_epi64(v4, 44);
    let v9 = _mm256_add_epi64(td_mul[9], c1);
    td_mul[9] = _mm256_and_si256(v9, m44);
    let c9 = _mm256_srli_epi64(v9, 44);
    let f0 = _mm256_add_epi64(td_mul[0], c9);
    td_mul[0] = _mm256_and_si256(f0, m45);
    td_mul[1] = _mm256_add_epi64(td_mul[1], _mm256_srli_epi64(f0, 45));
    let f5 = _mm256_add_epi64(td_mul[5], _mm256_add_epi64(c4, c9));
    td_mul[5] = _mm256_and_si256(f5, m45);
    td_mul[6] = _mm256_add_epi64(td_mul[6], _mm256_srli_epi64(f5, 45));

    let mut out = [z; 10];
    for i in 0..10 {
        let p2 = _mm256_set1_epi64x((2 * P_LIMBS[i]) as i64);
        let px = _mm256_permute4x64_epi64(p.0[i], 0b00_00_00_00);
        let py = _mm256_permute4x64_epi64(p.0[i], 0b01_01_01_01);
        let pz = _mm256_permute4x64_epi64(p.0[i], 0b10_10_10_10);
        let pz2 = _mm256_add_epi64(pz, pz);
        let ymx = _mm256_sub_epi64(_mm256_add_epi64(py, p2), px);
        let ypx = _mm256_add_epi64(py, px);
        let neg_td = _mm256_sub_epi64(p2, td_mul[i]);
        let l01 = _mm256_mask_blend_epi64(0b0010, ymx, ypx);
        let l012 = _mm256_mask_blend_epi64(0b0100, l01, neg_td);
        out[i] = _mm256_mask_blend_epi64(0b1000, l012, pz2);
    }
    Fe4(out)
}

/// Constant-time SIMD lookup from a 16-entry `Niels4Data` sub-table with optional negation.
#[target_feature(enable = "avx512ifma,avx512vl,avx512dq")]
#[inline]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "fixed 16-entry table and 10-limb vectors"
)]
fn select_niels4_ct(table: &[Niels4Data; 16], idx: usize, negate: u8) -> Fe4 {
    let z = _mm256_setzero_si256();
    let mut acc = [z; 10];
    let idx = core::hint::black_box(idx);
    for (entry_i, entry) in table.iter().enumerate() {
        let eq = u64::from(entry_i == idx);
        let mask = _mm256_set1_epi64x(core::hint::black_box(0u64.wrapping_sub(eq)) as i64);
        for (dst, row) in acc.iter_mut().zip(&entry.0) {
            let ptr = row.as_ptr().cast::<__m256i>();
            // SAFETY: Niels4Data is `repr(C, align(32))` and each row is 32 bytes.
            let v = unsafe { _mm256_load_si256(ptr) };
            *dst = _mm256_or_si256(*dst, _mm256_and_si256(v, mask));
        }
    }
    let neg_all =
        _mm256_set1_epi64x(core::hint::black_box(0u64.wrapping_sub(u64::from(negate))) as i64);
    for k in 0..10 {
        let p2 = _mm256_set1_epi64x((2 * P_LIMBS[k]) as i64);
        let swapped = _mm256_permute4x64_epi64(acc[k], 0b11_10_00_01);
        let neg_td = _mm256_sub_epi64(p2, acc[k]);
        let negated = _mm256_mask_blend_epi64(0b0100, swapped, neg_td);
        acc[k] = _mm256_or_si256(
            _mm256_andnot_si256(neg_all, acc[k]),
            _mm256_and_si256(neg_all, negated),
        );
    }
    Fe4(acc)
}

#[target_feature(enable = "avx512ifma,avx512vl,avx512dq")]
#[inline]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "col in 0..10, c in 0..9 => slot < 90"
)]
fn basepoint_mul_ifma_inner(s_div_4: &[u8; 56]) -> (Field, Field, Field) {
    let (idxs, negs) = recode_signed_comb(s_div_4);
    let mut acc = tw4_identity();
    for col in (0..10usize).rev() {
        if col < 9 {
            acc = tw4_double(&acc);
        }
        for (c, comb_table) in COMB_IFMA.iter().enumerate() {
            let slot = col * 9 + c;
            let pt = select_niels4_ct(comb_table, usize::from(idxs[slot]), negs[slot]);
            acc = tw4_add_niels(&acc, &pt);
        }
    }
    let (tx, ty, tz) = fe4_to_xyz_fe8(&acc);
    twisted_to_untwisted(&tx, &ty, &tz)
}

// ===========================================================================
// Public MCDT-guarded entry points & x86_64 runtime dispatch
// ===========================================================================

#[target_feature(enable = "avx512ifma,avx512vl,avx512dq")]
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "224-bit 4-base Straus loop over fixed 8-entry and 64-entry tables"
)]
fn ed448_verify_ifma_inner(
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
    let c1_bytes = words7_to_bytes56(&[c1_abs[0], c1_abs[1], c1_abs[2], c1_abs[3], 0, 0, 0]);
    let mut ss = scalar_mul_mod_l(s, &c1_bytes);
    if c1_neg {
        ss = scalar_neg_mod_l(&ss);
    }

    let ss_w = bytes56_to_words7(&ss);
    const MASK31: u64 = (1u64 << 31) - 1;
    let s0 = [ss_w[0], ss_w[1], ss_w[2], ss_w[3] & MASK31];
    let s1 = [
        (ss_w[3] >> 31) | (ss_w[4] << 33),
        (ss_w[4] >> 31) | (ss_w[5] << 33),
        (ss_w[5] >> 31) | (ss_w[6] << 33),
        ss_w[6] >> 31,
    ];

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

    let p_a = twisted_to_fe4(&a_tw.negate());
    let p_r = twisted_to_fe4(&if c1_neg { r_tw } else { r_tw.negate() });

    let a2 = tw4_double(&p_a);
    let mut table_a = [tw4_to_projective_niels(&p_a); 8];
    for i in 1..8 {
        let cur = tw4_add_niels(&a2, &table_a[i - 1]);
        table_a[i] = tw4_to_projective_niels(&cur);
    }

    let r2 = tw4_double(&p_r);
    let mut table_r = [tw4_to_projective_niels(&p_r); 8];
    for i in 1..8 {
        let cur = tw4_add_niels(&r2, &table_r[i - 1]);
        table_r[i] = tw4_to_projective_niels(&cur);
    }

    let mut acc = tw4_identity();
    for j in (0..=top).rev() {
        if j < top {
            acc = tw4_double(&acc);
        }

        let da = naf_a[j];
        if da > 0 {
            acc = tw4_add_niels(&acc, &table_a[(da >> 1) as usize]);
        } else if da < 0 {
            let neg = tw4_neg_niels(&table_a[((-da) >> 1) as usize]);
            acc = tw4_add_niels(&acc, &neg);
        }

        let dr = naf_r[j];
        if dr > 0 {
            acc = tw4_add_niels(&acc, &table_r[(dr >> 1) as usize]);
        } else if dr < 0 {
            let neg = tw4_neg_niels(&table_r[((-dr) >> 1) as usize]);
            acc = tw4_add_niels(&acc, &neg);
        }

        let ds0 = naf_s0[j];
        if ds0 > 0 {
            let pt = load_niels4(&ODD_IFMA[(ds0 >> 1) as usize]);
            acc = tw4_add_niels(&acc, &pt);
        } else if ds0 < 0 {
            let pt = tw4_neg_niels(&load_niels4(&ODD_IFMA[((-ds0) >> 1) as usize]));
            acc = tw4_add_niels(&acc, &pt);
        }

        let ds1 = naf_s1[j];
        if ds1 > 0 {
            let pt = load_niels4(&ODD_223_IFMA[(ds1 >> 1) as usize]);
            acc = tw4_add_niels(&acc, &pt);
        } else if ds1 < 0 {
            let pt = tw4_neg_niels(&load_niels4(&ODD_223_IFMA[((-ds1) >> 1) as usize]));
            acc = tw4_add_niels(&acc, &pt);
        }
    }

    let (x, y, z) = fe4_to_xyz_fe8(&acc);
    x.is_zero() == 1 && y.ct_eq(z) == 1
}

#[inline(never)]
fn ed448_base_mul_compress_ifma(
    _token: HaveIfmaForCurve448,
    out: &mut [u8; 57],
    scalar: &[u8; 56],
) {
    let _mcdt = low::Mcdt::enter();
    let s_div_4 = scalar_div_by_4(scalar);
    // SAFETY: `_token` proves AVX, AVX2, AVX-512 F, DQ, VL, and IFMA are available.
    let (x, y, z) = unsafe { basepoint_mul_ifma_inner(&s_div_4) };
    *out = compress_untwisted(&x, &y, &z);
}

#[inline(never)]
fn ed448_base_mul_keypair_ifma(
    _token: HaveIfmaForCurve448,
    scalar: &[u8; 56],
) -> ([u8; 57], TwistedPoint) {
    let _mcdt = low::Mcdt::enter();
    let s_div_4 = scalar_div_by_4(scalar);
    // SAFETY: `_token` proves AVX, AVX2, AVX-512 F, DQ, VL, and IFMA are available.
    let (x, y, z) = unsafe { basepoint_mul_ifma_inner(&s_div_4) };
    curve448::compress_untwisted_with_twisted(&x, &y, &z)
}

#[inline(never)]
fn ed448_verify_vartime_ifma(
    _token: HaveIfmaForCurve448,
    a_tw: &TwistedPoint,
    r_bytes: &[u8; 57],
    s: &[u8; 56],
    k: &[u8; 56],
) -> bool {
    let _mcdt = low::Mcdt::enter();
    // SAFETY: `_token` proves AVX, AVX2, AVX-512 F, DQ, VL, and IFMA are available.
    unsafe { ed448_verify_ifma_inner(a_tw, r_bytes, s, k) }
}

/// Dispatched Ed448 constant-time basepoint multiplication and compression.
pub(crate) fn ed448_base_mul_compress(out: &mut [u8; 57], scalar: &[u8; 56]) {
    if let Some(token) = HaveIfmaForCurve448::check() {
        ed448_base_mul_compress_ifma(token, out, scalar);
    } else {
        curve448::ed448_base_mul_compress(out, scalar);
    }
}

/// Dispatched Ed448 constant-time keypair derivation (compressed bytes + twisted point).
pub(crate) fn ed448_base_mul_keypair(scalar: &[u8; 56]) -> ([u8; 57], TwistedPoint) {
    if let Some(token) = HaveIfmaForCurve448::check() {
        ed448_base_mul_keypair_ifma(token, scalar)
    } else {
        curve448::ed448_base_mul_keypair(scalar)
    }
}

/// Dispatched Ed448 variable-time verification (Half-GCD 4-base Straus).
pub(crate) fn ed448_verify_vartime(
    a_tw: &TwistedPoint,
    r_bytes: &[u8; 57],
    s: &[u8; 56],
    k: &[u8; 56],
) -> bool {
    if let Some(token) = HaveIfmaForCurve448::check() {
        ed448_verify_vartime_ifma(token, a_tw, r_bytes, s, k)
    } else {
        curve448::ed448_verify_vartime(a_tw, r_bytes, s, k)
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::low::generic::curve448::scalar_reduce_u448;

    #[test]
    fn ifma_matches_generic() {
        let Some(token) = HaveIfmaForCurve448::check() else {
            return;
        };
        let scalar: [u8; 56] =
            core::array::from_fn(|i| (i as u8).wrapping_mul(37).wrapping_add(11));

        let reduced = scalar_reduce_u448(&scalar);
        let mut g_ed = [0u8; 57];
        let mut i_ed = [0u8; 57];
        curve448::ed448_base_mul_compress(&mut g_ed, &reduced);
        ed448_base_mul_compress_ifma(token, &mut i_ed, &reduced);
        assert_eq!(g_ed, i_ed);

        // Verify valid and tampered Ed448 signatures match between generic and IFMA.
        let a_tw = curve448::ed448_decode_public_key(&g_ed).unwrap();
        let r_scalar = scalar_reduce_u448(&core::array::from_fn(|i| {
            (i as u8).wrapping_mul(53).wrapping_add(7)
        }));
        let mut r_bytes = [0u8; 57];
        curve448::ed448_base_mul_compress(&mut r_bytes, &r_scalar);
        let k_scalar = scalar_reduce_u448(&core::array::from_fn(|i| {
            (i as u8).wrapping_mul(97).wrapping_add(3)
        }));
        let s_scalar = curve448::scalar_madd(&k_scalar, &reduced, &r_scalar);
        assert!(curve448::ed448_verify_vartime(
            &a_tw, &r_bytes, &s_scalar, &k_scalar
        ));
        assert!(ed448_verify_vartime_ifma(
            token, &a_tw, &r_bytes, &s_scalar, &k_scalar
        ));
        let mut bad_s = s_scalar;
        bad_s[0] ^= 1;
        assert!(!curve448::ed448_verify_vartime(
            &a_tw, &r_bytes, &bad_s, &k_scalar
        ));
        assert!(!ed448_verify_vartime_ifma(
            token, &a_tw, &r_bytes, &bad_s, &k_scalar
        ));
    }

    #[test]
    fn limb_conversions_preserve_carry_boundaries() {
        const MASK56: u64 = (1u64 << 56) - 1;
        // Adversarial 8x56 input with carry out of limb 7 and limb 0/4 == MASK56.
        let fe_adv = Field::from_u56_limbs([MASK56, 1, 0, 0, MASK56, 1, 0, 1u64 << 56]);
        let l10 = fe8_to_limbs10(&fe_adv);
        for (i, &limb) in l10.iter().enumerate() {
            let max = if i == 4 || i == 9 { MASK44 } else { MASK45 };
            assert!(limb <= max, "limb {i} out of range: {limb:#x}");
        }
        assert_eq!(limbs10_to_fe8(l10).encode(), fe_adv.encode());

        // Adversarial 10-limb input where carry out of limb 9 hits MASK45 in limb 0/5 with bit 0 set in limb 1/6.
        let l_adv = [MASK45, 1, 0, 0, 0, MASK45, 1, 0, 0, MASK44 + 1];
        let back = limbs10_to_fe8(l_adv);
        // Expected value mod p: (2^45 - 1) + 2^45 + (2^45 - 1)*2^224 + 2^269 + 2^448
        // Since 2^448 = 2^224 + 1 (mod p), this equals (2^46) + 2^46 * 2^224.
        let expected = Field::from_u56_limbs([1u64 << 46, 0, 0, 0, 1u64 << 46, 0, 0, 0]);
        assert_eq!(back.encode(), expected.encode());
    }

    #[test]
    #[ignore = "admin/ct-sde runs it under Intel SDE"]
    fn ct_sde_curve448_ifma() {
        let token = HaveIfmaForCurve448::check().expect("AVX-512 IFMA");
        let mut s = super::super::ct_sde::seed();
        let mut scalar = [0u8; 56];
        for b in scalar.iter_mut() {
            s = s
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            *b = (s >> 56) as u8;
        }
        let reduced = scalar_reduce_u448(&scalar);
        let mut pub_ed = [0u8; 57];
        super::super::ct_sde::traced(|| ed448_base_mul_compress_ifma(token, &mut pub_ed, &reduced));
    }
}
