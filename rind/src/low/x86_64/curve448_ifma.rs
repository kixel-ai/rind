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
//! The non-inlined caller holds the CPU token and MCDT guard across the
//! assembly call. Only the Straus arm processes public verification data.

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

static MASK52: u64 = (1u64 << 52) - 1;
static TD_FACTOR: u64 = 78164;
static P_LIMBS: [u64; 10] = [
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

/// Ten aligned rows of four field elements. Niels points store `[y_minus_x, y_plus_x, td, 1]`.
#[repr(C, align(32))]
#[derive(Clone, Copy)]
struct Fe4([[u64; 4]; 10]);

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "fixed 10-limb array"
)]
#[cfg_attr(coverage_nightly, coverage(off))] // const-evaluated only
const fn affine_niels_to_niels4(p: &AffineNielsPoint) -> Fe4 {
    let ymx = fe8_to_limbs10(&p.y_minus_x);
    let ypx = fe8_to_limbs10(&p.y_plus_x);
    let td = fe8_to_limbs10(&p.td);
    let mut rows = [[0u64; 4]; 10];
    let mut i = 0;
    while i < 10 {
        rows[i] = [ymx[i], ypx[i], td[i], if i == 0 { 1 } else { 0 }];
        i += 1;
    }
    Fe4(rows)
}

#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "fixed-size comb table [9][16]"
)]
#[cfg_attr(coverage_nightly, coverage(off))] // const-evaluated only
const fn build_comb_ifma() -> [[Fe4; 16]; 9] {
    let mut out = [[Fe4([[0; 4]; 10]); 16]; 9];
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
const fn build_odd_ifma(src: &[AffineNielsPoint; 64]) -> [Fe4; 64] {
    let mut out = [Fe4([[0; 4]; 10]); 64];
    let mut i = 0;
    while i < 64 {
        out[i] = affine_niels_to_niels4(&src[i]);
        i += 1;
    }
    out
}

static COMB_IFMA: [[Fe4; 16]; 9] = build_comb_ifma();
static ODD_IFMA: [Fe4; 64] = build_odd_ifma(&BASEPOINT_ODD_MULTIPLES);
static ODD_223_IFMA: [Fe4; 64] = build_odd_ifma(&BASEPOINT_223_ODD_MULTIPLES);

// C layout gives the public tag at byte 0 and the pointers at 8, 16, ...
// Keeping the tables as arguments lets signing-only builds omit the odd multiples.
#[repr(C, u8)]
#[expect(dead_code, reason = "the assembly reads the variant fields")]
enum Multiplication<'a> {
    Comb(&'a [u8; 90], &'a [u8; 90], &'a [[Fe4; 16]; 9]) = 0,
    Straus(
        &'a [[i8; 224]; 4],
        &'a mut [[Fe4; 8]; 2],
        &'a [Fe4; 64],
        &'a [Fe4; 64],
    ) = 1,
}

// SAFETY: requires HaveIfmaForCurve448 and an active Mcdt guard. The five
// disjoint 320-byte slots hold the result, two factors, the second factor's
// half-sum and a doubled point. Straus starts with A and R in table slot 0
// and width-5,5,8,8 NAFs. Only public digits may reach the indexed lookup.
#[unsafe(naked)]
unsafe extern "sysv64" fn curve448_mul(scratch: *mut [Fe4; 5], input: *mut Multiplication<'_>) {
    core::arch::naked_asm!(
        include_str!("curve448_ifma.s"),
        p = sym P_LIMBS,
        td = sym TD_FACTOR,
        mask52 = sym MASK52,
    );
}

#[expect(clippy::indexing_slicing, reason = "from_fn visits each of ten rows")]
fn twisted_to_fe4(pt: &TwistedPoint) -> Fe4 {
    let [x, y, z, t] = [&pt.x, &pt.y, &pt.z, &pt.t].map(fe8_to_limbs10);
    Fe4(core::array::from_fn(|i| [x[i], y[i], z[i], t[i]]))
}

#[inline(never)]
fn multiply(_token: HaveIfmaForCurve448, mut input: Multiplication<'_>) -> (Field, Field, Field) {
    let _mcdt = low::Mcdt::enter();
    let mut scratch = [Fe4([[0; 4]; 10]); 5];
    // SAFETY: the token and guard cover the call. Both constructors supply
    // distinct arrays of the declared sizes and the NAF widths above.
    unsafe { asm_call!(unsafe extern "sysv64" curve448_mul(&mut scratch, &mut input)) };
    let rows = scratch[0].0;
    (
        limbs10_to_fe8(rows.map(|[x, _, _, _]| x)),
        limbs10_to_fe8(rows.map(|[_, y, _, _]| y)),
        limbs10_to_fe8(rows.map(|[_, _, z, _]| z)),
    )
}

fn basepoint_mul_ifma_inner(
    token: HaveIfmaForCurve448,
    scalar: &[u8; 56],
) -> (Field, Field, Field) {
    let (indices, signs) = recode_signed_comb(&scalar_div_by_4(scalar));
    let (tx, ty, tz) = multiply(token, Multiplication::Comb(&indices, &signs, &COMB_IFMA));
    twisted_to_untwisted(&tx, &ty, &tz)
}

#[inline(never)]
fn ed448_verify_vartime_ifma(
    token: HaveIfmaForCurve448,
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

    let digits = [
        non_adjacent_form_224(&c0, 5),
        non_adjacent_form_224(&c1_abs, 5),
        non_adjacent_form_224(&s0, 8),
        non_adjacent_form_224(&s1, 8),
    ];
    let mut tables = [[Fe4([[0; 4]; 10]); 8]; 2];
    tables[0][0] = twisted_to_fe4(&a_tw.negate());
    tables[1][0] = twisted_to_fe4(&if c1_neg { r_tw } else { r_tw.negate() });
    let (x, y, z) = multiply(
        token,
        Multiplication::Straus(&digits, &mut tables, &ODD_IFMA, &ODD_223_IFMA),
    );
    x.is_zero() == 1 && y.ct_eq(z) == 1
}

#[inline(never)]
fn ed448_base_mul_compress_ifma(token: HaveIfmaForCurve448, out: &mut [u8; 57], scalar: &[u8; 56]) {
    let (x, y, z) = basepoint_mul_ifma_inner(token, scalar);
    *out = compress_untwisted(&x, &y, &z);
}

#[inline(never)]
fn ed448_base_mul_keypair_ifma(
    token: HaveIfmaForCurve448,
    scalar: &[u8; 56],
) -> ([u8; 57], TwistedPoint) {
    let (x, y, z) = basepoint_mul_ifma_inner(token, scalar);
    curve448::compress_untwisted_with_twisted(&x, &y, &z)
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
