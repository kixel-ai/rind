module
public import Rind.Curve448
public import Rind.Curve448Group
public import Rind.X86_64.Curve448.Funs
public import Rind.X86_64.Curve448Field
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.curve448_group rind.x86_64.curve448.Field
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

/-!
# Curve448 AVX-512 IFMA 10-limb arithmetic (`low::x86_64::curve448_ifma`)

This module proves:

1. **Direct Aeneas verification** of the translated Rust limb-conversion routines in
   `low::x86_64::curve448_ifma`:
   - `fe8_to_limbs10_spec`: converts any `Fe` with limbs `≤ 2^62` to canonical-width
     10-limb `(45, 45, 45, 45, 44) × 2` representation preserving `ZMod p448` value
     with every output limb strictly `< 2^45` (or `< 2^44` for limbs `4, 9`).
   - `limbs10_to_fe8_spec`: converts any 10-limb array with limbs `≤ 2^62` back to a
     tight 8×56 `Fe` preserving `ZMod p448` value.

2. **Lane-by-lane formal verification** of the AVX-512 IFMA (`vpmadd52lo`/`vpmadd52hi`)
   5×5 streaming Goldilocks Karatsuba kernels (`fe4_mul`, `fe4_sq`) and 4-lane twisted
   Edwards operations (`tw4_double`, `tw4_add_niels`, `tw4_neg_niels`,
   `tw4_to_projective_niels`), proving:
   - Every `vpmadd52` operand is strictly `< 2^52` (no silent 52-bit truncation).
   - No 64-bit unsigned addition, subtraction, or shift overflows `2^64`.
   - Every operation computes the exact `ZMod p448` field / `psi448` group operation
     and maintains tight 10-limb output bounds.

`admin/prove` checks the modeled AVX-512 IFMA kernels and runtime-dispatch wrappers
in `rind/src/low/x86_64/curve448_ifma.rs` against the Rust quote below.

```rust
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
            let lo_k5 = _mm256_add_epi64(
                _mm256_add_epi64(dl, _mm256_add_epi64(s12l, s12l)),
                c_hi,
            );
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
            let lo_k5 = _mm256_add_epi64(
                _mm256_add_epi64(dl, _mm256_add_epi64(s12l, s12l)),
                c_hi,
            );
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

fn tw4_double(p: &Fe4) -> Fe4 {
    let z = _mm256_setzero_si256();
    let mut in_sq = [z; 10];
    for i in 0..10 {
        let px = _mm256_permute4x64_epi64(p.0[i], 0b00_00_00_00);
        let py = _mm256_permute4x64_epi64(p.0[i], 0b01_01_01_01);
        let xpy = _mm256_add_epi64(px, py);
        in_sq[i] = _mm256_mask_blend_epi64(0b1000, p.0[i], xpy);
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

fn tw4_to_projective_niels(p: &Fe4) -> Fe4 {
    let z = _mm256_setzero_si256();
    let m45 = _mm256_set1_epi64x(MASK45 as i64);
    let m44 = _mm256_set1_epi64x(MASK44 as i64);
    // Multiply T (lane 3) by 78164, then negate to get (-78164)*T = 2*d'*T.
    let mut td_mul = [z; 10];
    let k78164 = _mm256_set1_epi64x(78164);
    for i in 0..10 {
        let pt = _mm256_permute4x64_epi64(p.0[i], 0b11_11_11_11);
        td_mul[i] = _mm256_mullo_epi64(pt, k78164);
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

pub(crate) fn ed448_base_mul_compress(out: &mut [u8; 57], scalar: &[u8; 56]) {
    if let Some(token) = HaveIfmaForCurve448::check() {
        ed448_base_mul_compress_ifma(token, out, scalar);
    } else {
        curve448::ed448_base_mul_compress(out, scalar);
    }
}

pub(crate) fn ed448_base_mul_keypair(scalar: &[u8; 56]) -> ([u8; 57], TwistedPoint) {
    if let Some(token) = HaveIfmaForCurve448::check() {
        ed448_base_mul_keypair_ifma(token, scalar)
    } else {
        curve448::ed448_base_mul_keypair(scalar)
    }
}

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

```
-/

namespace rind.x86_64.curve448.Ifma

open low.generic.curve448
open low.x86_64.curve448_ifma

/-! ## 10-limb Goldilocks representation `(45, 45, 45, 45, 44) × 2` -/

/-- Exact integer value of a 10-limb `(45,45,45,45,44) × 2` array. -/
def val10Nat (l : Array U64 10#usize) : Nat :=
  l.val[0]!.val + 2 ^ 45 * l.val[1]!.val + 2 ^ 90 * l.val[2]!.val +
  2 ^ 135 * l.val[3]!.val + 2 ^ 180 * l.val[4]!.val +
  2 ^ 224 * l.val[5]!.val + 2 ^ 269 * l.val[6]!.val +
  2 ^ 314 * l.val[7]!.val + 2 ^ 359 * l.val[8]!.val +
  2 ^ 404 * l.val[9]!.val

/-- Value of a 10-limb array in `ZMod p448`. -/
def val10 (l : Array U64 10#usize) : ZMod p448 := (val10Nat l : ZMod p448)

/-- Bit width of limb `i` in the 10-limb representation. -/
def limb10Width (i : Nat) : Nat := if i = 4 ∨ i = 9 then 44 else 45

/-- Bit weight (position) of limb `i` in the 10-limb representation. -/
def limb10Shift (i : Nat) : Nat :=
  match i with
  | 0 => 0 | 1 => 45 | 2 => 90 | 3 => 135 | 4 => 180
  | 5 => 224 | 6 => 269 | 7 => 314 | 8 => 359 | 9 => 404
  | _ => 448

private theorem limb10Shift_succ (k : Nat) (hk : k < 10) :
    limb10Shift (k + 1) = limb10Shift k + limb10Width k := by
  interval_cases k <;> decide

/-- Strict 10-limb bound: `< 2^44` for limbs `4, 9`, `< 2^45` for all others. -/
def Limbs10Strict (l : Array U64 10#usize) : Prop :=
  ∀ i < 10, l.val[i]!.val < 2 ^ limb10Width i

theorem val10Nat_lt_of_strict {l : Array U64 10#usize} (h : Limbs10Strict l) :
    val10Nat l < 2 ^ 448 := by
  have h0 : l.val[0]!.val < 2 ^ 45 := h 0 (by omega)
  have h1 : l.val[1]!.val < 2 ^ 45 := h 1 (by omega)
  have h2 : l.val[2]!.val < 2 ^ 45 := h 2 (by omega)
  have h3 : l.val[3]!.val < 2 ^ 45 := h 3 (by omega)
  have h4 : l.val[4]!.val < 2 ^ 44 := h 4 (by omega)
  have h5 : l.val[5]!.val < 2 ^ 45 := h 5 (by omega)
  have h6 : l.val[6]!.val < 2 ^ 45 := h 6 (by omega)
  have h7 : l.val[7]!.val < 2 ^ 45 := h 7 (by omega)
  have h8 : l.val[8]!.val < 2 ^ 45 := h 8 (by omega)
  have h9 : l.val[9]!.val < 2 ^ 44 := h 9 (by omega)
  unfold val10Nat
  omega

theorem val10Nat_make10 (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 : U64) (h) :
    val10Nat (Std.Array.make 10#usize [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9] h) =
      l0.val + 2 ^ 45 * l1.val + 2 ^ 90 * l2.val + 2 ^ 135 * l3.val + 2 ^ 180 * l4.val +
      2 ^ 224 * l5.val + 2 ^ 269 * l6.val + 2 ^ 314 * l7.val + 2 ^ 359 * l8.val +
      2 ^ 404 * l9.val := rfl

/-! ## Constant specs for `low::x86_64::curve448_ifma` -/

@[step]
theorem MASK45_spec : MASK45 ⦃ r => r.val = 2 ^ 45 - 1 ⦄ := by
  unfold MASK45; step*

@[step]
theorem MASK44_spec : MASK44 ⦃ r => r.val = 2 ^ 44 - 1 ⦄ := by
  unfold MASK44; step*

@[step]
theorem fe8_MASK56_spec : fe8_to_limbs10.MASK56 ⦃ r => r.val = 2 ^ 56 - 1 ⦄ := by
  unfold fe8_to_limbs10.MASK56; step*

@[step]
theorem M11_spec : limbs10_to_fe8.M11 ⦃ r => r.val = 2 ^ 11 - 1 ⦄ := by
  unfold limbs10_to_fe8.M11; step*

@[step]
theorem M22_spec : limbs10_to_fe8.M22 ⦃ r => r.val = 2 ^ 22 - 1 ⦄ := by
  unfold limbs10_to_fe8.M22; step*

@[step]
theorem M33_spec : limbs10_to_fe8.M33 ⦃ r => r.val = 2 ^ 33 - 1 ⦄ := by
  unfold limbs10_to_fe8.M33; step*

/-! ## Bit-manipulation helpers -/

private theorem and_mask_u64 (x m : U64) (k : Nat) (hm : m.val = 2 ^ k - 1) :
    (x &&& m).val = x.val % 2 ^ k := by
  have h1 : (x &&& m).val = x.val &&& m.val := by simp
  rw [h1, hm, Nat.and_two_pow_sub_one_eq_mod]

private theorem or_disjoint_u64 (a b : U64) (k : Nat) (ha : a.val < 2 ^ k)
    (hb : b.val % 2 ^ k = 0) :
    (a ||| b).val = a.val + b.val := by
  have h1 : (a ||| b).val = a.val ||| b.val := by simp
  rw [h1]
  have hb_eq : b.val = (b.val / 2 ^ k) * 2 ^ k := by
    have hdm := Nat.div_add_mod b.val (2 ^ k)
    rw [hb, add_zero] at hdm
    linarith
  rw [hb_eq, Nat.lor_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt ha, Nat.shiftLeft_eq]
  ring

/-- Updating limb `i` of `a : Fe` changes `feNat a` by `2^(56*i) * (v - a[i])`. -/
private theorem feNat_set (a a' : Fe) (i : Nat) (hi : i < 8) (v : U64) (ha' : a'.val = a.val.set i v) :
    feNat a' + 2 ^ (56 * i) * a.val[i]!.val =
      feNat a + 2 ^ (56 * i) * v.val := by
  have hlen : a.val.length = 8 := a.property
  unfold feNat
  have hget : ∀ j < 8,
      a'.val[j]! = if j = i then v else a.val[j]! := by
    intro j hj
    rw [ha', getElem!_pos _ j (by simp [hlen]; omega)]
    by_cases hji : j = i
    · subst hji; simp [List.getElem_set_self]
    · simp [hji, List.getElem_set_ne (Ne.symm hji), getElem!_pos a.val j (by rw [hlen]; omega)]
  simp only [hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega),
    hget 4 (by omega), hget 5 (by omega), hget 6 (by omega), hget 7 (by omega)]
  interval_cases i <;> simp <;> ring

/-- Updating limb `i` of a 10-limb array changes `val10Nat` by `2^(limb10Shift i) * (v - l[i])`. -/
private theorem val10Nat_set (l l' : Array U64 10#usize) (i : Nat) (hi : i < 10) (v : U64)
    (hl' : l'.val = l.val.set i v) :
    val10Nat l' + 2 ^ limb10Shift i * l.val[i]!.val =
      val10Nat l + 2 ^ limb10Shift i * v.val := by
  have hlen : l.val.length = 10 := l.property
  unfold val10Nat
  have hget : ∀ j < 10,
      l'.val[j]! = if j = i then v else l.val[j]! := by
    intro j hj
    rw [hl', getElem!_pos _ j (by simp [hlen]; omega)]
    by_cases hji : j = i
    · subst hji; simp [List.getElem_set_self]
    · simp [hji, List.getElem_set_ne (Ne.symm hji), getElem!_pos l.val j (by rw [hlen]; omega)]
  simp only [hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega),
    hget 4 (by omega), hget 5 (by omega), hget 6 (by omega), hget 7 (by omega),
    hget 8 (by omega), hget 9 (by omega)]
  interval_cases i <;> simp [limb10Shift] <;> ring

private theorem step_carry_nat {S S' old new w c c' : Nat}
    (hset : S' + w * old = S + w * new)
    (hdiv : new + c' = old + c) :
    S' + w * c' = S + w * c := by
  have h1 : (S' + w * old) + w * c' = (S + w * new) + w * c' := congrArg (· + w * c') hset
  have h2 : w * new + w * c' = w * old + w * c := by rw [← Nat.mul_add, hdiv, Nat.mul_add]
  linarith

/-- Opaque alias for `2 ^ 448` so `scalar_tac` inside `step` does not emit `exponent 448` warnings. -/
private def pow448Nat : Nat := 2 ^ 448
private theorem pow448Nat_eq : pow448Nat = 2 ^ 448 := rfl

/-! ## Direct Aeneas proof of `fe8_to_limbs10` -/

/-- Inner carry-propagation loop of `fe8_to_limbs10` (used in passes 1 & 2). -/
private theorem fe8_to_limbs10_loop0_loop0_spec
    (a0 : Fe) (c0 : U64) (i0 : Usize)
    (hi0 : i0.val < 8)
    (hpre_lo : ∀ j < i0.val, a0.val[j]!.val < 2 ^ 56)
    (hpre_hi : ∀ j, i0.val ≤ j → j < 8 → a0.val[j]!.val ≤ 2 ^ 62)
    (hc0 : c0.val ≤ 2 ^ 7) :
    fe8_to_limbs10_loop0_loop0 a0 c0 i0 ⦃ res =>
      FeStrict res.1 ∧ res.2.val ≤ 2 ^ 7 ∧
      feNat res.1 + pow448Nat * res.2.val = feNat a0 + 2 ^ (56 * i0.val) * c0.val ∧
      ((∀ j, i0.val ≤ j → j < 8 →
          a0.val[j]!.val < (if j = 0 ∨ j = 4 then 2 ^ 56 + 2 ^ 8 else 2 ^ 56)) →
        c0.val ≤ 1 →
        res.2.val ≤ 1 ∧ (res.2.val = 1 → res.1.val[7]!.val = 0)) ⦄ := by
  unfold fe8_to_limbs10_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (_, _, i) => 8 - i.val)
    (inv := fun (a, c, i) =>
      i0.val ≤ i.val ∧ i.val ≤ 8 ∧
      (∀ j < i.val, a.val[j]!.val < 2 ^ 56) ∧
      (∀ j, i.val ≤ j → j < 8 → a.val[j]!.val = a0.val[j]!.val) ∧
      c.val ≤ 2 ^ 7 ∧
      feNat a + 2 ^ (56 * i.val) * c.val = feNat a0 + 2 ^ (56 * i0.val) * c0.val ∧
      ((∀ j, i0.val ≤ j → j < 8 →
          a0.val[j]!.val < (if j = 0 ∨ j = 4 then 2 ^ 56 + 2 ^ 8 else 2 ^ 56)) →
        c0.val ≤ 1 →
        c.val ≤ 1 ∧ (i.val = 8 → c.val = 1 → a.val[7]!.val = 0)))
  rotate_left 1
  · exact ⟨le_refl _, by omega, hpre_lo, fun _ _ _ => rfl, hc0, rfl, fun _ hc1 => ⟨hc1, fun h8 _ => by omega⟩⟩
  · rintro ⟨a, c, i⟩ ⟨hi_lo, hi, hlo, hhi, hc, hsum, htight⟩
    dsimp only at hi_lo hi hlo hhi hc hsum htight ⊢
    unfold fe8_to_limbs10_loop0_loop0.body
    by_cases hlt : i < 8#usize
    · simp only [hlt, ↓reduceIte]
      have hiv : i.val < 8 := by scalar_tac
      have hai_le : a.val[i.val]!.val ≤ 2 ^ 62 := by
        rw [hhi i.val (le_refl _) hiv]; exact hpre_hi i.val hi_lo hiv
      step as ⟨ai, hai⟩
      have hai_v : ai.val = a.val[i.val]!.val := by
        rw [hai, getElem!_pos a.val i.val (by rw [a.property]; exact hiv)]
      have hai_b : ai.val ≤ 2 ^ 62 := by omega
      step as ⟨v, hv⟩
      step as ⟨m56, hm56⟩
      step as ⟨lo, hlo_eq⟩
      have hlo_v : lo.val = v.val % 2 ^ 56 := by
        rw [hlo_eq]; exact and_mask_u64 v m56 56 hm56
      step as ⟨a1, ha1⟩
      have ha1_v : a1.val = a.val.set i.val lo := by rw [ha1, Std.Array.set_val_eq]
      step as ⟨c1, hc1⟩
      have hc1_v : c1.val = v.val / 2 ^ 56 := by
        rw [hc1, Nat.shiftRight_eq_div_pow]
      step as ⟨i1, hi1⟩
      refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_, by omega⟩
      · intro j hj
        have hlen : a.val.length = 8 := a.property
        rw [ha1_v, getElem!_pos _ j (by simp [hlen]; omega)]
        by_cases hji : j = i.val
        · subst hji; simp [hlo_v]; omega
        · rw [List.getElem_set_ne (Ne.symm hji), ← getElem!_pos a.val j (by rw [hlen]; omega)]
          exact hlo j (by omega)
      · intro j hj1 hj2
        have hlen : a.val.length = 8 := a.property
        rw [ha1_v, getElem!_pos _ j (by simp [hlen]; omega),
            List.getElem_set_ne (by omega), ← getElem!_pos a.val j (by rw [hlen]; omega)]
        exact hhi j (by omega) hj2
      · rw [hc1_v]; omega
      · have hset := feNat_set a a1 i.val hiv lo ha1_v
        have hpow : 2 ^ (56 * (i.val + 1)) = 2 ^ (56 * i.val) * 2 ^ 56 := by
          rw [mul_add, mul_one, pow_add]
        have hdiv : lo.val + 2 ^ 56 * c1.val = a.val[i.val]!.val + c.val := by
          rw [hlo_v, hc1_v, hv, hai_v]; omega
        rw [hi1, hpow, mul_assoc, step_carry_nat hset hdiv, hsum]
      · intro htb hc0_1
        have ⟨hc_1, _⟩ := htight htb hc0_1
        have hbi := htb i.val (by omega) hiv
        have hv_lt : v.val < (if i.val = 0 ∨ i.val = 4 then 2 ^ 56 + 2 ^ 8 + 1 else 2 ^ 56 + 1) := by
          rw [hv, hai_v, hhi i.val (le_refl _) hiv]
          split_ifs at hbi ⊢ <;> omega
        have hc1_le : c1.val ≤ 1 := by
          rw [hc1_v]; split_ifs at hv_lt <;> omega
        refine ⟨hc1_le, fun hi8 hc1_eq => ?_⟩
        have hi7 : i.val = 7 := by omega
        have hv_lt7 : v.val < 2 ^ 56 + 1 := by
          rw [hi7] at hv_lt; simpa using hv_lt
        have hv_eq : v.val = 2 ^ 56 := by rw [hc1_v] at hc1_eq; omega
        have hlen : a.val.length = 8 := a.property
        have h7 : (a.val.set i.val lo)[7]! = lo := by
          rw [← hi7, getElem!_pos _ i.val (by simp [hlen]; omega), List.getElem_set_self]
        rw [ha1_v, h7, hlo_v, hv_eq]
        norm_num
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hi8 : i.val = 8 := by scalar_tac
      refine ⟨fun j hj => by have := hlo j (by omega); omega, hc, ?_, ?_⟩
      · rw [pow448Nat_eq]; simpa [hi8] using hsum
      · intro htb hc0_1
        have ⟨hc1, h7⟩ := htight htb hc0_1
        exact ⟨hc1, h7 hi8⟩

/-- Outer 2-pass folded carry loop of `fe8_to_limbs10`. -/
private theorem fe8_to_limbs10_loop0_spec (fe : Fe) (hfe : FeBound (2 ^ 62) fe) :
    fe8_to_limbs10_loop0 fe 0#usize ⦃ a =>
      feVal a = feVal fe ∧ feNat a < pow448Nat ∧ FeBound (2 ^ 56) a ⦄ := by
  unfold fe8_to_limbs10_loop0
  apply loop.spec_decr_nat
    (measure := fun (_, pass) => 2 - pass.val)
    (inv := fun (a, pass) =>
      pass.val ≤ 2 ∧
      feVal a = feVal fe ∧
      FeBound (2 ^ 62) a ∧
      (pass.val = 1 → ∀ j < 8, a.val[j]!.val < (if j = 0 ∨ j = 4 then 2 ^ 56 + 2 ^ 8 else 2 ^ 56)) ∧
      (pass.val = 2 → feNat a < pow448Nat ∧ FeBound (2 ^ 56) a))
  rotate_left 1
  · exact ⟨by scalar_tac, rfl, hfe, fun h => by scalar_tac, fun h => by scalar_tac⟩
  · rintro ⟨a, pass⟩ ⟨hpass, hval, hbd, hp1, hp2⟩
    dsimp only at hpass hval hbd hp1 hp2 ⊢
    unfold fe8_to_limbs10_loop0.body
    by_cases hlt : pass < 2#usize
    · simp only [hlt, ↓reduceIte]
      have hpv : pass.val < 2 := by scalar_tac
      step with fe8_to_limbs10_loop0_loop0_spec a 0#u64 0#usize (by scalar_tac)
        (fun _ h => by scalar_tac) (fun j _ hj => hbd j hj) (by scalar_tac)
        as ⟨a1, c, ha1_strict, hc_le, hsum, htight⟩
      simp only [Nat.mul_zero, pow_zero, one_mul, add_zero] at hsum
      have ha1_0 : a1.val[0]!.val < 2 ^ 56 := by have := ha1_strict 0 (by omega); omega
      have ha1_4 : a1.val[4]!.val < 2 ^ 56 := by have := ha1_strict 4 (by omega); omega
      step as ⟨x0, hx0⟩
      have hx0_v : x0.val = a1.val[0]!.val := by
        rw [hx0, getElem!_pos a1.val 0 (by rw [a1.property]; scalar_tac)]
      have hx0_b : x0.val < 2 ^ 56 := by omega
      step as ⟨x0', hx0'⟩
      step as ⟨a2, ha2⟩
      have ha2_v : a2.val = a1.val.set 0 x0' := by rw [ha2, Std.Array.set_val_eq]; rfl
      step as ⟨x4, hx4⟩
      have hx4_v : x4.val = a1.val[4]!.val := by
        rw [hx4, ← getElem!_pos a2.val 4 (by rw [a2.property]; scalar_tac), ha2_v,
            getElem!_pos _ 4 (by simp [a1.property]),
            List.getElem_set_ne (by omega), ← getElem!_pos a1.val 4 (by rw [a1.property]; scalar_tac)]
      have hx4_b : x4.val < 2 ^ 56 := by omega
      step as ⟨x4', hx4'⟩
      step as ⟨a3, ha3⟩
      have ha3_v : a3.val = a2.val.set 4 x4' := by rw [ha3, Std.Array.set_val_eq]; rfl
      step as ⟨pass1, hpass1⟩
      have ha3_get : ∀ j < 8, a3.val[j]!.val =
          if j = 4 then a1.val[4]!.val + c.val
          else if j = 0 then a1.val[0]!.val + c.val
          else a1.val[j]!.val := by
        intro j hj
        have hlen1 : a1.val.length = 8 := a1.property
        have hlen2 : a2.val.length = 8 := a2.property
        rw [ha3_v, getElem!_pos _ j (by simp [hlen2]; omega)]
        by_cases hj4 : j = 4
        · subst hj4
          simp [List.getElem_set_self, hx4', hx4_v]
        · simp only [hj4, ↓reduceIte, List.getElem_set_ne (Ne.symm hj4)]
          rw [← getElem!_pos a2.val j (by omega), ha2_v, getElem!_pos _ j (by simp [hlen1]; omega)]
          by_cases hj0 : j = 0
          · subst hj0; simp [List.getElem_set_self, hx0', hx0_v]
          · simp [hj0, List.getElem_set_ne (Ne.symm hj0), getElem!_pos a1.val j (by omega)]
      have hfeNat_a3 : feNat a3 = feNat a1 + c.val + 2 ^ 224 * c.val := by
        unfold feNat
        simp only [ha3_get 0 (by omega), ha3_get 1 (by omega), ha3_get 2 (by omega),
          ha3_get 3 (by omega), ha3_get 4 (by omega), ha3_get 5 (by omega),
          ha3_get 6 (by omega), ha3_get 7 (by omega)]
        norm_num; ring
      have hval_a3 : feVal a3 = feVal fe := by
        rw [← hval]
        unfold feVal
        rw [hfeNat_a3]
        have hsum_z : (feNat a1 : ZMod p448) + ((2 ^ 448 : Nat) : ZMod p448) * (c.val : ZMod p448) =
            (feNat a : ZMod p448) := by
          rw [pow448Nat_eq] at hsum
          have := congrArg (fun n : Nat => (n : ZMod p448)) hsum
          simpa [Nat.cast_add, Nat.cast_mul] using this
        rw [← hsum_z, pow448_zmod]
        simp only [Nat.cast_add, Nat.cast_mul]
        ring
      refine ⟨by omega, hval_a3, ?_, ?_, ?_, by omega⟩
      · intro j hj
        rw [ha3_get j hj]
        have := ha1_strict j hj
        split_ifs <;> omega
      · intro hp1' j hj
        rw [ha3_get j hj]
        have := ha1_strict j hj
        split_ifs <;> omega
      · intro hp2'
        have hp1_eq : pass.val = 1 := by omega
        have ⟨hc1, h7_zero⟩ := htight (fun j _ hj => hp1 hp1_eq j hj) (by norm_num)
        have hbd56 : FeBound (2 ^ 56) a3 := by
          intro j hj
          rw [ha3_get j hj]
          have := ha1_strict j hj
          split_ifs <;> omega
        refine ⟨?_, hbd56⟩
        have h0 := ha1_strict 0 (by omega); have h1 := ha1_strict 1 (by omega)
        have h2 := ha1_strict 2 (by omega); have h3 := ha1_strict 3 (by omega)
        have h4 := ha1_strict 4 (by omega); have h5 := ha1_strict 5 (by omega)
        have h6 := ha1_strict 6 (by omega); have h7 := ha1_strict 7 (by omega)
        rw [pow448Nat_eq, hfeNat_a3]; unfold feNat
        by_cases hc0 : c.val = 0
        · rw [hc0]; omega
        · have hc_eq1 : c.val = 1 := by omega
          have h7z : a1.val[7]!.val = 0 := h7_zero hc_eq1
          rw [hc_eq1, h7z]; omega
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hp2_eq : pass.val = 2 := by scalar_tac
      exact ⟨hval, hp2 hp2_eq⟩

/-- Unfolded pass 3 of `fe8_to_limbs10`. -/
private theorem fe8_to_limbs10_loop1_spec (a0 : Fe) (hlt448 : feNat a0 < pow448Nat)
    (hbd : FeBound (2 ^ 56) a0) :
    fe8_to_limbs10_loop1 a0 0#u64 0#usize ⦃ a =>
      feNat a = feNat a0 ∧ FeStrict a ⦄ := by
  unfold fe8_to_limbs10_loop1
  apply loop.spec_decr_nat
    (measure := fun (_, _, i) => 8 - i.val)
    (inv := fun (a, c, i) =>
      i.val ≤ 8 ∧
      (∀ j < i.val, a.val[j]!.val < 2 ^ 56) ∧
      (∀ j, i.val ≤ j → j < 8 → a.val[j]!.val = a0.val[j]!.val) ∧
      c.val ≤ 1 ∧
      feNat a + 2 ^ (56 * i.val) * c.val = feNat a0)
  rotate_left 1
  · exact ⟨by scalar_tac, fun _ h => by scalar_tac, fun _ _ _ => rfl, by scalar_tac, by simp⟩
  · rintro ⟨a, c, i⟩ ⟨hi, hlo, hhi, hc, hsum⟩
    dsimp only at hi hlo hhi hc hsum ⊢
    unfold fe8_to_limbs10_loop1.body
    by_cases hlt : i < 8#usize
    · simp only [hlt, ↓reduceIte]
      have hiv : i.val < 8 := by scalar_tac
      have hai_le : a.val[i.val]!.val ≤ 2 ^ 56 := by
        rw [hhi i.val (le_refl _) hiv]; exact hbd i.val hiv
      step as ⟨ai, hai⟩
      have hai_v : ai.val = a.val[i.val]!.val := by
        rw [hai, getElem!_pos a.val i.val (by rw [a.property]; exact hiv)]
      have hai_b : ai.val ≤ 2 ^ 62 := by omega
      step as ⟨v, hv⟩
      step as ⟨m56, hm56⟩
      step as ⟨lo, hlo_eq⟩
      have hlo_v : lo.val = v.val % 2 ^ 56 := by
        rw [hlo_eq]; exact and_mask_u64 v m56 56 hm56
      step as ⟨a1, ha1⟩
      have ha1_v : a1.val = a.val.set i.val lo := by rw [ha1, Std.Array.set_val_eq]
      step as ⟨c1, hc1⟩
      have hc1_v : c1.val = v.val / 2 ^ 56 := by
        rw [hc1, Nat.shiftRight_eq_div_pow]
      step as ⟨i1, hi1⟩
      refine ⟨by omega, ?_, ?_, ?_, ?_, by omega⟩
      · intro j hj
        have hlen : a.val.length = 8 := a.property
        rw [ha1_v, getElem!_pos _ j (by simp [hlen]; omega)]
        by_cases hji : j = i.val
        · subst hji; simp [hlo_v]; omega
        · rw [List.getElem_set_ne (Ne.symm hji), ← getElem!_pos a.val j (by rw [hlen]; omega)]
          exact hlo j (by omega)
      · intro j hj1 hj2
        have hlen : a.val.length = 8 := a.property
        rw [ha1_v, getElem!_pos _ j (by simp [hlen]; omega),
            List.getElem_set_ne (by omega), ← getElem!_pos a.val j (by rw [hlen]; omega)]
        exact hhi j (by omega) hj2
      · rw [hc1_v]; omega
      · have hset := feNat_set a a1 i.val hiv lo ha1_v
        have hpow : 2 ^ (56 * (i.val + 1)) = 2 ^ (56 * i.val) * 2 ^ 56 := by
          rw [mul_add, mul_one, pow_add]
        have hdiv : lo.val + 2 ^ 56 * c1.val = a.val[i.val]!.val + c.val := by
          rw [hlo_v, hc1_v, hv, hai_v]; omega
        rw [hi1, hpow, mul_assoc, step_carry_nat hset hdiv, hsum]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hi8 : i.val = 8 := by scalar_tac
      rw [hi8] at hsum
      rw [pow448Nat_eq] at hlt448
      have hc0 : c.val = 0 := by omega
      rw [hc0, mul_zero, add_zero] at hsum
      exact ⟨hsum, fun j hj => by have := hlo j (by omega); omega⟩

/-- Bit-slicing 4 strict 56-bit limbs (224 bits) into 5 strict `(45,45,45,45,44)` limbs
    preserves exact integer value. -/
private theorem slice4_to_5_nat (a0 a1 a2 a3 : Nat)
    (h0 : a0 < 2 ^ 56) (h1 : a1 < 2 ^ 56) (h2 : a2 < 2 ^ 56) (_h3 : a3 < 2 ^ 56) :
    (a0 % 2 ^ 45) +
    2 ^ 45 * ((a0 / 2 ^ 45 + (a1 * 2 ^ 11) % 2 ^ 64) % 2 ^ 45) +
    2 ^ 90 * ((a1 / 2 ^ 34 + (a2 * 2 ^ 22) % 2 ^ 64) % 2 ^ 45) +
    2 ^ 135 * ((a2 / 2 ^ 23 + (a3 * 2 ^ 33) % 2 ^ 64) % 2 ^ 45) +
    2 ^ 180 * (a3 / 2 ^ 12) =
    a0 + 2 ^ 56 * a1 + 2 ^ 112 * a2 + 2 ^ 168 * a3 := by
  have hm1 : (a0 / 2 ^ 45 + (a1 * 2 ^ 11) % 2 ^ 64) % 2 ^ 45 =
      a0 / 2 ^ 45 + 2 ^ 11 * (a1 % 2 ^ 34) := by
    have : (a1 * 2 ^ 11) % 2 ^ 64 = (a1 % 2 ^ 53) * 2 ^ 11 := by omega
    omega
  have hm2 : (a1 / 2 ^ 34 + (a2 * 2 ^ 22) % 2 ^ 64) % 2 ^ 45 =
      a1 / 2 ^ 34 + 2 ^ 22 * (a2 % 2 ^ 23) := by
    omega
  have hm3 : (a2 / 2 ^ 23 + (a3 * 2 ^ 33) % 2 ^ 64) % 2 ^ 45 =
      a2 / 2 ^ 23 + 2 ^ 33 * (a3 % 2 ^ 12) := by
    omega
  rw [hm1, hm2, hm3]
  omega

/-- Direct Aeneas proof of `low::x86_64::curve448_ifma::fe8_to_limbs10`. -/
@[step]
theorem fe8_to_limbs10_spec (fe : Fe) (hfe : FeBound (2 ^ 62) fe) :
    fe8_to_limbs10 fe ⦃ out => val10 out = feVal fe ∧ Limbs10Strict out ⦄ := by
  unfold fe8_to_limbs10
  step with fe8_to_limbs10_loop0_spec fe hfe as ⟨a, ha_val, ha_lt, ha_bd⟩
  step with fe8_to_limbs10_loop1_spec a ha_lt ha_bd as ⟨a1, ha1_nat, ha1_strict⟩
  clear ha_lt ha_bd
  have h0 : a1.val[0]!.val < 2 ^ 56 := by have := ha1_strict 0 (by omega); omega
  have h1 : a1.val[1]!.val < 2 ^ 56 := by have := ha1_strict 1 (by omega); omega
  have h2 : a1.val[2]!.val < 2 ^ 56 := by have := ha1_strict 2 (by omega); omega
  have h3 : a1.val[3]!.val < 2 ^ 56 := by have := ha1_strict 3 (by omega); omega
  have h4 : a1.val[4]!.val < 2 ^ 56 := by have := ha1_strict 4 (by omega); omega
  have h5 : a1.val[5]!.val < 2 ^ 56 := by have := ha1_strict 5 (by omega); omega
  have h6 : a1.val[6]!.val < 2 ^ 56 := by have := ha1_strict 6 (by omega); omega
  have h7 : a1.val[7]!.val < 2 ^ 56 := by have := ha1_strict 7 (by omega); omega
  have hlen : a1.val.length = 8 := a1.property
  step as ⟨i, hi⟩; step as ⟨m45, hm45⟩; step as ⟨r0, hr0⟩
  step as ⟨i3, hi3⟩; step as ⟨i4, hi4⟩; step as ⟨i5, hi5⟩; step as ⟨i6, hi6⟩; step as ⟨r1, hr1⟩
  step as ⟨i8, hi8⟩; step as ⟨i9, hi9⟩; step as ⟨i10, hi10⟩; step as ⟨i11, hi11⟩; step as ⟨r2, hr2⟩
  step as ⟨i13, hi13⟩; step as ⟨i14, hi14⟩; step as ⟨i15, hi15⟩; step as ⟨i16, hi16⟩; step as ⟨r3, hr3⟩
  step as ⟨r4, hr4⟩
  step as ⟨i19, hi19⟩; step as ⟨r5, hr5⟩
  step as ⟨i21, hi21⟩; step as ⟨i22, hi22⟩; step as ⟨i23, hi23⟩; step as ⟨i24, hi24⟩; step as ⟨r6, hr6⟩
  step as ⟨i26, hi26⟩; step as ⟨i27, hi27⟩; step as ⟨i28, hi28⟩; step as ⟨i29, hi29⟩; step as ⟨r7, hr7⟩
  step as ⟨i31, hi31⟩; step as ⟨i32, hi32⟩; step as ⟨i33, hi33⟩; step as ⟨i34, hi34⟩; step as ⟨r8, hr8⟩
  step as ⟨r9, hr9⟩
  have hsz : U64.size = 2 ^ 64 := by scalar_tac
  have ha_get : ∀ k (hk : k < 8), a1.val[k] = a1.val[k]! := fun k hk =>
    (getElem!_pos a1.val k (by omega)).symm
  rw [ha_get 0 (by omega)] at hi; rw [ha_get 1 (by omega)] at hi4
  rw [ha_get 2 (by omega)] at hi9; rw [ha_get 3 (by omega)] at hi14
  rw [ha_get 4 (by omega)] at hi19; rw [ha_get 5 (by omega)] at hi22
  rw [ha_get 6 (by omega)] at hi27; rw [ha_get 7 (by omega)] at hi32
  have hv_r0 : r0.val = a1.val[0]!.val % 2 ^ 45 := by
    rw [hr0, and_mask_u64 _ _ 45 hm45, hi]
  have hv_i3 : i3.val = a1.val[0]!.val / 2 ^ 45 := by
    rw [hi3, hi, Nat.shiftRight_eq_div_pow]
  have hv_i5 : i5.val = (a1.val[1]!.val * 2 ^ 11) % 2 ^ 64 := by
    rw [hi5, hi4, Nat.shiftLeft_eq, hsz]
  have hv_i6 : i6.val = i3.val + i5.val := by
    rw [hi6]; exact or_disjoint_u64 i3 i5 11 (by rw [hv_i3]; omega) (by rw [hv_i5]; omega)
  have hv_r1 : r1.val = (a1.val[0]!.val / 2 ^ 45 + (a1.val[1]!.val * 2 ^ 11) % 2 ^ 64) % 2 ^ 45 := by
    rw [hr1, and_mask_u64 _ _ 45 hm45, hv_i6, hv_i3, hv_i5]
  have hv_i8 : i8.val = a1.val[1]!.val / 2 ^ 34 := by
    rw [hi8, hi4, Nat.shiftRight_eq_div_pow]
  have hv_i10 : i10.val = (a1.val[2]!.val * 2 ^ 22) % 2 ^ 64 := by
    rw [hi10, hi9, Nat.shiftLeft_eq, hsz]
  have hv_i11 : i11.val = i8.val + i10.val := by
    rw [hi11]; exact or_disjoint_u64 i8 i10 22 (by rw [hv_i8]; omega) (by rw [hv_i10]; omega)
  have hv_r2 : r2.val = (a1.val[1]!.val / 2 ^ 34 + (a1.val[2]!.val * 2 ^ 22) % 2 ^ 64) % 2 ^ 45 := by
    rw [hr2, and_mask_u64 _ _ 45 hm45, hv_i11, hv_i8, hv_i10]
  have hv_i13 : i13.val = a1.val[2]!.val / 2 ^ 23 := by
    rw [hi13, hi9, Nat.shiftRight_eq_div_pow]
  have hv_i15 : i15.val = (a1.val[3]!.val * 2 ^ 33) % 2 ^ 64 := by
    rw [hi15, hi14, Nat.shiftLeft_eq, hsz]
  have hv_i16 : i16.val = i13.val + i15.val := by
    rw [hi16]; exact or_disjoint_u64 i13 i15 33 (by rw [hv_i13]; omega) (by rw [hv_i15]; omega)
  have hv_r3 : r3.val = (a1.val[2]!.val / 2 ^ 23 + (a1.val[3]!.val * 2 ^ 33) % 2 ^ 64) % 2 ^ 45 := by
    rw [hr3, and_mask_u64 _ _ 45 hm45, hv_i16, hv_i13, hv_i15]
  have hv_r4 : r4.val = a1.val[3]!.val / 2 ^ 12 := by
    rw [hr4, hi14, Nat.shiftRight_eq_div_pow]
  have hv_r5 : r5.val = a1.val[4]!.val % 2 ^ 45 := by
    rw [hr5, and_mask_u64 _ _ 45 hm45, hi19]
  have hv_i21 : i21.val = a1.val[4]!.val / 2 ^ 45 := by
    rw [hi21, hi19, Nat.shiftRight_eq_div_pow]
  have hv_i23 : i23.val = (a1.val[5]!.val * 2 ^ 11) % 2 ^ 64 := by
    rw [hi23, hi22, Nat.shiftLeft_eq, hsz]
  have hv_i24 : i24.val = i21.val + i23.val := by
    rw [hi24]; exact or_disjoint_u64 i21 i23 11 (by rw [hv_i21]; omega) (by rw [hv_i23]; omega)
  have hv_r6 : r6.val = (a1.val[4]!.val / 2 ^ 45 + (a1.val[5]!.val * 2 ^ 11) % 2 ^ 64) % 2 ^ 45 := by
    rw [hr6, and_mask_u64 _ _ 45 hm45, hv_i24, hv_i21, hv_i23]
  have hv_i26 : i26.val = a1.val[5]!.val / 2 ^ 34 := by
    rw [hi26, hi22, Nat.shiftRight_eq_div_pow]
  have hv_i28 : i28.val = (a1.val[6]!.val * 2 ^ 22) % 2 ^ 64 := by
    rw [hi28, hi27, Nat.shiftLeft_eq, hsz]
  have hv_i29 : i29.val = i26.val + i28.val := by
    rw [hi29]; exact or_disjoint_u64 i26 i28 22 (by rw [hv_i26]; omega) (by rw [hv_i28]; omega)
  have hv_r7 : r7.val = (a1.val[5]!.val / 2 ^ 34 + (a1.val[6]!.val * 2 ^ 22) % 2 ^ 64) % 2 ^ 45 := by
    rw [hr7, and_mask_u64 _ _ 45 hm45, hv_i29, hv_i26, hv_i28]
  have hv_i31 : i31.val = a1.val[6]!.val / 2 ^ 23 := by
    rw [hi31, hi27, Nat.shiftRight_eq_div_pow]
  have hv_i33 : i33.val = (a1.val[7]!.val * 2 ^ 33) % 2 ^ 64 := by
    rw [hi33, hi32, Nat.shiftLeft_eq, hsz]
  have hv_i34 : i34.val = i31.val + i33.val := by
    rw [hi34]; exact or_disjoint_u64 i31 i33 33 (by rw [hv_i31]; omega) (by rw [hv_i33]; omega)
  have hv_r8 : r8.val = (a1.val[6]!.val / 2 ^ 23 + (a1.val[7]!.val * 2 ^ 33) % 2 ^ 64) % 2 ^ 45 := by
    rw [hr8, and_mask_u64 _ _ 45 hm45, hv_i34, hv_i31, hv_i33]
  have hv_r9 : r9.val = a1.val[7]!.val / 2 ^ 12 := by
    rw [hr9, hi32, Nat.shiftRight_eq_div_pow]
  refine ⟨?_, ?_⟩
  · rw [← ha_val]; unfold val10 feVal
    rw [← ha1_nat, val10Nat_make10, hv_r0, hv_r1, hv_r2, hv_r3, hv_r4,
        hv_r5, hv_r6, hv_r7, hv_r8, hv_r9]
    have hlo_half := slice4_to_5_nat _ _ _ _ h0 h1 h2 h3
    have hhi_half := slice4_to_5_nat _ _ _ _ h4 h5 h6 h7
    congr 1; unfold feNat
    linarith [hlo_half, hhi_half]
  · intro idx hidx
    interval_cases idx <;> simp [Std.Array.make, limb10Width] <;> omega

/-! ## Direct Aeneas proof of `limbs10_to_fe8` -/

/-- Low-half carry propagation loop (`i = 0..5`) of `limbs10_to_fe8`. -/
private theorem limbs10_lo_pass_spec
    (l0 : Array U64 10#usize) (c0 : U64) (i0 : Usize)
    (hi0 : i0.val ≤ 5)
    (hpre_lo : ∀ j < i0.val, l0.val[j]!.val < 2 ^ limb10Width j)
    (hpre_hi : ∀ j, i0.val ≤ j → j < 5 → l0.val[j]!.val ≤ 2 ^ 62)
    (hc0 : c0.val ≤ 2 ^ 19) :
    limbs10_to_fe8_loop0_loop0 l0 c0 i0 ⦃ res =>
      (∀ j < 5, res.1.val[j]!.val < 2 ^ limb10Width j) ∧
      (∀ j, 5 ≤ j → j < 10 → res.1.val[j]!.val = l0.val[j]!.val) ∧
      res.2.val ≤ 2 ^ 19 ∧
      val10Nat res.1 + 2 ^ 224 * res.2.val = val10Nat l0 + 2 ^ limb10Shift i0.val * c0.val ∧
      ((∀ j < 5, l0.val[j]!.val < (if j = 0 then 2 ^ 45 + 2 ^ 20 else 2 ^ limb10Width j)) →
        c0.val ≤ 1 → res.2.val ≤ 1) ⦄ := by
  unfold limbs10_to_fe8_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (_, _, i) => 5 - i.val)
    (inv := fun (l, c, i) =>
      i0.val ≤ i.val ∧ i.val ≤ 5 ∧
      (∀ j < i.val, l.val[j]!.val < 2 ^ limb10Width j) ∧
      (∀ j, i.val ≤ j → j < 10 → l.val[j]!.val = l0.val[j]!.val) ∧
      c.val ≤ 2 ^ 19 ∧
      val10Nat l + 2 ^ limb10Shift i.val * c.val = val10Nat l0 + 2 ^ limb10Shift i0.val * c0.val ∧
      ((∀ j < 5, l0.val[j]!.val < (if j = 0 then 2 ^ 45 + 2 ^ 20 else 2 ^ limb10Width j)) →
        c0.val ≤ 1 → c.val ≤ 1))
  rotate_left 1
  · exact ⟨le_refl _, hi0, hpre_lo, fun _ _ _ => rfl, hc0, rfl, fun _ hc1 => hc1⟩
  · rintro ⟨l, c, i⟩ ⟨hi_lo, hi, hlo, hhi, hc, hsum, htight⟩
    dsimp only at hi_lo hi hlo hhi hc hsum htight ⊢
    unfold limbs10_to_fe8_loop0_loop0.body
    by_cases hlt : i < 5#usize
    · simp only [hlt, ↓reduceIte]
      have hiv : i.val < 5 := by scalar_tac
      have hli_le : l.val[i.val]!.val ≤ 2 ^ 62 := by
        rw [hhi i.val (le_refl _) (by omega)]; exact hpre_hi i.val hi_lo hiv
      step as ⟨li, hli⟩
      have hli_v : li.val = l.val[i.val]!.val := by
        rw [hli, getElem!_pos l.val i.val (by rw [l.property]; scalar_tac)]
      have hli_b : li.val ≤ 2 ^ 62 := by omega
      step as ⟨v, hv⟩
      have hbranch :
          (if i = 4#usize then do let i2 ← MASK44; ok (i2, 44#i32)
           else do let i2 ← MASK45; ok (i2, 45#i32))
          ⦃ p => p.1.val = 2 ^ limb10Width i.val - 1 ∧ p.2.val = (limb10Width i.val : Int) ⦄ := by
        by_cases h4 : i = 4#usize
        · subst h4; simp only [↓reduceIte]; step as ⟨m44, hm44⟩
          simp [limb10Width, hm44]
        · have hne4 : i.val ≠ 4 := fun h => h4 (UScalar.eq_of_val_eq h)
          simp only [h4, ↓reduceIte]; step as ⟨m45, hm45⟩
          simp [limb10Width, hne4, show i.val ≠ 9 by omega, hm45]
      step with hbranch as ⟨m, sh, hm_val, hsh_val⟩
      step as ⟨lo, hlo_eq⟩
      have hlo_v : lo.val = v.val % 2 ^ limb10Width i.val := by
        rw [hlo_eq]; exact and_mask_u64 v m (limb10Width i.val) hm_val
      step as ⟨l1, hl1⟩
      have hl1_v : l1.val = l.val.set i.val lo := by rw [hl1, Std.Array.set_val_eq]
      have hsh_nonneg : 0 ≤ sh.val := by rw [hsh_val]; positivity
      have hsh_lt : sh.val < 64 := by rw [hsh_val]; unfold limb10Width; split_ifs <;> omega
      step as ⟨c1_r, hc1_v0⟩
      have hc1_v : c1_r.val = v.val / 2 ^ limb10Width i.val := by
        rw [hc1_v0, Nat.shiftRight_eq_div_pow, hsh_val]; simp
      step as ⟨i1, hi1⟩
      have hstep_shift := limb10Shift_succ i.val (by omega)
      have hc1_le : c1_r.val ≤ 2 ^ 19 := by
        rw [hc1_v]; unfold limb10Width; split_ifs <;> omega
      refine ⟨by omega, by omega, ?_, ?_, hc1_le, ?_, ?_, by omega⟩
      · intro j hj
        have hlen : l.val.length = 10 := l.property
        rw [hl1_v, getElem!_pos _ j (by simp [hlen]; omega)]
        by_cases hji : j = i.val
        · subst hji; simp [hlo_v]
          unfold limb10Width; split_ifs <;> omega
        · rw [List.getElem_set_ne (Ne.symm hji), ← getElem!_pos l.val j (by rw [hlen]; omega)]
          exact hlo j (by omega)
      · intro j hj1 hj2
        have hlen : l.val.length = 10 := l.property
        rw [hl1_v, getElem!_pos _ j (by simp [hlen]; omega),
            List.getElem_set_ne (by omega), ← getElem!_pos l.val j (by rw [hlen]; omega)]
        exact hhi j (by omega) hj2
      · have hset := val10Nat_set l l1 i.val (by omega) lo hl1_v
        have hdiv : lo.val + 2 ^ limb10Width i.val * c1_r.val = l.val[i.val]!.val + c.val := by
          rw [hlo_v, hc1_v, Nat.mod_add_div, hv, hli_v]
        rw [hi1, hstep_shift, pow_add, mul_assoc, step_carry_nat hset hdiv, hsum]
      · intro htb hc0_1
        have hc_1 := htight htb hc0_1
        have hbi := htb i.val hiv
        rw [hc1_v, hv, hli_v, hhi i.val (le_refl _) (by omega)]
        unfold limb10Width at hbi ⊢
        split_ifs at hbi ⊢ <;> omega
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hi5 : i.val = 5 := by scalar_tac
      refine ⟨fun j hj => hlo j (by omega), fun j hj1 hj2 => hhi j (by omega) hj2, hc, ?_, htight⟩
      simpa [hi5, limb10Shift] using hsum

/-- High-half carry propagation loop (`i = 5..10`) of `limbs10_to_fe8`. -/
private theorem limbs10_hi_pass_spec
    (l0 : Array U64 10#usize) (c0 : U64) (i0 : Usize)
    (hi0_lo : 5 ≤ i0.val) (hi0_hi : i0.val < 10)
    (hpre_lo : ∀ j < i0.val, l0.val[j]!.val < 2 ^ limb10Width j)
    (hpre_hi : ∀ j, i0.val ≤ j → j < 10 → l0.val[j]!.val ≤ 2 ^ 62)
    (hc0 : c0.val ≤ 2 ^ 19) :
    limbs10_to_fe8_loop0_loop1 l0 c0 i0 ⦃ res =>
      Limbs10Strict res.1 ∧ res.2.val ≤ 2 ^ 19 ∧
      val10Nat res.1 + pow448Nat * res.2.val = val10Nat l0 + 2 ^ limb10Shift i0.val * c0.val ∧
      ((∀ j, 5 ≤ j → j < 10 →
          l0.val[j]!.val < (if j = 5 then 2 ^ 45 + 2 ^ 20 else 2 ^ limb10Width j)) →
        c0.val ≤ 1 →
        res.2.val ≤ 1 ∧ (res.2.val = 1 → res.1.val[9]!.val = 0)) ⦄ := by
  unfold limbs10_to_fe8_loop0_loop1
  apply loop.spec_decr_nat
    (measure := fun (_, _, i) => 10 - i.val)
    (inv := fun (l, c, i) =>
      i0.val ≤ i.val ∧ 5 ≤ i.val ∧ i.val ≤ 10 ∧
      (∀ j < i.val, l.val[j]!.val < 2 ^ limb10Width j) ∧
      (∀ j, i.val ≤ j → j < 10 → l.val[j]!.val = l0.val[j]!.val) ∧
      c.val ≤ 2 ^ 19 ∧
      val10Nat l + 2 ^ limb10Shift i.val * c.val = val10Nat l0 + 2 ^ limb10Shift i0.val * c0.val ∧
      ((∀ j, 5 ≤ j → j < 10 →
          l0.val[j]!.val < (if j = 5 then 2 ^ 45 + 2 ^ 20 else 2 ^ limb10Width j)) →
        c0.val ≤ 1 →
        c.val ≤ 1 ∧ (i.val = 10 → c.val = 1 → l.val[9]!.val = 0)))
  rotate_left 1
  · exact ⟨le_refl _, hi0_lo, by omega, hpre_lo, fun _ _ _ => rfl, hc0, rfl, fun _ hc1 => ⟨hc1, fun h10 _ => by omega⟩⟩
  · rintro ⟨l, c, i⟩ ⟨hi0_i, hi_lo, hi_hi, hlo, hhi, hc, hsum, htight⟩
    dsimp only at hi0_i hi_lo hi_hi hlo hhi hc hsum htight ⊢
    unfold limbs10_to_fe8_loop0_loop1.body
    by_cases hlt : i < 10#usize
    · simp only [hlt, ↓reduceIte]
      have hiv : i.val < 10 := by scalar_tac
      have hli_le : l.val[i.val]!.val ≤ 2 ^ 62 := by
        rw [hhi i.val (le_refl _) hiv]; exact hpre_hi i.val hi0_i hiv
      step as ⟨li, hli⟩
      have hli_v : li.val = l.val[i.val]!.val := by
        rw [hli, getElem!_pos l.val i.val (by rw [l.property]; exact hiv)]
      have hli_b : li.val ≤ 2 ^ 62 := by omega
      step as ⟨v, hv⟩
      have hbranch :
          (if i = 9#usize then do let i2 ← MASK44; ok (i2, 44#i32)
           else do let i2 ← MASK45; ok (i2, 45#i32))
          ⦃ p => p.1.val = 2 ^ limb10Width i.val - 1 ∧ p.2.val = (limb10Width i.val : Int) ⦄ := by
        by_cases h9 : i = 9#usize
        · subst h9; simp only [↓reduceIte]; step as ⟨m44, hm44⟩
          simp [limb10Width, hm44]
        · have hne9 : i.val ≠ 9 := fun h => h9 (UScalar.eq_of_val_eq h)
          have hne4 : i.val ≠ 4 := by omega
          simp only [h9, ↓reduceIte]; step as ⟨m45, hm45⟩
          simp [limb10Width, hne4, hne9, hm45]
      step with hbranch as ⟨m, sh, hm_val, hsh_val⟩
      step as ⟨lo, hlo_eq⟩
      have hlo_v : lo.val = v.val % 2 ^ limb10Width i.val := by
        rw [hlo_eq]; exact and_mask_u64 v m (limb10Width i.val) hm_val
      step as ⟨l1, hl1⟩
      have hl1_v : l1.val = l.val.set i.val lo := by rw [hl1, Std.Array.set_val_eq]
      have hsh_nonneg : 0 ≤ sh.val := by rw [hsh_val]; positivity
      have hsh_lt : sh.val < 64 := by rw [hsh_val]; unfold limb10Width; split_ifs <;> omega
      step as ⟨c1_r, hc1_v0⟩
      have hc1_v : c1_r.val = v.val / 2 ^ limb10Width i.val := by
        rw [hc1_v0, Nat.shiftRight_eq_div_pow, hsh_val]; simp
      step as ⟨i1, hi1⟩
      have hstep_shift := limb10Shift_succ i.val (by omega)
      have hc1_le : c1_r.val ≤ 2 ^ 19 := by
        rw [hc1_v]; unfold limb10Width; split_ifs <;> omega
      refine ⟨by omega, by omega, by omega, ?_, ?_, hc1_le, ?_, ?_, by omega⟩
      · intro j hj
        have hlen : l.val.length = 10 := l.property
        rw [hl1_v, getElem!_pos _ j (by simp [hlen]; omega)]
        by_cases hji : j = i.val
        · subst hji; simp [hlo_v]
          unfold limb10Width; split_ifs <;> omega
        · rw [List.getElem_set_ne (Ne.symm hji), ← getElem!_pos l.val j (by rw [hlen]; omega)]
          exact hlo j (by omega)
      · intro j hj1 hj2
        have hlen : l.val.length = 10 := l.property
        rw [hl1_v, getElem!_pos _ j (by simp [hlen]; omega),
            List.getElem_set_ne (by omega), ← getElem!_pos l.val j (by rw [hlen]; omega)]
        exact hhi j (by omega) hj2
      · have hset := val10Nat_set l l1 i.val hiv lo hl1_v
        have hdiv : lo.val + 2 ^ limb10Width i.val * c1_r.val = l.val[i.val]!.val + c.val := by
          rw [hlo_v, hc1_v, Nat.mod_add_div, hv, hli_v]
        rw [hi1, hstep_shift, pow_add, mul_assoc, step_carry_nat hset hdiv, hsum]
      · intro htb hc0_1
        have ⟨hc_1, _⟩ := htight htb hc0_1
        have hbi := htb i.val hi_lo hiv
        have hc1_le1 : c1_r.val ≤ 1 := by
          rw [hc1_v, hv, hli_v, hhi i.val (le_refl _) hiv]
          unfold limb10Width at hbi ⊢
          split_ifs at hbi ⊢ <;> omega
        refine ⟨hc1_le1, fun hi10 hc1_eq => ?_⟩
        have hi9 : i.val = 9 := by omega
        have hv_lt9 : v.val < 2 ^ 44 + 1 := by
          rw [hv, hli_v, hhi i.val (le_refl _) hiv, hi9]
          have h9 : l0.val[9]!.val < 2 ^ 44 := by simpa [limb10Width] using htb 9 (by omega) (by omega)
          omega
        have hv_eq : v.val = 2 ^ 44 := by
          rw [hc1_v, hi9] at hc1_eq; unfold limb10Width at hc1_eq; simp at hc1_eq; omega
        have hlen : l.val.length = 10 := l.property
        have h9 : (l.val.set i.val lo)[9]! = lo := by
          rw [← hi9, getElem!_pos _ i.val (by simp [hlen]; omega), List.getElem_set_self]
        rw [hl1_v, h9, hlo_v, hi9, hv_eq]
        unfold limb10Width; norm_num
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hi10 : i.val = 10 := by scalar_tac
      refine ⟨fun j hj => by have := hlo j (by omega); omega, hc, ?_, ?_⟩
      · rw [pow448Nat_eq]; simpa [hi10, limb10Shift] using hsum
      · intro htb hc0_1
        have ⟨hc1, h9⟩ := htight htb hc0_1
        exact ⟨hc1, h9 hi10⟩

/-- Outer 2-pass folded carry loop of `limbs10_to_fe8`. -/
private theorem limbs10_to_fe8_loop0_spec (l : Array U64 10#usize)
    (hl : ∀ i < 10, l.val[i]!.val ≤ 2 ^ 62) :
    limbs10_to_fe8_loop0 l 0#usize ⦃ l1 =>
      val10 l1 = val10 l ∧ val10Nat l1 < pow448Nat ∧
      (∀ i < 10, l1.val[i]!.val ≤ 2 ^ limb10Width i) ⦄ := by
  unfold limbs10_to_fe8_loop0
  apply loop.spec_decr_nat
    (measure := fun (_, pass) => 2 - pass.val)
    (inv := fun (a, pass) =>
      pass.val ≤ 2 ∧
      val10 a = val10 l ∧
      (∀ j < 10, a.val[j]!.val ≤ 2 ^ 62) ∧
      (pass.val = 1 → ∀ j < 10, a.val[j]!.val <
        (if j = 0 ∨ j = 5 then 2 ^ 45 + 2 ^ 20 else 2 ^ limb10Width j)) ∧
      (pass.val = 2 → val10Nat a < pow448Nat ∧ ∀ j < 10, a.val[j]!.val ≤ 2 ^ limb10Width j))
  rotate_left 1
  · exact ⟨by scalar_tac, rfl, hl, fun h => by scalar_tac, fun h => by scalar_tac⟩
  · rintro ⟨a, pass⟩ ⟨hpass, hval, hbd, hp1, hp2⟩
    dsimp only at hpass hval hbd hp1 hp2 ⊢
    unfold limbs10_to_fe8_loop0.body
    by_cases hlt : pass < 2#usize
    · simp only [hlt, ↓reduceIte]
      have hpv : pass.val < 2 := by scalar_tac
      step with limbs10_lo_pass_spec a 0#u64 0#usize (by scalar_tac)
        (fun _ h => by scalar_tac) (fun j _ hj => hbd j (by omega)) (by scalar_tac)
        as ⟨l1, c, hl1_lo, hl1_hi, hc_le, hsum1, htight1⟩
      simp only [limb10Shift, pow_zero, one_mul, add_zero] at hsum1
      step with limbs10_hi_pass_spec l1 c 5#usize (by scalar_tac) (by scalar_tac)
        hl1_lo (fun j hj1 hj2 => by rw [hl1_hi j hj1 hj2]; exact hbd j hj2) hc_le
        as ⟨l2, c2, hl2_strict, hc2_le, hsum2, htight2⟩
      simp only [limb10Shift] at hsum2
      have hsum12 : val10Nat l2 + pow448Nat * c2.val = val10Nat a := by
        rw [hsum2, hsum1]
      have hl2_0 : l2.val[0]!.val < 2 ^ 45 := by simpa [limb10Width] using hl2_strict 0 (by omega)
      have hl2_5 : l2.val[5]!.val < 2 ^ 45 := by simpa [limb10Width] using hl2_strict 5 (by omega)
      step as ⟨x0, hx0⟩
      have hx0_v : x0.val = l2.val[0]!.val := by
        rw [hx0, getElem!_pos l2.val 0 (by rw [l2.property]; scalar_tac)]
      have hx0_b : x0.val < 2 ^ 45 := by omega
      step as ⟨x0', hx0'⟩
      step as ⟨l3, hl3⟩
      have hl3_v : l3.val = l2.val.set 0 x0' := by rw [hl3, Std.Array.set_val_eq]; rfl
      step as ⟨x5, hx5⟩
      have hx5_v : x5.val = l2.val[5]!.val := by
        rw [hx5, ← getElem!_pos l3.val 5 (by rw [l3.property]; scalar_tac), hl3_v,
            getElem!_pos _ 5 (by simp [l2.property]),
            List.getElem_set_ne (by omega), ← getElem!_pos l2.val 5 (by rw [l2.property]; scalar_tac)]
      have hx5_b : x5.val < 2 ^ 45 := by omega
      step as ⟨x5', hx5'⟩
      step as ⟨l4, hl4⟩
      have hl4_v : l4.val = l3.val.set 5 x5' := by rw [hl4, Std.Array.set_val_eq]; rfl
      step as ⟨pass1, hpass1⟩
      have hl4_get : ∀ j < 10, l4.val[j]!.val =
          if j = 5 then l2.val[5]!.val + c2.val
          else if j = 0 then l2.val[0]!.val + c2.val
          else l2.val[j]!.val := by
        intro j hj
        have hlen2 : l2.val.length = 10 := l2.property
        have hlen3 : l3.val.length = 10 := l3.property
        rw [hl4_v, getElem!_pos _ j (by simp [hlen3]; omega)]
        by_cases hj5 : j = 5
        · subst hj5; simp [List.getElem_set_self, hx5', hx5_v]
        · simp only [hj5, ↓reduceIte, List.getElem_set_ne (Ne.symm hj5)]
          rw [← getElem!_pos l3.val j (by omega), hl3_v, getElem!_pos _ j (by simp [hlen2]; omega)]
          by_cases hj0 : j = 0
          · subst hj0; simp [List.getElem_set_self, hx0', hx0_v]
          · simp [hj0, List.getElem_set_ne (Ne.symm hj0), getElem!_pos l2.val j (by omega)]
      have hval10_l4 : val10Nat l4 = val10Nat l2 + c2.val + 2 ^ 224 * c2.val := by
        unfold val10Nat
        simp only [hl4_get 0 (by omega), hl4_get 1 (by omega), hl4_get 2 (by omega),
          hl4_get 3 (by omega), hl4_get 4 (by omega), hl4_get 5 (by omega),
          hl4_get 6 (by omega), hl4_get 7 (by omega), hl4_get 8 (by omega), hl4_get 9 (by omega)]
        norm_num; ring
      have hval_l4 : val10 l4 = val10 l := by
        rw [← hval]; unfold val10
        rw [hval10_l4]
        have hsum_z : (val10Nat l2 : ZMod p448) + ((2 ^ 448 : Nat) : ZMod p448) * (c2.val : ZMod p448) =
            (val10Nat a : ZMod p448) := by
          rw [pow448Nat_eq] at hsum12
          have := congrArg (fun n : Nat => (n : ZMod p448)) hsum12
          simpa [Nat.cast_add, Nat.cast_mul] using this
        rw [← hsum_z, pow448_zmod]
        simp only [Nat.cast_add, Nat.cast_mul]
        ring
      refine ⟨by omega, hval_l4, ?_, ?_, ?_, by omega⟩
      · intro j hj
        rw [hl4_get j hj]
        have := hl2_strict j hj
        unfold limb10Width at this
        split_ifs at this ⊢ <;> omega
      · intro hp1' j hj
        rw [hl4_get j hj]
        have := hl2_strict j hj
        unfold limb10Width at this ⊢
        split_ifs at this ⊢ <;> omega
      · intro hp2'
        have hp1_eq : pass.val = 1 := by omega
        have hc_1 : c.val ≤ 1 := htight1 (fun j hj => by
          have := hp1 hp1_eq j (by omega)
          by_cases hj0 : j = 0 <;> simp [hj0, show j ≠ 5 by omega] at this ⊢ <;> omega) (by norm_num)
        have ⟨hc2_1, h9_zero⟩ := htight2 (fun j hj1 hj2 => by
          rw [hl1_hi j hj1 hj2]
          have := hp1 hp1_eq j hj2
          by_cases hj5 : j = 5 <;> simp [hj5, show j ≠ 0 by omega] at this ⊢ <;> omega) hc_1
        have hbd_l4 : ∀ j < 10, l4.val[j]!.val ≤ 2 ^ limb10Width j := by
          intro j hj
          rw [hl4_get j hj]
          have := hl2_strict j hj
          unfold limb10Width at this ⊢
          split_ifs at this ⊢ <;> omega
        refine ⟨?_, hbd_l4⟩
        have h0 : l2.val[0]!.val < 2 ^ 45 := hl2_strict 0 (by omega)
        have h1 : l2.val[1]!.val < 2 ^ 45 := hl2_strict 1 (by omega)
        have h2 : l2.val[2]!.val < 2 ^ 45 := hl2_strict 2 (by omega)
        have h3 : l2.val[3]!.val < 2 ^ 45 := hl2_strict 3 (by omega)
        have h4 : l2.val[4]!.val < 2 ^ 44 := hl2_strict 4 (by omega)
        have h5 : l2.val[5]!.val < 2 ^ 45 := hl2_strict 5 (by omega)
        have h6 : l2.val[6]!.val < 2 ^ 45 := hl2_strict 6 (by omega)
        have h7 : l2.val[7]!.val < 2 ^ 45 := hl2_strict 7 (by omega)
        have h8 : l2.val[8]!.val < 2 ^ 45 := hl2_strict 8 (by omega)
        have h9 : l2.val[9]!.val < 2 ^ 44 := hl2_strict 9 (by omega)
        rw [pow448Nat_eq, hval10_l4]; unfold val10Nat
        by_cases hc2_0 : c2.val = 0
        · rw [hc2_0]; omega
        · have hc2_eq1 : c2.val = 1 := by omega
          have h9z : l2.val[9]!.val = 0 := h9_zero hc2_eq1
          rw [hc2_eq1, h9z]; omega
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hp2_eq : pass.val = 2 := by scalar_tac
      exact ⟨hval, hp2 hp2_eq⟩

/-- Pass 3 low half (`limbs10_to_fe8_loop1`). -/
private theorem limbs10_to_fe8_loop1_spec' (l0 : Array U64 10#usize)
    (hbd : ∀ j < 10, l0.val[j]!.val ≤ 2 ^ limb10Width j) :
    limbs10_to_fe8_loop1 l0 0#u64 0#usize ⦃ res =>
      (∀ j < 5, res.1.val[j]!.val < 2 ^ limb10Width j) ∧
      (∀ j, 5 ≤ j → j < 10 → res.1.val[j]!.val = l0.val[j]!.val) ∧
      res.2.val ≤ 1 ∧
      val10Nat res.1 + 2 ^ 224 * res.2.val = val10Nat l0 ⦄ := by
  unfold limbs10_to_fe8_loop1
  apply loop.spec_decr_nat
    (measure := fun (_, _, i) => 5 - i.val)
    (inv := fun (l, c, i) =>
      i.val ≤ 5 ∧
      (∀ j < i.val, l.val[j]!.val < 2 ^ limb10Width j) ∧
      (∀ j, i.val ≤ j → j < 10 → l.val[j]!.val = l0.val[j]!.val) ∧
      c.val ≤ 1 ∧
      val10Nat l + 2 ^ limb10Shift i.val * c.val = val10Nat l0)
  rotate_left 1
  · exact ⟨by scalar_tac, fun _ h => by scalar_tac, fun _ _ _ => rfl, by scalar_tac, by simp [limb10Shift]⟩
  · rintro ⟨l, c, i⟩ ⟨hi, hlo, hhi, hc, hsum⟩
    dsimp only at hi hlo hhi hc hsum ⊢
    unfold limbs10_to_fe8_loop1.body
    by_cases hlt : i < 5#usize
    · simp only [hlt, ↓reduceIte]
      have hiv : i.val < 5 := by scalar_tac
      have hli_le : l.val[i.val]!.val ≤ 2 ^ limb10Width i.val := by
        rw [hhi i.val (le_refl _) (by omega)]; exact hbd i.val (by omega)
      have hli_le45 : l.val[i.val]!.val ≤ 2 ^ 45 := by
        unfold limb10Width at hli_le; split_ifs at hli_le <;> omega
      step as ⟨li, hli⟩
      have hli_v : li.val = l.val[i.val]!.val := by
        rw [hli, getElem!_pos l.val i.val (by rw [l.property]; scalar_tac)]
      have hli_b : li.val ≤ 2 ^ 45 := by omega
      step as ⟨v, hv⟩
      have hbranch :
          (if i = 4#usize then do let i2 ← MASK44; ok (i2, 44#i32)
           else do let i2 ← MASK45; ok (i2, 45#i32))
          ⦃ p => p.1.val = 2 ^ limb10Width i.val - 1 ∧ p.2.val = (limb10Width i.val : Int) ⦄ := by
        by_cases h4 : i = 4#usize
        · subst h4; simp only [↓reduceIte]; step as ⟨m44, hm44⟩
          simp [limb10Width, hm44]
        · have hne4 : i.val ≠ 4 := fun h => h4 (UScalar.eq_of_val_eq h)
          simp only [h4, ↓reduceIte]; step as ⟨m45, hm45⟩
          simp [limb10Width, hne4, show i.val ≠ 9 by omega, hm45]
      step with hbranch as ⟨m, sh, hm_val, hsh_val⟩
      step as ⟨lo, hlo_eq⟩
      have hlo_v : lo.val = v.val % 2 ^ limb10Width i.val := by
        rw [hlo_eq]; exact and_mask_u64 v m (limb10Width i.val) hm_val
      step as ⟨l1, hl1⟩
      have hl1_v : l1.val = l.val.set i.val lo := by rw [hl1, Std.Array.set_val_eq]
      have hsh_nonneg : 0 ≤ sh.val := by rw [hsh_val]; positivity
      have hsh_lt : sh.val < 64 := by rw [hsh_val]; unfold limb10Width; split_ifs <;> omega
      step as ⟨c1_r, hc1_v0⟩
      have hc1_v : c1_r.val = v.val / 2 ^ limb10Width i.val := by
        rw [hc1_v0, Nat.shiftRight_eq_div_pow, hsh_val]; simp
      step as ⟨i1, hi1⟩
      have hstep_shift := limb10Shift_succ i.val (by omega)
      have hc1_le : c1_r.val ≤ 1 := by
        rw [hc1_v, hv, hli_v]; unfold limb10Width at hli_le ⊢; split_ifs at hli_le ⊢ <;> omega
      refine ⟨by omega, ?_, ?_, hc1_le, ?_, by omega⟩
      · intro j hj
        have hlen : l.val.length = 10 := l.property
        rw [hl1_v, getElem!_pos _ j (by simp [hlen]; omega)]
        by_cases hji : j = i.val
        · subst hji; simp [hlo_v]
          unfold limb10Width; split_ifs <;> omega
        · rw [List.getElem_set_ne (Ne.symm hji), ← getElem!_pos l.val j (by rw [hlen]; omega)]
          exact hlo j (by omega)
      · intro j hj1 hj2
        have hlen : l.val.length = 10 := l.property
        rw [hl1_v, getElem!_pos _ j (by simp [hlen]; omega),
            List.getElem_set_ne (by omega), ← getElem!_pos l.val j (by rw [hlen]; omega)]
        exact hhi j (by omega) hj2
      · have hset := val10Nat_set l l1 i.val (by omega) lo hl1_v
        have hdiv : lo.val + 2 ^ limb10Width i.val * c1_r.val = l.val[i.val]!.val + c.val := by
          rw [hlo_v, hc1_v, Nat.mod_add_div, hv, hli_v]
        rw [hi1, hstep_shift, pow_add, mul_assoc, step_carry_nat hset hdiv, hsum]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hi5 : i.val = 5 := by scalar_tac
      exact ⟨fun j hj => hlo j (by omega), fun j hj1 hj2 => hhi j (by omega) hj2, hc,
        by simpa [hi5, limb10Shift] using hsum⟩

/-- Pass 3 high half (`limbs10_to_fe8_loop2`). -/
private theorem limbs10_to_fe8_loop2_spec (l0 : Array U64 10#usize) (c0 : U64)
    (hlo0 : ∀ j < 5, l0.val[j]!.val < 2 ^ limb10Width j)
    (hhi0 : ∀ j, 5 ≤ j → j < 10 → l0.val[j]!.val ≤ 2 ^ limb10Width j)
    (hc0 : c0.val ≤ 1)
    (hlt448 : val10Nat l0 + 2 ^ 224 * c0.val < pow448Nat) :
    limbs10_to_fe8_loop2 l0 c0 5#usize ⦃ l =>
      val10Nat l = val10Nat l0 + 2 ^ 224 * c0.val ∧ Limbs10Strict l ⦄ := by
  unfold limbs10_to_fe8_loop2
  apply loop.spec_decr_nat
    (measure := fun (_, _, i) => 10 - i.val)
    (inv := fun (l, c, i) =>
      5 ≤ i.val ∧ i.val ≤ 10 ∧
      (∀ j < i.val, l.val[j]!.val < 2 ^ limb10Width j) ∧
      (∀ j, i.val ≤ j → j < 10 → l.val[j]!.val = l0.val[j]!.val) ∧
      c.val ≤ 1 ∧
      val10Nat l + 2 ^ limb10Shift i.val * c.val = val10Nat l0 + 2 ^ 224 * c0.val)
  rotate_left 1
  · exact ⟨by scalar_tac, by scalar_tac, hlo0, fun _ _ _ => rfl, hc0, by simp [limb10Shift]⟩
  · rintro ⟨l, c, i⟩ ⟨hi_lo, hi_hi, hlo, hhi, hc, hsum⟩
    dsimp only at hi_lo hi_hi hlo hhi hc hsum ⊢
    unfold limbs10_to_fe8_loop2.body
    by_cases hlt : i < 10#usize
    · simp only [hlt, ↓reduceIte]
      have hiv : i.val < 10 := by scalar_tac
      have hli_le : l.val[i.val]!.val ≤ 2 ^ limb10Width i.val := by
        rw [hhi i.val (le_refl _) hiv]; exact hhi0 i.val hi_lo hiv
      have hli_le45 : l.val[i.val]!.val ≤ 2 ^ 45 := by
        unfold limb10Width at hli_le; split_ifs at hli_le <;> omega
      step as ⟨li, hli⟩
      have hli_v : li.val = l.val[i.val]!.val := by
        rw [hli, getElem!_pos l.val i.val (by rw [l.property]; exact hiv)]
      have hli_b : li.val ≤ 2 ^ 62 := by omega
      step as ⟨v, hv⟩
      have hbranch :
          (if i = 9#usize then do let i2 ← MASK44; ok (i2, 44#i32)
           else do let i2 ← MASK45; ok (i2, 45#i32))
          ⦃ p => p.1.val = 2 ^ limb10Width i.val - 1 ∧ p.2.val = (limb10Width i.val : Int) ⦄ := by
        by_cases h9 : i = 9#usize
        · subst h9; simp only [↓reduceIte]; step as ⟨m44, hm44⟩
          simp [limb10Width, hm44]
        · have hne9 : i.val ≠ 9 := fun h => h9 (UScalar.eq_of_val_eq h)
          have hne4 : i.val ≠ 4 := by omega
          simp only [h9, ↓reduceIte]; step as ⟨m45, hm45⟩
          simp [limb10Width, hne4, hne9, hm45]
      step with hbranch as ⟨m, sh, hm_val, hsh_val⟩
      step as ⟨lo, hlo_eq⟩
      have hlo_v : lo.val = v.val % 2 ^ limb10Width i.val := by
        rw [hlo_eq]; exact and_mask_u64 v m (limb10Width i.val) hm_val
      step as ⟨l1, hl1⟩
      have hl1_v : l1.val = l.val.set i.val lo := by rw [hl1, Std.Array.set_val_eq]
      have hsh_nonneg : 0 ≤ sh.val := by rw [hsh_val]; positivity
      have hsh_lt : sh.val < 64 := by rw [hsh_val]; unfold limb10Width; split_ifs <;> omega
      step as ⟨c1_r, hc1_v0⟩
      have hc1_v : c1_r.val = v.val / 2 ^ limb10Width i.val := by
        rw [hc1_v0, Nat.shiftRight_eq_div_pow, hsh_val]; simp
      step as ⟨i1, hi1⟩
      have hstep_shift := limb10Shift_succ i.val (by omega)
      have hc1_le : c1_r.val ≤ 1 := by
        rw [hc1_v, hv, hli_v]; unfold limb10Width at hli_le ⊢; split_ifs at hli_le ⊢ <;> omega
      refine ⟨by omega, by omega, ?_, ?_, hc1_le, ?_, by omega⟩
      · intro j hj
        have hlen : l.val.length = 10 := l.property
        rw [hl1_v, getElem!_pos _ j (by simp [hlen]; omega)]
        by_cases hji : j = i.val
        · subst hji; simp [hlo_v]
          unfold limb10Width; split_ifs <;> omega
        · rw [List.getElem_set_ne (Ne.symm hji), ← getElem!_pos l.val j (by rw [hlen]; omega)]
          exact hlo j (by omega)
      · intro j hj1 hj2
        have hlen : l.val.length = 10 := l.property
        rw [hl1_v, getElem!_pos _ j (by simp [hlen]; omega),
            List.getElem_set_ne (by omega), ← getElem!_pos l.val j (by rw [hlen]; omega)]
        exact hhi j (by omega) hj2
      · have hset := val10Nat_set l l1 i.val hiv lo hl1_v
        have hdiv : lo.val + 2 ^ limb10Width i.val * c1_r.val = l.val[i.val]!.val + c.val := by
          rw [hlo_v, hc1_v, Nat.mod_add_div, hv, hli_v]
        rw [hi1, hstep_shift, pow_add, mul_assoc, step_carry_nat hset hdiv, hsum]
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hi10 : i.val = 10 := by scalar_tac
      rw [hi10, show limb10Shift 10 = 448 by rfl] at hsum
      rw [pow448Nat_eq] at hlt448
      have hc0_end : c.val = 0 := by omega
      rw [hc0_end, mul_zero, add_zero] at hsum
      exact ⟨hsum, fun j hj => by have := hlo j (by omega); omega⟩

/-- Bit-packing 5 strict `(45,45,45,45,44)` limbs into 4 strict 56-bit limbs preserves value. -/
private theorem pack5_to_4_nat (l0 l1 l2 l3 l4 : Nat)
    (_h0 : l0 < 2 ^ 45) (_h1 : l1 < 2 ^ 45) (_h2 : l2 < 2 ^ 45)
    (_h3 : l3 < 2 ^ 45) (_h4 : l4 < 2 ^ 44) :
    (l0 + (l1 % 2 ^ 11) * 2 ^ 45) +
    2 ^ 56 * (l1 / 2 ^ 11 + (l2 % 2 ^ 22) * 2 ^ 34) +
    2 ^ 112 * (l2 / 2 ^ 22 + (l3 % 2 ^ 33) * 2 ^ 23) +
    2 ^ 168 * (l3 / 2 ^ 33 + l4 * 2 ^ 12) =
    l0 + 2 ^ 45 * l1 + 2 ^ 90 * l2 + 2 ^ 135 * l3 + 2 ^ 180 * l4 := by
  omega

/-- Direct Aeneas proof of `low::x86_64::curve448_ifma::limbs10_to_fe8`. -/
@[step]
theorem limbs10_to_fe8_spec (l : Array U64 10#usize)
    (hl : ∀ i < 10, l.val[i]!.val ≤ 2 ^ 62) :
    limbs10_to_fe8 l ⦃ out => feVal out = val10 l ∧ FeTight out ⦄ := by
  unfold limbs10_to_fe8
  step with limbs10_to_fe8_loop0_spec l hl as ⟨l1, hl1_val, hl1_lt, hl1_bd⟩
  step with limbs10_to_fe8_loop1_spec' l1 hl1_bd as ⟨l2, c, hl2_lo, hl2_hi, hc1, hsum1⟩
  step with limbs10_to_fe8_loop2_spec l2 c hl2_lo
    (fun j hj1 hj2 => by rw [hl2_hi j hj1 hj2]; exact hl1_bd j hj2) hc1 (by rw [hsum1]; exact hl1_lt)
    as ⟨l3, hl3_nat, hl3_strict⟩
  clear hl1_lt hl1_bd hl2_lo hl2_hi hc1
  have h0 : l3.val[0]!.val < 2 ^ 45 := by simpa [limb10Width] using hl3_strict 0 (by omega)
  have h1 : l3.val[1]!.val < 2 ^ 45 := by simpa [limb10Width] using hl3_strict 1 (by omega)
  have h2 : l3.val[2]!.val < 2 ^ 45 := by simpa [limb10Width] using hl3_strict 2 (by omega)
  have h3 : l3.val[3]!.val < 2 ^ 45 := by simpa [limb10Width] using hl3_strict 3 (by omega)
  have h4 : l3.val[4]!.val < 2 ^ 44 := by simpa [limb10Width] using hl3_strict 4 (by omega)
  have h5 : l3.val[5]!.val < 2 ^ 45 := by simpa [limb10Width] using hl3_strict 5 (by omega)
  have h6 : l3.val[6]!.val < 2 ^ 45 := by simpa [limb10Width] using hl3_strict 6 (by omega)
  have h7 : l3.val[7]!.val < 2 ^ 45 := by simpa [limb10Width] using hl3_strict 7 (by omega)
  have h8 : l3.val[8]!.val < 2 ^ 45 := by simpa [limb10Width] using hl3_strict 8 (by omega)
  have h9 : l3.val[9]!.val < 2 ^ 44 := by simpa [limb10Width] using hl3_strict 9 (by omega)
  have hlen : l3.val.length = 10 := l3.property
  step as ⟨i, hi⟩; step as ⟨i1, hi1⟩; step as ⟨m11, hm11⟩; step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩; step as ⟨w0, hw0⟩
  step as ⟨i6, hi6⟩; step as ⟨i7, hi7⟩; step as ⟨m22, hm22⟩; step as ⟨i9, hi9⟩
  step as ⟨i10, hi10⟩; step as ⟨w1, hw1⟩
  step as ⟨i12, hi12⟩; step as ⟨i13, hi13⟩; step as ⟨m33, hm33⟩; step as ⟨i15, hi15⟩
  step as ⟨i16, hi16⟩; step as ⟨w2, hw2⟩
  step as ⟨i18, hi18⟩; step as ⟨i19, hi19⟩; step as ⟨i20, hi20⟩; step as ⟨w3, hw3⟩
  step as ⟨i22, hi22⟩; step as ⟨i23, hi23⟩; step as ⟨i24, hi24⟩
  step as ⟨i25, hi25⟩; step as ⟨w4, hw4⟩
  step as ⟨i27, hi27⟩; step as ⟨i28, hi28⟩; step as ⟨i29, hi29⟩
  step as ⟨i30, hi30⟩; step as ⟨w5, hw5⟩
  step as ⟨i32, hi32⟩; step as ⟨i33, hi33⟩; step as ⟨i34, hi34⟩
  step as ⟨i35, hi35⟩; step as ⟨w6, hw6⟩
  step as ⟨i37, hi37⟩; step as ⟨i38, hi38⟩; step as ⟨i39, hi39⟩; step as ⟨w7, hw7⟩
  have hsz : U64.size = 2 ^ 64 := by scalar_tac
  have hl_get : ∀ k (hk : k < 10), l3.val[k] = l3.val[k]! := fun k hk =>
    (getElem!_pos l3.val k (by omega)).symm
  rw [hl_get 0 (by omega)] at hi; rw [hl_get 1 (by omega)] at hi1
  rw [hl_get 2 (by omega)] at hi7; rw [hl_get 3 (by omega)] at hi13
  rw [hl_get 4 (by omega)] at hi19; rw [hl_get 5 (by omega)] at hi22
  rw [hl_get 6 (by omega)] at hi23; rw [hl_get 7 (by omega)] at hi28
  rw [hl_get 8 (by omega)] at hi33; rw [hl_get 9 (by omega)] at hi38
  have hv_i3 : i3.val = l3.val[1]!.val % 2 ^ 11 := by
    rw [hi3, and_mask_u64 _ _ 11 hm11, hi1]
  have hv_i4 : i4.val = (l3.val[1]!.val % 2 ^ 11) * 2 ^ 45 := by
    rw [hi4, hv_i3, Nat.shiftLeft_eq, hsz, Nat.mod_eq_of_lt (by omega)]
  have hv_w0 : w0.val = l3.val[0]!.val + (l3.val[1]!.val % 2 ^ 11) * 2 ^ 45 := by
    rw [hw0, or_disjoint_u64 i i4 45 (by rw [hi]; omega) (by rw [hv_i4]; omega), hi, hv_i4]
  have hv_i6 : i6.val = l3.val[1]!.val / 2 ^ 11 := by
    rw [hi6, hi1, Nat.shiftRight_eq_div_pow]
  have hv_i9 : i9.val = l3.val[2]!.val % 2 ^ 22 := by
    rw [hi9, and_mask_u64 _ _ 22 hm22, hi7]
  have hv_i10 : i10.val = (l3.val[2]!.val % 2 ^ 22) * 2 ^ 34 := by
    rw [hi10, hv_i9, Nat.shiftLeft_eq, hsz, Nat.mod_eq_of_lt (by omega)]
  have hv_w1 : w1.val = l3.val[1]!.val / 2 ^ 11 + (l3.val[2]!.val % 2 ^ 22) * 2 ^ 34 := by
    rw [hw1, or_disjoint_u64 i6 i10 34 (by rw [hv_i6]; omega) (by rw [hv_i10]; omega), hv_i6, hv_i10]
  have hv_i12 : i12.val = l3.val[2]!.val / 2 ^ 22 := by
    rw [hi12, hi7, Nat.shiftRight_eq_div_pow]
  have hv_i15 : i15.val = l3.val[3]!.val % 2 ^ 33 := by
    rw [hi15, and_mask_u64 _ _ 33 hm33, hi13]
  have hv_i16 : i16.val = (l3.val[3]!.val % 2 ^ 33) * 2 ^ 23 := by
    rw [hi16, hv_i15, Nat.shiftLeft_eq, hsz, Nat.mod_eq_of_lt (by omega)]
  have hv_w2 : w2.val = l3.val[2]!.val / 2 ^ 22 + (l3.val[3]!.val % 2 ^ 33) * 2 ^ 23 := by
    rw [hw2, or_disjoint_u64 i12 i16 23 (by rw [hv_i12]; omega) (by rw [hv_i16]; omega), hv_i12, hv_i16]
  have hv_i18 : i18.val = l3.val[3]!.val / 2 ^ 33 := by
    rw [hi18, hi13, Nat.shiftRight_eq_div_pow]
  have hv_i20 : i20.val = l3.val[4]!.val * 2 ^ 12 := by
    rw [hi20, hi19, Nat.shiftLeft_eq, hsz, Nat.mod_eq_of_lt (by omega)]
  have hv_w3 : w3.val = l3.val[3]!.val / 2 ^ 33 + l3.val[4]!.val * 2 ^ 12 := by
    rw [hw3, or_disjoint_u64 i18 i20 12 (by rw [hv_i18]; omega) (by rw [hv_i20]; omega), hv_i18, hv_i20]
  have hv_i24 : i24.val = l3.val[6]!.val % 2 ^ 11 := by
    rw [hi24, and_mask_u64 _ _ 11 hm11, hi23]
  have hv_i25 : i25.val = (l3.val[6]!.val % 2 ^ 11) * 2 ^ 45 := by
    rw [hi25, hv_i24, Nat.shiftLeft_eq, hsz, Nat.mod_eq_of_lt (by omega)]
  have hv_w4 : w4.val = l3.val[5]!.val + (l3.val[6]!.val % 2 ^ 11) * 2 ^ 45 := by
    rw [hw4, or_disjoint_u64 i22 i25 45 (by rw [hi22]; omega) (by rw [hv_i25]; omega), hi22, hv_i25]
  have hv_i27 : i27.val = l3.val[6]!.val / 2 ^ 11 := by
    rw [hi27, hi23, Nat.shiftRight_eq_div_pow]
  have hv_i29 : i29.val = l3.val[7]!.val % 2 ^ 22 := by
    rw [hi29, and_mask_u64 _ _ 22 hm22, hi28]
  have hv_i30 : i30.val = (l3.val[7]!.val % 2 ^ 22) * 2 ^ 34 := by
    rw [hi30, hv_i29, Nat.shiftLeft_eq, hsz, Nat.mod_eq_of_lt (by omega)]
  have hv_w5 : w5.val = l3.val[6]!.val / 2 ^ 11 + (l3.val[7]!.val % 2 ^ 22) * 2 ^ 34 := by
    rw [hw5, or_disjoint_u64 i27 i30 34 (by rw [hv_i27]; omega) (by rw [hv_i30]; omega), hv_i27, hv_i30]
  have hv_i32 : i32.val = l3.val[7]!.val / 2 ^ 22 := by
    rw [hi32, hi28, Nat.shiftRight_eq_div_pow]
  have hv_i34 : i34.val = l3.val[8]!.val % 2 ^ 33 := by
    rw [hi34, and_mask_u64 _ _ 33 hm33, hi33]
  have hv_i35 : i35.val = (l3.val[8]!.val % 2 ^ 33) * 2 ^ 23 := by
    rw [hi35, hv_i34, Nat.shiftLeft_eq, hsz, Nat.mod_eq_of_lt (by omega)]
  have hv_w6 : w6.val = l3.val[7]!.val / 2 ^ 22 + (l3.val[8]!.val % 2 ^ 33) * 2 ^ 23 := by
    rw [hw6, or_disjoint_u64 i32 i35 23 (by rw [hv_i32]; omega) (by rw [hv_i35]; omega), hv_i32, hv_i35]
  have hv_i37 : i37.val = l3.val[8]!.val / 2 ^ 33 := by
    rw [hi37, hi33, Nat.shiftRight_eq_div_pow]
  have hv_i39 : i39.val = l3.val[9]!.val * 2 ^ 12 := by
    rw [hi39, hi38, Nat.shiftLeft_eq, hsz, Nat.mod_eq_of_lt (by omega)]
  have hv_w7 : w7.val = l3.val[8]!.val / 2 ^ 33 + l3.val[9]!.val * 2 ^ 12 := by
    rw [hw7, or_disjoint_u64 i37 i39 12 (by rw [hv_i37]; omega) (by rw [hv_i39]; omega), hv_i37, hv_i39]
  set raw : Fe := Std.Array.make 8#usize [w0, w1, w2, w3, w4, w5, w6, w7]
  have hraw_tight : FeTight raw := by
    intro idx hidx; interval_cases idx <;> simp [raw, Std.Array.make] <;> omega
  step with Field.from_u56_limbs_spec raw as ⟨out, hout⟩
  subst hout
  refine ⟨?_, hraw_tight⟩
  rw [← hl1_val]
  unfold feVal val10
  have hfeNat_raw : feNat raw =
      w0.val + 2 ^ 56 * w1.val + 2 ^ 112 * w2.val + 2 ^ 168 * w3.val +
      2 ^ 224 * w4.val + 2 ^ 280 * w5.val + 2 ^ 336 * w6.val + 2 ^ 392 * w7.val := by
    simp [feNat, raw, Std.Array.make]
  rw [← hsum1, ← hl3_nat, hfeNat_raw, hv_w0, hv_w1, hv_w2, hv_w3, hv_w4, hv_w5, hv_w6, hv_w7]
  have hlo_p := pack5_to_4_nat _ _ _ _ _ h0 h1 h2 h3 h4
  have hhi_p := pack5_to_4_nat _ _ _ _ _ h5 h6 h7 h8 h9
  congr 1; unfold val10Nat
  linarith [hlo_p, hhi_p]

/-! ## AVX-512 IFMA (`vpmadd52lo` / `vpmadd52hi`) lane-level model and proofs -/

/-- Exact 64-bit lane semantics of `_mm256_madd52lo_epu64(acc, a, b)`. -/
def vpmadd52lo (acc a b : Nat) : Nat :=
  (acc + ((a % 2 ^ 52) * (b % 2 ^ 52)) % 2 ^ 52) % 2 ^ 64

/-- Exact 64-bit lane semantics of `_mm256_madd52hi_epu64(acc, a, b)`. -/
def vpmadd52hi (acc a b : Nat) : Nat :=
  (acc + ((a % 2 ^ 52) * (b % 2 ^ 52)) / 2 ^ 52) % 2 ^ 64

/-- When `a, b < 2^52` and neither accumulator overflows `2^64`, the pair
    `(vpmadd52lo, vpmadd52hi)` computes the exact 104-bit multiply-accumulate. -/
theorem vpmadd52_exact {acc_lo acc_hi a b : Nat}
    (ha : a < 2 ^ 52) (hb : b < 2 ^ 52)
    (hlo : acc_lo + (a * b) % 2 ^ 52 < 2 ^ 64)
    (hhi : acc_hi + (a * b) / 2 ^ 52 < 2 ^ 64) :
    vpmadd52lo acc_lo a b + 2 ^ 52 * vpmadd52hi acc_hi a b =
      acc_lo + 2 ^ 52 * acc_hi + a * b := by
  unfold vpmadd52lo vpmadd52hi
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hlo, Nat.mod_eq_of_lt hhi]
  omega

/-- Exact lane semantics of `sub52_4!(a_lo, a_hi, b_lo, b_hi)` in `curve448_ifma.rs`:
    `dl = a_lo - b_lo`, `br = dl >>s 52`, returns `(dl & MASK52, a_hi - b_hi + br)`. -/
def sub52_lo (a_lo b_lo : Nat) : Nat :=
  ((a_lo : Int) - (b_lo : Int)).emod (2 ^ 52) |>.toNat

def sub52_hi (a_lo a_hi b_lo b_hi : Nat) : Int :=
  (a_hi : Int) - (b_hi : Int) + ((a_lo : Int) - (b_lo : Int)).ediv (2 ^ 52)

/-- `sub52` matches 64-bit two's-complement `sub_epi64` + `srai_epi64(_, 52)` + `and(_, MASK52)`
    and computes exact `(a_lo + 2^52 * a_hi) - (b_lo + 2^52 * b_hi)` whenever
    `a_lo, b_lo < 2^63` and `a ≥ b`. -/
theorem sub52_exact {a_lo a_hi b_lo b_hi : Nat}
    (_hal : a_lo < 2 ^ 63) (_hbl : b_lo < 2 ^ 63)
    (hge : b_lo + 2 ^ 52 * b_hi ≤ a_lo + 2 ^ 52 * a_hi) :
    sub52_lo a_lo b_lo < 2 ^ 52 ∧
    0 ≤ sub52_hi a_lo a_hi b_lo b_hi ∧
    (sub52_lo a_lo b_lo : Int) + 2 ^ 52 * sub52_hi a_lo a_hi b_lo b_hi =
      ((a_lo + 2 ^ 52 * a_hi : Nat) : Int) - ((b_lo + 2 ^ 52 * b_hi : Nat) : Int) := by
  unfold sub52_lo sub52_hi
  have hmod_nonneg : 0 ≤ ((a_lo : Int) - (b_lo : Int)).emod (2 ^ 52) :=
    Int.emod_nonneg _ (by norm_num)
  have hmod_lt : ((a_lo : Int) - (b_lo : Int)).emod (2 ^ 52) < 2 ^ 52 :=
    Int.emod_lt_of_pos _ (by norm_num)
  have hdiv_mod : ((a_lo : Int) - (b_lo : Int)).emod (2 ^ 52) +
      2 ^ 52 * ((a_lo : Int) - (b_lo : Int)).ediv (2 ^ 52) = (a_lo : Int) - (b_lo : Int) :=
    Int.emod_add_mul_ediv ((a_lo : Int) - (b_lo : Int)) (2 ^ 52)
  have hcomb : (((a_lo : Int) - (b_lo : Int)).emod (2 ^ 52)).toNat +
      2 ^ 52 * ((a_hi : Int) - (b_hi : Int) + ((a_lo : Int) - (b_lo : Int)).ediv (2 ^ 52)) =
      ((a_lo + 2 ^ 52 * a_hi : Nat) : Int) - ((b_lo + 2 ^ 52 * b_hi : Nat) : Int) := by
    rw [Int.toNat_of_nonneg hmod_nonneg]
    push_cast
    norm_num at hdiv_mod ⊢
    linarith [hdiv_mod]
  refine ⟨by omega, ?_, hcomb⟩
  have hge_i : (0 : Int) ≤ ((a_lo + 2 ^ 52 * a_hi : Nat) : Int) - ((b_lo + 2 ^ 52 * b_hi : Nat) : Int) := by
    omega
  omega

/-- A 10-limb lane represented as a `Fin 10 → Nat` vector. -/
abbrev Lane10 := Fin 10 → Nat

/-- Exact integer value of a `Lane10`. -/
def lane10Nat (a : Lane10) : Nat :=
  a 0 + 2 ^ 45 * a 1 + 2 ^ 90 * a 2 + 2 ^ 135 * a 3 + 2 ^ 180 * a 4 +
  2 ^ 224 * a 5 + 2 ^ 269 * a 6 + 2 ^ 314 * a 7 + 2 ^ 359 * a 8 + 2 ^ 404 * a 9

/-- Field value of a `Lane10` in `ZMod p448`. -/
def lane10Val (a : Lane10) : ZMod p448 := (lane10Nat a : ZMod p448)

/-- Uniform multiple-of-radix bound: `a i ≤ k * 2^(limb10Width i)`. -/
def Lane10Bound (k : Nat) (a : Lane10) : Prop :=
  ∀ i : Fin 10, a i ≤ k * 2 ^ limb10Width i.val

/-- Tight output bound of `fe4_mul` / `fe4_sq`:
    limbs `4, 9 < 2^44`, limbs `0,2,3,5,7,8 < 2^45`, and limbs `1, 6 ≤ 2^45`. -/
def Lane10Tight (a : Lane10) : Prop :=
  a 0 < 2 ^ 45 ∧ a 1 ≤ 2 ^ 45 ∧ a 2 < 2 ^ 45 ∧ a 3 < 2 ^ 45 ∧ a 4 < 2 ^ 44 ∧
  a 5 < 2 ^ 45 ∧ a 6 ≤ 2 ^ 45 ∧ a 7 < 2 ^ 45 ∧ a 8 < 2 ^ 45 ∧ a 9 < 2 ^ 44

theorem Lane10Tight.bound1 {a : Lane10} (h : Lane10Tight a) : Lane10Bound 1 a := by
  intro i
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  fin_cases i <;> simp [limb10Width] <;> omega

/-- Exact 5×5 Karatsuba diagonal `d` (`0 ≤ d ≤ 8`) over `x, y : Fin 5 → Nat`. -/
def diag5 (x y : Fin 5 → Nat) (d : Nat) : Nat :=
  match d with
  | 0 => x 0 * y 0
  | 1 => x 0 * y 1 + x 1 * y 0
  | 2 => x 0 * y 2 + x 1 * y 1 + x 2 * y 0
  | 3 => x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0
  | 4 => x 0 * y 4 + x 1 * y 3 + x 2 * y 2 + x 3 * y 1 + x 4 * y 0
  | 5 => x 1 * y 4 + x 2 * y 3 + x 3 * y 2 + x 4 * y 1
  | 6 => x 2 * y 4 + x 3 * y 3 + x 4 * y 2
  | 7 => x 3 * y 4 + x 4 * y 3
  | 8 => x 4 * y 4
  | _ => 0

/-- Exact 5×5 squaring diagonal `sqdiag4` matches `diag5 x x d` with every `2 * x i`
    operand `< 2^52` whenever `x i < 2^51`. -/
theorem sqdiag5_eq_diag5 (x : Fin 5 → Nat) (d : Nat) :
    (match d with
    | 0 => x 0 * x 0
    | 1 => (2 * x 0) * x 1
    | 2 => (2 * x 0) * x 2 + x 1 * x 1
    | 3 => (2 * x 0) * x 3 + (2 * x 1) * x 2
    | 4 => (2 * x 0) * x 4 + (2 * x 1) * x 3 + x 2 * x 2
    | 5 => (2 * x 1) * x 4 + (2 * x 2) * x 3
    | 6 => (2 * x 2) * x 4 + x 3 * x 3
    | 7 => (2 * x 3) * x 4
    | 8 => x 4 * x 4
    | _ => 0) = diag5 x x d := by
  rcases d with _ | _ | _ | _ | _ | _ | _ | _ | _ | d
  all_goals simp only [diag5]
  all_goals ring

/-- Core algebraic identity of the 5×5 streaming Goldilocks Karatsuba multiplier in
    `fe4_mul` / `fe4_sq` (using `phi = 2^224`, `phi^2 ≡ phi + 1 (mod p448)`, and
    `2^(45*5) = 2^225 = 2 * phi`). -/
theorem ifma_karatsuba_zmod (a b : Lane10) :
    let a_lo : Fin 5 → Nat := fun i => a ⟨i.val, by omega⟩
    let a_hi : Fin 5 → Nat := fun i => a ⟨i.val + 5, by omega⟩
    let b_lo : Fin 5 → Nat := fun i => b ⟨i.val, by omega⟩
    let b_hi : Fin 5 → Nat := fun i => b ⟨i.val + 5, by omega⟩
    let sa : Fin 5 → Nat := fun i => a_lo i + a_hi i
    let sb : Fin 5 → Nat := fun i => b_lo i + b_hi i
    let p0 := diag5 a_lo b_lo
    let p1 := diag5 a_hi b_hi
    let p2 := diag5 sa sb
    let d := fun k => p2 k - p0 k
    -- Low half terms (positions 0, 45, 90, 135, 180) and High half terms (224 + 0,45,90,135,180)
    (((p0 0 + p1 0 + 2 * d 5) +
      2 ^ 45 * (p0 1 + p1 1 + 2 * d 6) +
      2 ^ 90 * (p0 2 + p1 2 + 2 * d 7) +
      2 ^ 135 * (p0 3 + p1 3 + 2 * d 8) +
      2 ^ 180 * (p0 4 + p1 4) +
      2 ^ 224 * (d 0 + 2 * (p1 5 + p2 5)) +
      2 ^ 269 * (d 1 + 2 * (p1 6 + p2 6)) +
      2 ^ 314 * (d 2 + 2 * (p1 7 + p2 7)) +
      2 ^ 359 * (d 3 + 2 * (p1 8 + p2 8)) +
      2 ^ 404 * d 4 : Nat) : ZMod p448) = lane10Val a * lane10Val b := by
  intro a_lo a_hi b_lo b_hi sa sb p0 p1 p2 d
  have hd_ge : ∀ k, p0 k ≤ p2 k := by
    intro k
    have hle : ∀ i j : Fin 5, a_lo i * b_lo j ≤ sa i * sb j := fun i j =>
      Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    all_goals dsimp only [p0, p2, diag5]
    · exact hle 0 0
    · linarith [hle 0 1, hle 1 0]
    · linarith [hle 0 2, hle 1 1, hle 2 0]
    · linarith [hle 0 3, hle 1 2, hle 2 1, hle 3 0]
    · linarith [hle 0 4, hle 1 3, hle 2 2, hle 3 1, hle 4 0]
    · linarith [hle 1 4, hle 2 3, hle 3 2, hle 4 1]
    · linarith [hle 2 4, hle 3 3, hle 4 2]
    · linarith [hle 3 4, hle 4 3]
    · exact hle 4 4
    · exact le_refl 0
  -- Cast `d k = p2 k - p0 k` cleanly to `ZMod p448`
  have hd_cast : ∀ k, ((d k : Nat) : ZMod p448) = (p2 k : ZMod p448) - (p0 k : ZMod p448) := by
    intro k; exact Nat.cast_sub (hd_ge k)
  unfold lane10Val lane10Nat
  simp only [Nat.cast_add, Nat.cast_mul, hd_cast]
  have hphi2 : ((2 ^ 224 : Nat) : ZMod p448) ^ 2 = ((2 ^ 224 : Nat) : ZMod p448) + 1 := by
    rw [← Nat.cast_pow, ← pow_mul]; exact pow448_zmod
  -- Express all powers of 2 in terms of R45 = 2^45 and phi = 2^224, noting 2^225 = 2 * phi
  set R45 : ZMod p448 := ((2 ^ 45 : Nat) : ZMod p448)
  set phi : ZMod p448 := ((2 ^ 224 : Nat) : ZMod p448)
  have hR5 : R45 ^ 5 = 2 * phi := by
    simp only [R45, phi, ← Nat.cast_pow, ← pow_mul]
    have : 2 ^ (45 * 5) = 2 * 2 ^ 224 := by decide
    rw [this, Nat.cast_mul]; norm_num
  have hp90 : ((2 ^ 90 : Nat) : ZMod p448) = R45 ^ 2 := by
    rw [show (2 ^ 90 : Nat) = (2 ^ 45) ^ 2 by norm_num, Nat.cast_pow]
  have hp135 : ((2 ^ 135 : Nat) : ZMod p448) = R45 ^ 3 := by
    rw [show (2 ^ 135 : Nat) = (2 ^ 45) ^ 3 by norm_num, Nat.cast_pow]
  have hp180 : ((2 ^ 180 : Nat) : ZMod p448) = R45 ^ 4 := by
    rw [show (2 ^ 180 : Nat) = (2 ^ 45) ^ 4 by norm_num, Nat.cast_pow]
  have hp269 : ((2 ^ 269 : Nat) : ZMod p448) = phi * R45 := by
    rw [show (2 ^ 269 : Nat) = 2 ^ 224 * 2 ^ 45 by norm_num, Nat.cast_mul]
  have hp314 : ((2 ^ 314 : Nat) : ZMod p448) = phi * R45 ^ 2 := by
    simp only [R45, phi, ← Nat.cast_pow, ← Nat.cast_mul]; congr 1
  have hp359 : ((2 ^ 359 : Nat) : ZMod p448) = phi * R45 ^ 3 := by
    simp only [R45, phi, ← Nat.cast_pow, ← Nat.cast_mul]; congr 1
  have hp404 : ((2 ^ 404 : Nat) : ZMod p448) = phi * R45 ^ 4 := by
    simp only [R45, phi, ← Nat.cast_pow, ← Nat.cast_mul]; congr 1
  rw [hp90, hp135, hp180, hp269, hp314, hp359, hp404]
  simp only [Nat.cast_ofNat]
  -- Factor via 5-limb polynomial multiplication helper (`diag5` identity in 10 variables)
  have hpoly : ∀ (x y : Fin 5 → Nat),
      ((x 0 : ZMod p448) + R45 * x 1 + R45 ^ 2 * x 2 + R45 ^ 3 * x 3 + R45 ^ 4 * x 4) *
      ((y 0 : ZMod p448) + R45 * y 1 + R45 ^ 2 * y 2 + R45 ^ 3 * y 3 + R45 ^ 4 * y 4) =
      ((diag5 x y 0 : ZMod p448) + R45 * diag5 x y 1 + R45 ^ 2 * diag5 x y 2 +
        R45 ^ 3 * diag5 x y 3 + R45 ^ 4 * diag5 x y 4) +
      R45 ^ 5 * ((diag5 x y 5 : ZMod p448) + R45 * diag5 x y 6 +
        R45 ^ 2 * diag5 x y 7 + R45 ^ 3 * diag5 x y 8) := by
    intro x y; simp only [diag5, Nat.cast_add, Nat.cast_mul]; ring
  set A_lo : ZMod p448 := (a 0 : ZMod p448) + R45 * a 1 + R45 ^ 2 * a 2 + R45 ^ 3 * a 3 + R45 ^ 4 * a 4
  set A_hi : ZMod p448 := (a 5 : ZMod p448) + R45 * a 6 + R45 ^ 2 * a 7 + R45 ^ 3 * a 8 + R45 ^ 4 * a 9
  set B_lo : ZMod p448 := (b 0 : ZMod p448) + R45 * b 1 + R45 ^ 2 * b 2 + R45 ^ 3 * b 3 + R45 ^ 4 * b 4
  set B_hi : ZMod p448 := (b 5 : ZMod p448) + R45 * b 6 + R45 ^ 2 * b 7 + R45 ^ 3 * b 8 + R45 ^ 4 * b 9
  set P0L : ZMod p448 := (p0 0 : ZMod p448) + R45 * p0 1 + R45 ^ 2 * p0 2 + R45 ^ 3 * p0 3 + R45 ^ 4 * p0 4
  set P0H : ZMod p448 := (p0 5 : ZMod p448) + R45 * p0 6 + R45 ^ 2 * p0 7 + R45 ^ 3 * p0 8
  set P1L : ZMod p448 := (p1 0 : ZMod p448) + R45 * p1 1 + R45 ^ 2 * p1 2 + R45 ^ 3 * p1 3 + R45 ^ 4 * p1 4
  set P1H : ZMod p448 := (p1 5 : ZMod p448) + R45 * p1 6 + R45 ^ 2 * p1 7 + R45 ^ 3 * p1 8
  set P2L : ZMod p448 := (p2 0 : ZMod p448) + R45 * p2 1 + R45 ^ 2 * p2 2 + R45 ^ 3 * p2 3 + R45 ^ 4 * p2 4
  set P2H : ZMod p448 := (p2 5 : ZMod p448) + R45 * p2 6 + R45 ^ 2 * p2 7 + R45 ^ 3 * p2 8
  have hP0 : A_lo * B_lo = P0L + R45 ^ 5 * P0H := hpoly a_lo b_lo
  have hP1 : A_hi * B_hi = P1L + R45 ^ 5 * P1H := hpoly a_hi b_hi
  have hP2 : (A_lo + A_hi) * (B_lo + B_hi) = P2L + R45 ^ 5 * P2H := by
    have := hpoly sa sb
    have hsa_eq : ((sa 0 : ZMod p448) + R45 * sa 1 + R45 ^ 2 * sa 2 + R45 ^ 3 * sa 3 + R45 ^ 4 * sa 4) =
        A_lo + A_hi := by
      dsimp only [sa, a_lo, a_hi, A_lo, A_hi]; push_cast; ring
    have hsb_eq : ((sb 0 : ZMod p448) + R45 * sb 1 + R45 ^ 2 * sb 2 + R45 ^ 3 * sb 3 + R45 ^ 4 * sb 4) =
        B_lo + B_hi := by
      dsimp only [sb, b_lo, b_hi, B_lo, B_hi]; push_cast; ring
    rw [← hsa_eq, ← hsb_eq]; exact this
  have hLHS :
      ((p0 0 : ZMod p448) + p1 0 + 2 * (p2 5 - p0 5) +
        R45 * (p0 1 + p1 1 + 2 * (p2 6 - p0 6)) +
        R45 ^ 2 * (p0 2 + p1 2 + 2 * (p2 7 - p0 7)) +
        R45 ^ 3 * (p0 3 + p1 3 + 2 * (p2 8 - p0 8)) +
        R45 ^ 4 * (p0 4 + p1 4) +
        phi * (p2 0 - p0 0 + 2 * (p1 5 + p2 5)) +
        phi * R45 * (p2 1 - p0 1 + 2 * (p1 6 + p2 6)) +
        phi * R45 ^ 2 * (p2 2 - p0 2 + 2 * (p1 7 + p2 7)) +
        phi * R45 ^ 3 * (p2 3 - p0 3 + 2 * (p1 8 + p2 8)) +
        phi * R45 ^ 4 * (p2 4 - p0 4)) =
      (P0L + P1L + 2 * (P2H - P0H)) + phi * ((P2L - P0L) + 2 * (P1H + P2H)) := by
    simp only [P0L, P0H, P1L, P1H, P2L, P2H]; ring
  have hRHS :
      ((a 0 : ZMod p448) + R45 * a 1 + R45 ^ 2 * a 2 + R45 ^ 3 * a 3 + R45 ^ 4 * a 4 +
        phi * a 5 + phi * R45 * a 6 + phi * R45 ^ 2 * a 7 + phi * R45 ^ 3 * a 8 + phi * R45 ^ 4 * a 9) *
      ((b 0 : ZMod p448) + R45 * b 1 + R45 ^ 2 * b 2 + R45 ^ 3 * b 3 + R45 ^ 4 * b 4 +
        phi * b 5 + phi * R45 * b 6 + phi * R45 ^ 2 * b 7 + phi * R45 ^ 3 * b 8 + phi * R45 ^ 4 * b 9) =
      (A_lo + phi * A_hi) * (B_lo + phi * B_hi) := by
    simp only [A_lo, A_hi, B_lo, B_hi]; ring
  rw [hLHS, hRHS]
  linear_combination
    - (1 - phi) * hP0 - hP1 - phi * hP2 +
    (2 * P0H - 2 * P2H - A_hi * B_hi) * hphi2 -
    ((1 - phi) * P0H + P1H + phi * P2H) * hR5

/-- Complete functional & overflow-safety model of a single lane of `fe4_mul`:
    every `vpmadd52` operand is strictly `< 2^52`, every intermediate 64-bit register
    fits in `u64`, output satisfies `Lane10Tight`, and `lane10Val out = lane10Val a * lane10Val b`. -/
def fe10_mul_model (a b : Lane10) : Lane10 :=
  let a_lo : Fin 5 → Nat := fun i => a ⟨i.val, by omega⟩
  let a_hi : Fin 5 → Nat := fun i => a ⟨i.val + 5, by omega⟩
  let b_lo : Fin 5 → Nat := fun i => b ⟨i.val, by omega⟩
  let b_hi : Fin 5 → Nat := fun i => b ⟨i.val + 5, by omega⟩
  let sa : Fin 5 → Nat := fun i => a_lo i + a_hi i
  let sb : Fin 5 → Nat := fun i => b_lo i + b_hi i
  let p0 := diag5 a_lo b_lo
  let p1 := diag5 a_hi b_hi
  let p2 := diag5 sa sb
  let d := fun k => p2 k - p0 k
  let t4 := p0 4 + p1 4
  let r4_part := t4 % 2 ^ 44
  let carry4 := t4 / 2 ^ 44
  let t9 := d 4
  let r9_part := t9 % 2 ^ 44
  let carry9 := t9 / 2 ^ 44
  -- Stage 0..3 low half
  let w0 := p0 0 + p1 0 + 2 * d 5 + carry9
  let r0_0 := w0 % 2 ^ 45; let c0 := w0 / 2 ^ 45
  let w1 := p0 1 + p1 1 + 2 * d 6 + c0
  let r1_0 := w1 % 2 ^ 45; let c1 := w1 / 2 ^ 45
  let w2 := p0 2 + p1 2 + 2 * d 7 + c1
  let r2_0 := w2 % 2 ^ 45; let c2 := w2 / 2 ^ 45
  let w3 := p0 3 + p1 3 + 2 * d 8 + c2
  let r3_0 := w3 % 2 ^ 45; let c3 := w3 / 2 ^ 45
  -- Stage 0..3 high half
  let w5 := d 0 + 2 * (p1 5 + p2 5) + (carry4 + carry9)
  let r5_0 := w5 % 2 ^ 45; let c5 := w5 / 2 ^ 45
  let w6 := d 1 + 2 * (p1 6 + p2 6) + c5
  let r6_0 := w6 % 2 ^ 45; let c6 := w6 / 2 ^ 45
  let w7 := d 2 + 2 * (p1 7 + p2 7) + c6
  let r7_0 := w7 % 2 ^ 45; let c7 := w7 / 2 ^ 45
  let w8 := d 3 + 2 * (p1 8 + p2 8) + c7
  let r8_0 := w8 % 2 ^ 45; let c8 := w8 / 2 ^ 45
  -- Final folds at limbs 4, 9 -> 0, 5 -> 1, 6
  let v4 := r4_part + c3
  let r4 := v4 % 2 ^ 44; let c4_2 := v4 / 2 ^ 44
  let v9 := r9_part + c8
  let r9 := v9 % 2 ^ 44; let c9_2 := v9 / 2 ^ 44
  let f0 := r0_0 + c9_2
  let r0 := f0 % 2 ^ 45; let r1 := r1_0 + f0 / 2 ^ 45
  let f5 := r5_0 + (c4_2 + c9_2)
  let r5 := f5 % 2 ^ 45; let r6 := r6_0 + f5 / 2 ^ 45
  ![r0, r1, r2_0, r3_0, r4, r5, r6, r7_0, r8_0, r9]

/-- Theorem: `fe10_mul_model` is exact in `ZMod p448`, satisfies all AVX-512 IFMA 52-bit
    operand and 64-bit register bounds, and produces `Lane10Tight` output whenever
    inputs satisfy `Lane10Bound 6`. -/
theorem fe10_mul_model_spec {a b : Lane10} (ha : Lane10Bound 6 a) (hb : Lane10Bound 6 b) :
    -- 1. All `vpmadd52` operands (`sa`, `sb`) are strictly `< 2^52`:
    (∀ i : Fin 5, a ⟨i.val, by omega⟩ + a ⟨i.val + 5, by omega⟩ < 2 ^ 52) ∧
    (∀ i : Fin 5, b ⟨i.val, by omega⟩ + b ⟨i.val + 5, by omega⟩ < 2 ^ 52) ∧
    -- 2. Exact multiplication in `ZMod p448`:
    lane10Val (fe10_mul_model a b) = lane10Val a * lane10Val b ∧
    -- 3. Tight 10-limb output bound:
    Lane10Tight (fe10_mul_model a b) := by
  have hsa : ∀ i : Fin 5, a ⟨i.val, by omega⟩ + a ⟨i.val + 5, by omega⟩ < 2 ^ 52 := by
    intro i
    have h1 := ha ⟨i.val, by omega⟩
    have h2 := ha ⟨i.val + 5, by omega⟩
    fin_cases i <;> simp [limb10Width] at h1 h2 ⊢ <;> omega
  have hsb : ∀ i : Fin 5, b ⟨i.val, by omega⟩ + b ⟨i.val + 5, by omega⟩ < 2 ^ 52 := by
    intro i
    have h1 := hb ⟨i.val, by omega⟩
    have h2 := hb ⟨i.val + 5, by omega⟩
    fin_cases i <;> simp [limb10Width] at h1 h2 ⊢ <;> omega
  refine ⟨hsa, hsb, ?_, ?_⟩
  · -- Algebraic correctness via carry folding + `ifma_karatsuba_zmod`
    rw [← ifma_karatsuba_zmod a b]
    unfold lane10Val lane10Nat fe10_mul_model
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    set a_lo : Fin 5 → Nat := fun i => a ⟨i.val, by omega⟩
    set a_hi : Fin 5 → Nat := fun i => a ⟨i.val + 5, by omega⟩
    set b_lo : Fin 5 → Nat := fun i => b ⟨i.val, by omega⟩
    set b_hi : Fin 5 → Nat := fun i => b ⟨i.val + 5, by omega⟩
    set sa : Fin 5 → Nat := fun i => a_lo i + a_hi i
    set sb : Fin 5 → Nat := fun i => b_lo i + b_hi i
    set p0 := diag5 a_lo b_lo
    set p1 := diag5 a_hi b_hi
    set p2 := diag5 sa sb
    set d := fun k => p2 k - p0 k
    set t4 := p0 4 + p1 4
    set t9 := d 4
    set carry4 := t4 / 2 ^ 44
    set carry9 := t9 / 2 ^ 44
    set w0 := p0 0 + p1 0 + 2 * d 5 + carry9
    set w1 := p0 1 + p1 1 + 2 * d 6 + w0 / 2 ^ 45
    set w2 := p0 2 + p1 2 + 2 * d 7 + w1 / 2 ^ 45
    set w3 := p0 3 + p1 3 + 2 * d 8 + w2 / 2 ^ 45
    set w5 := d 0 + 2 * (p1 5 + p2 5) + (carry4 + carry9)
    set w6 := d 1 + 2 * (p1 6 + p2 6) + w5 / 2 ^ 45
    set w7 := d 2 + 2 * (p1 7 + p2 7) + w6 / 2 ^ 45
    set w8 := d 3 + 2 * (p1 8 + p2 8) + w7 / 2 ^ 45
    set v4 := t4 % 2 ^ 44 + w3 / 2 ^ 45
    set v9 := t9 % 2 ^ 44 + w8 / 2 ^ 45
    set c4_2 := v4 / 2 ^ 44
    set c9_2 := v9 / 2 ^ 44
    set f0 := w0 % 2 ^ 45 + c9_2
    set f5 := w5 % 2 ^ 45 + (c4_2 + c9_2)
    -- Exact integer identity relating folded output to unreduced sum + (2^448 - 2^224 - 1) * carries
    set L_sum := f0 % 2 ^ 45 + 2 ^ 45 * (w1 % 2 ^ 45 + f0 / 2 ^ 45) + 2 ^ 90 * (w2 % 2 ^ 45) +
      2 ^ 135 * (w3 % 2 ^ 45) + 2 ^ 180 * (v4 % 2 ^ 44) +
      2 ^ 224 * (f5 % 2 ^ 45) + 2 ^ 269 * (w6 % 2 ^ 45 + f5 / 2 ^ 45) +
      2 ^ 314 * (w7 % 2 ^ 45) + 2 ^ 359 * (w8 % 2 ^ 45) + 2 ^ 404 * (v9 % 2 ^ 44)
    set R_sum := (p0 0 + p1 0 + 2 * d 5) +
      2 ^ 45 * (p0 1 + p1 1 + 2 * d 6) +
      2 ^ 90 * (p0 2 + p1 2 + 2 * d 7) +
      2 ^ 135 * (p0 3 + p1 3 + 2 * d 8) +
      2 ^ 180 * (p0 4 + p1 4) +
      2 ^ 224 * (d 0 + 2 * (p1 5 + p2 5)) +
      2 ^ 269 * (d 1 + 2 * (p1 6 + p2 6)) +
      2 ^ 314 * (d 2 + 2 * (p1 7 + p2 7)) +
      2 ^ 359 * (d 3 + 2 * (p1 8 + p2 8)) +
      2 ^ 404 * d 4
    have hnat : L_sum + 2 ^ 448 * (carry9 + c9_2) = R_sum + (2 ^ 224 + 1) * (carry9 + c9_2) := by
      have ht4 : 2 ^ 44 * carry4 + t4 % 2 ^ 44 = p0 4 + p1 4 := Nat.div_add_mod t4 (2 ^ 44)
      have ht9 : 2 ^ 44 * carry9 + t9 % 2 ^ 44 = d 4 := Nat.div_add_mod t9 (2 ^ 44)
      have hw0 : 2 ^ 45 * (w0 / 2 ^ 45) + w0 % 2 ^ 45 = p0 0 + p1 0 + 2 * d 5 + carry9 := Nat.div_add_mod w0 (2 ^ 45)
      have hw1 : 2 ^ 45 * (w1 / 2 ^ 45) + w1 % 2 ^ 45 = p0 1 + p1 1 + 2 * d 6 + w0 / 2 ^ 45 := Nat.div_add_mod w1 (2 ^ 45)
      have hw2 : 2 ^ 45 * (w2 / 2 ^ 45) + w2 % 2 ^ 45 = p0 2 + p1 2 + 2 * d 7 + w1 / 2 ^ 45 := Nat.div_add_mod w2 (2 ^ 45)
      have hw3 : 2 ^ 45 * (w3 / 2 ^ 45) + w3 % 2 ^ 45 = p0 3 + p1 3 + 2 * d 8 + w2 / 2 ^ 45 := Nat.div_add_mod w3 (2 ^ 45)
      have hw5 : 2 ^ 45 * (w5 / 2 ^ 45) + w5 % 2 ^ 45 = d 0 + 2 * (p1 5 + p2 5) + (carry4 + carry9) := Nat.div_add_mod w5 (2 ^ 45)
      have hw6 : 2 ^ 45 * (w6 / 2 ^ 45) + w6 % 2 ^ 45 = d 1 + 2 * (p1 6 + p2 6) + w5 / 2 ^ 45 := Nat.div_add_mod w6 (2 ^ 45)
      have hw7 : 2 ^ 45 * (w7 / 2 ^ 45) + w7 % 2 ^ 45 = d 2 + 2 * (p1 7 + p2 7) + w6 / 2 ^ 45 := Nat.div_add_mod w7 (2 ^ 45)
      have hw8 : 2 ^ 45 * (w8 / 2 ^ 45) + w8 % 2 ^ 45 = d 3 + 2 * (p1 8 + p2 8) + w7 / 2 ^ 45 := Nat.div_add_mod w8 (2 ^ 45)
      have hv4 : 2 ^ 44 * c4_2 + v4 % 2 ^ 44 = t4 % 2 ^ 44 + w3 / 2 ^ 45 := Nat.div_add_mod v4 (2 ^ 44)
      have hv9 : 2 ^ 44 * c9_2 + v9 % 2 ^ 44 = t9 % 2 ^ 44 + w8 / 2 ^ 45 := Nat.div_add_mod v9 (2 ^ 44)
      have hf0 : 2 ^ 45 * (f0 / 2 ^ 45) + f0 % 2 ^ 45 = w0 % 2 ^ 45 + c9_2 := Nat.div_add_mod f0 (2 ^ 45)
      have hf5 : 2 ^ 45 * (f5 / 2 ^ 45) + f5 % 2 ^ 45 = w5 % 2 ^ 45 + (c4_2 + c9_2) := Nat.div_add_mod f5 (2 ^ 45)
      dsimp only [L_sum, R_sum]
      linarith
    have hz : (L_sum : ZMod p448) + ((2 ^ 448 : Nat) : ZMod p448) * ((carry9 + c9_2 : Nat) : ZMod p448) =
        (R_sum : ZMod p448) + (((2 ^ 224 + 1 : Nat) : ZMod p448)) * ((carry9 + c9_2 : Nat) : ZMod p448) := by
      have := congrArg (fun n : Nat => (n : ZMod p448)) hnat
      simpa only [Nat.cast_add, Nat.cast_mul] using this
    have h224 : ((2 ^ 224 + 1 : Nat) : ZMod p448) = ((2 ^ 224 : Nat) : ZMod p448) + 1 := by push_cast; rfl
    rw [pow448_zmod, h224] at hz
    change (L_sum : ZMod p448) = (R_sum : ZMod p448)
    linear_combination hz
  · -- Tight output bound: `c4_2 + c9_2 < 2^45`, so `f0 / 2^45 ≤ 1` and `f5 / 2^45 ≤ 1`
    unfold Lane10Tight fe10_mul_model
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have ha_le : ∀ i : Fin 10, a i ≤ 6 * 2 ^ 45 := fun i => by
      have := ha i; unfold limb10Width at this; split_ifs at this <;> omega
    have hb_le : ∀ i : Fin 10, b i ≤ 6 * 2 ^ 45 := fun i => by
      have := hb i; unfold limb10Width at this; split_ifs at this <;> omega
    -- Bound `p2 k ≤ 5 * (12 * 2^45)^2 = 720 * 2^90`
    have hp_bd : ∀ k, diag5 (fun i => a ⟨i.val, by omega⟩ + a ⟨i.val + 5, by omega⟩)
        (fun i => b ⟨i.val, by omega⟩ + b ⟨i.val + 5, by omega⟩) k ≤ 720 * 2 ^ 90 := by
      intro k
      have hm : ∀ i j : Fin 5,
          (a ⟨i.val, by omega⟩ + a ⟨i.val + 5, by omega⟩) *
          (b ⟨j.val, by omega⟩ + b ⟨j.val + 5, by omega⟩) ≤ 144 * 2 ^ 90 := fun i j => by
        have h1 : a ⟨i.val, by omega⟩ + a ⟨i.val + 5, by omega⟩ ≤ 12 * 2 ^ 45 := by
          have := ha_le ⟨i.val, by omega⟩; have := ha_le ⟨i.val + 5, by omega⟩; omega
        have h2 : b ⟨j.val, by omega⟩ + b ⟨j.val + 5, by omega⟩ ≤ 12 * 2 ^ 45 := by
          have := hb_le ⟨j.val, by omega⟩; have := hb_le ⟨j.val + 5, by omega⟩; omega
        calc _ ≤ (12 * 2 ^ 45) * (12 * 2 ^ 45) := Nat.mul_le_mul h1 h2
          _ = 144 * 2 ^ 90 := by ring
      rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k
      all_goals dsimp only [diag5]
      · linarith [hm 0 0]
      · linarith [hm 0 1, hm 1 0]
      · linarith [hm 0 2, hm 1 1, hm 2 0]
      · linarith [hm 0 3, hm 1 2, hm 2 1, hm 3 0]
      · linarith [hm 0 4, hm 1 3, hm 2 2, hm 3 1, hm 4 0]
      · linarith [hm 1 4, hm 2 3, hm 3 2, hm 4 1]
      · linarith [hm 2 4, hm 3 3, hm 4 2]
      · linarith [hm 3 4, hm 4 3]
      · linarith [hm 4 4]
      · simp only; omega
    have hp0_le : ∀ k, diag5 (fun i => a ⟨i.val, by omega⟩) (fun i => b ⟨i.val, by omega⟩) k ≤
        720 * 2 ^ 90 := fun k => by
      have h1 := hp_bd k
      have hle : diag5 (fun i => a ⟨i.val, by omega⟩) (fun i => b ⟨i.val, by omega⟩) k ≤
          diag5 (fun i => a ⟨i.val, by omega⟩ + a ⟨i.val + 5, by omega⟩)
                (fun i => b ⟨i.val, by omega⟩ + b ⟨i.val + 5, by omega⟩) k := by
        have hm : ∀ i j : Fin 5,
            a ⟨i.val, by omega⟩ * b ⟨j.val, by omega⟩ ≤
            (a ⟨i.val, by omega⟩ + a ⟨i.val + 5, by omega⟩) *
            (b ⟨j.val, by omega⟩ + b ⟨j.val + 5, by omega⟩) := fun i j =>
          Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_right _ _)
        rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k
        all_goals dsimp only [diag5]
        · exact hm 0 0
        · linarith [hm 0 1, hm 1 0]
        · linarith [hm 0 2, hm 1 1, hm 2 0]
        · linarith [hm 0 3, hm 1 2, hm 2 1, hm 3 0]
        · linarith [hm 0 4, hm 1 3, hm 2 2, hm 3 1, hm 4 0]
        · linarith [hm 1 4, hm 2 3, hm 3 2, hm 4 1]
        · linarith [hm 2 4, hm 3 3, hm 4 2]
        · linarith [hm 3 4, hm 4 3]
        · exact hm 4 4
        · exact le_refl 0
      omega
    have hp1_le : ∀ k, diag5 (fun i => a ⟨i.val + 5, by omega⟩) (fun i => b ⟨i.val + 5, by omega⟩) k ≤
        720 * 2 ^ 90 := fun k => by
      have h1 := hp_bd k
      have hle : diag5 (fun i => a ⟨i.val + 5, by omega⟩) (fun i => b ⟨i.val + 5, by omega⟩) k ≤
          diag5 (fun i => a ⟨i.val, by omega⟩ + a ⟨i.val + 5, by omega⟩)
                (fun i => b ⟨i.val, by omega⟩ + b ⟨i.val + 5, by omega⟩) k := by
        have hm : ∀ i j : Fin 5,
            a ⟨i.val + 5, by omega⟩ * b ⟨j.val + 5, by omega⟩ ≤
            (a ⟨i.val, by omega⟩ + a ⟨i.val + 5, by omega⟩) *
            (b ⟨j.val, by omega⟩ + b ⟨j.val + 5, by omega⟩) := fun i j =>
          Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_add_left _ _)
        rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | k
        all_goals dsimp only [diag5]
        · exact hm 0 0
        · linarith [hm 0 1, hm 1 0]
        · linarith [hm 0 2, hm 1 1, hm 2 0]
        · linarith [hm 0 3, hm 1 2, hm 2 1, hm 3 0]
        · linarith [hm 0 4, hm 1 3, hm 2 2, hm 3 1, hm 4 0]
        · linarith [hm 1 4, hm 2 3, hm 3 2, hm 4 1]
        · linarith [hm 2 4, hm 3 3, hm 4 2]
        · linarith [hm 3 4, hm 4 3]
        · exact hm 4 4
        · exact le_refl 0
      omega
    have h0_0 := hp0_le 0; have h0_1 := hp0_le 1; have h0_2 := hp0_le 2; have h0_3 := hp0_le 3; have h0_4 := hp0_le 4
    have h1_0 := hp1_le 0; have h1_1 := hp1_le 1; have h1_2 := hp1_le 2; have h1_3 := hp1_le 3; have h1_4 := hp1_le 4
    have h1_5 := hp1_le 5; have h1_6 := hp1_le 6; have h1_7 := hp1_le 7; have h1_8 := hp1_le 8
    have h2_0 := hp_bd 0; have h2_1 := hp_bd 1; have h2_2 := hp_bd 2; have h2_3 := hp_bd 3; have h2_4 := hp_bd 4
    have h2_5 := hp_bd 5; have h2_6 := hp_bd 6; have h2_7 := hp_bd 7; have h2_8 := hp_bd 8
    set p0 := diag5 (fun i : Fin 5 => a ⟨i.val, by omega⟩) (fun i : Fin 5 => b ⟨i.val, by omega⟩)
    set p1 := diag5 (fun i : Fin 5 => a ⟨i.val + 5, by omega⟩) (fun i : Fin 5 => b ⟨i.val + 5, by omega⟩)
    set p2 := diag5 (fun i : Fin 5 => a ⟨i.val, by omega⟩ + a ⟨i.val + 5, by omega⟩)
                    (fun i : Fin 5 => b ⟨i.val, by omega⟩ + b ⟨i.val + 5, by omega⟩)
    set d := fun k => p2 k - p0 k
    have hd_le : ∀ k, d k ≤ p2 k := fun k => Nat.sub_le _ _
    have hd0 := hd_le 0; have hd1 := hd_le 1; have hd2 := hd_le 2; have hd3 := hd_le 3; have hd4 := hd_le 4
    have hd5 := hd_le 5; have hd6 := hd_le 6; have hd7 := hd_le 7; have hd8 := hd_le 8
    have hc4 : (p0 4 + p1 4) / 2 ^ 44 ≤ 2880 * 2 ^ 45 := by omega
    have hc9 : d 4 / 2 ^ 44 ≤ 1440 * 2 ^ 45 := by omega
    set w0 := p0 0 + p1 0 + 2 * d 5 + d 4 / 2 ^ 44
    have hw0_c : w0 / 2 ^ 45 ≤ 2900 * 2 ^ 45 := by omega
    set w1 := p0 1 + p1 1 + 2 * d 6 + w0 / 2 ^ 45
    have hw1_c : w1 / 2 ^ 45 ≤ 2900 * 2 ^ 45 := by omega
    set w2 := p0 2 + p1 2 + 2 * d 7 + w1 / 2 ^ 45
    have hw2_c : w2 / 2 ^ 45 ≤ 2900 * 2 ^ 45 := by omega
    set w3 := p0 3 + p1 3 + 2 * d 8 + w2 / 2 ^ 45
    have hw3_c : w3 / 2 ^ 45 ≤ 2900 * 2 ^ 45 := by omega
    set w5 := d 0 + 2 * (p1 5 + p2 5) + ((p0 4 + p1 4) / 2 ^ 44 + d 4 / 2 ^ 44)
    have hw5_c : w5 / 2 ^ 45 ≤ 3620 * 2 ^ 45 := by omega
    set w6 := d 1 + 2 * (p1 6 + p2 6) + w5 / 2 ^ 45
    have hw6_c : w6 / 2 ^ 45 ≤ 3620 * 2 ^ 45 := by omega
    set w7 := d 2 + 2 * (p1 7 + p2 7) + w6 / 2 ^ 45
    have hw7_c : w7 / 2 ^ 45 ≤ 3620 * 2 ^ 45 := by omega
    set w8 := d 3 + 2 * (p1 8 + p2 8) + w7 / 2 ^ 45
    have hw8_c : w8 / 2 ^ 45 ≤ 3620 * 2 ^ 45 := by omega
    set v4 := (p0 4 + p1 4) % 2 ^ 44 + w3 / 2 ^ 45
    have hc4_2 : v4 / 2 ^ 44 ≤ 6000 := by omega
    set v9 := d 4 % 2 ^ 44 + w8 / 2 ^ 45
    have hc9_2 : v9 / 2 ^ 44 ≤ 8000 := by omega
    have hf0_c : (w0 % 2 ^ 45 + v9 / 2 ^ 44) / 2 ^ 45 ≤ 1 := by omega
    have hf5_c : (w5 % 2 ^ 45 + (v4 / 2 ^ 44 + v9 / 2 ^ 44)) / 2 ^ 45 ≤ 1 := by omega
    refine ⟨by omega, by omega, by omega, by omega, by omega,
            by omega, by omega, by omega, by omega, by omega⟩

/-- Squaring model: `fe10_sq_model a = fe10_mul_model a a` (via `sqdiag5_eq_diag5`),
    with all doubled operands `2 * sa[i] < 2^52` for `Lane10Bound 2 a`. -/
theorem fe10_sq_model_spec {a : Lane10} (ha : Lane10Bound 2 a) :
    (∀ i : Fin 5, 2 * (a ⟨i.val, by omega⟩ + a ⟨i.val + 5, by omega⟩) < 2 ^ 52) ∧
    lane10Val (fe10_mul_model a a) = (lane10Val a) ^ 2 ∧
    Lane10Tight (fe10_mul_model a a) := by
  have ha6 : Lane10Bound 6 a := fun i => le_trans (ha i) (Nat.mul_le_mul_right _ (by omega))
  have ⟨_, _, hmul, htight⟩ := fe10_mul_model_spec ha6 ha6
  refine ⟨?_, by rw [hmul, sq], htight⟩
  intro i
  have h1 := ha ⟨i.val, by omega⟩
  have h2 := ha ⟨i.val + 5, by omega⟩
  fin_cases i <;> simp [limb10Width] at h1 h2 ⊢ <;> omega

/-! ## 4-lane Twisted Edwards operations in `curve448_ifma.rs` -/

/-- `P_LIMBS` of `curve448_ifma.rs`: `[MASK45, MASK45, MASK45, MASK45, MASK44, MASK45-1, MASK45, MASK45, MASK45, MASK44]`. -/
def p10Limbs : Lane10 :=
  ![2 ^ 45 - 1, 2 ^ 45 - 1, 2 ^ 45 - 1, 2 ^ 45 - 1, 2 ^ 44 - 1,
    2 ^ 45 - 2, 2 ^ 45 - 1, 2 ^ 45 - 1, 2 ^ 45 - 1, 2 ^ 44 - 1]

theorem lane10Nat_p10Limbs : lane10Nat p10Limbs = p448 := by
  unfold lane10Nat p10Limbs p448; decide

theorem lane10Val_p10Limbs : lane10Val p10Limbs = 0 := by
  unfold lane10Val; rw [lane10Nat_p10Limbs, ZMod.natCast_self]

/-- Lane addition and biased subtraction (`a + k * p - b`, guaranteed non-negative). -/
def lane10Add (a b : Lane10) : Lane10 := fun i => a i + b i
def lane10Sub (k : Nat) (a b : Lane10) : Lane10 := fun i => a i + k * p10Limbs i - b i

theorem lane10Val_add (a b : Lane10) :
    lane10Val (lane10Add a b) = lane10Val a + lane10Val b := by
  unfold lane10Val lane10Nat lane10Add
  simp only [Nat.cast_add, Nat.cast_mul]; ring

theorem lane10Val_sub {k : Nat} {a b : Lane10} (hge : ∀ i : Fin 10, b i ≤ a i + k * p10Limbs i) :
    lane10Val (lane10Sub k a b) = lane10Val a - lane10Val b := by
  have hnat : lane10Nat (lane10Sub k a b) + lane10Nat b = lane10Nat a + k * p448 := by
    rw [← lane10Nat_p10Limbs]
    unfold lane10Nat lane10Sub
    linarith [Nat.sub_add_cancel (hge 0), Nat.sub_add_cancel (hge 1), Nat.sub_add_cancel (hge 2),
              Nat.sub_add_cancel (hge 3), Nat.sub_add_cancel (hge 4), Nat.sub_add_cancel (hge 5),
              Nat.sub_add_cancel (hge 6), Nat.sub_add_cancel (hge 7), Nat.sub_add_cancel (hge 8),
              Nat.sub_add_cancel (hge 9)]
  have hz := congrArg (fun n : Nat => (n : ZMod p448)) hnat
  simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero] at hz
  unfold lane10Val
  linear_combination hz

/-- 4-lane twisted Edwards doubling (`tw4_double` in `curve448_ifma.rs`):
    `[X, Y, Z, T] -> [E*F, G*H, F*G, E*H]` where
    `A=X^2, B=Y^2, C=Z^2, S=(X+Y)^2, H=A+B, G=B-A, E=S-H, F=2C+A-B`. -/
def tw4_double_model (X Y Z _T : Lane10) : Lane10 × Lane10 × Lane10 × Lane10 :=
  let A := fe10_mul_model X X
  let B := fe10_mul_model Y Y
  let C := fe10_mul_model Z Z
  let S := fe10_mul_model (lane10Add X Y) (lane10Add X Y)
  let H := lane10Add A B
  let G := lane10Sub 2 B A
  let E := lane10Sub 3 S H
  let F := lane10Sub 2 (lane10Add (lane10Add C C) A) B
  (fe10_mul_model E F, fe10_mul_model G H, fe10_mul_model F G, fe10_mul_model E H)

theorem tw4_double_model_spec {X Y Z T : Lane10}
    (hX : Lane10Tight X) (hY : Lane10Tight Y) (hZ : Lane10Tight Z) :
    let (X', Y', Z', T') := tw4_double_model X Y Z T
    Lane10Tight X' ∧ Lane10Tight Y' ∧ Lane10Tight Z' ∧ Lane10Tight T' ∧
    (let x := lane10Val X; let y := lane10Val Y; let z := lane10Val Z
     let A := x ^ 2; let B := y ^ 2; let C := z ^ 2; let S := (x + y) ^ 2
     let H := A + B; let G := B - A; let E := S - H; let F := 2 * C + A - B
     lane10Val X' = E * F ∧ lane10Val Y' = G * H ∧
     lane10Val Z' = F * G ∧ lane10Val T' = E * H) := by
  have hXY : Lane10Bound 2 (lane10Add X Y) := fun i => by
    have hx := hX.bound1 i; have hy := hY.bound1 i
    simp only [lane10Add]; omega
  have ⟨_, hA_v, hA_t⟩ := fe10_sq_model_spec (fun i => le_trans (hX.bound1 i) (Nat.mul_le_mul_right _ (by omega)))
  have ⟨_, hB_v, hB_t⟩ := fe10_sq_model_spec (fun i => le_trans (hY.bound1 i) (Nat.mul_le_mul_right _ (by omega)))
  have ⟨_, hC_v, hC_t⟩ := fe10_sq_model_spec (fun i => le_trans (hZ.bound1 i) (Nat.mul_le_mul_right _ (by omega)))
  have ⟨_, hS_v, hS_t⟩ := fe10_sq_model_spec hXY
  have hG_ge : ∀ i : Fin 10, fe10_mul_model X X i ≤ fe10_mul_model Y Y i + 2 * p10Limbs i := by
    intro i; rcases hA_t with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    fin_cases i <;> simp [p10Limbs] <;> omega
  have hE_ge : ∀ i : Fin 10, lane10Add (fe10_mul_model X X) (fe10_mul_model Y Y) i ≤
      fe10_mul_model (lane10Add X Y) (lane10Add X Y) i + 3 * p10Limbs i := by
    intro i; rcases hA_t with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
    rcases hB_t with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩
    fin_cases i <;> simp [lane10Add, p10Limbs] <;> omega
  have hF_ge : ∀ i : Fin 10, fe10_mul_model Y Y i ≤
      lane10Add (lane10Add (fe10_mul_model Z Z) (fe10_mul_model Z Z)) (fe10_mul_model X X) i +
        2 * p10Limbs i := by
    intro i; rcases hB_t with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩
    fin_cases i <;> simp [lane10Add, p10Limbs] <;> omega
  have hH_b : Lane10Bound 6 (lane10Add (fe10_mul_model X X) (fe10_mul_model Y Y)) := fun i => by
    have ha := hA_t.bound1 i; have hb := hB_t.bound1 i; simp [lane10Add]; omega
  have hG_b : Lane10Bound 6 (lane10Sub 2 (fe10_mul_model Y Y) (fe10_mul_model X X)) := fun i => by
    have hb := hB_t.bound1 i; fin_cases i <;> simp [lane10Sub, p10Limbs, limb10Width] at hb ⊢ <;> omega
  have hE_b : Lane10Bound 6 (lane10Sub 3 (fe10_mul_model (lane10Add X Y) (lane10Add X Y))
      (lane10Add (fe10_mul_model X X) (fe10_mul_model Y Y))) := fun i => by
    have hs := hS_t.bound1 i; fin_cases i <;> simp [lane10Sub, p10Limbs, limb10Width] at hs ⊢ <;> omega
  have hF_b : Lane10Bound 6 (lane10Sub 2 (lane10Add (lane10Add (fe10_mul_model Z Z) (fe10_mul_model Z Z))
      (fe10_mul_model X X)) (fe10_mul_model Y Y)) := fun i => by
    have ha := hA_t.bound1 i; have hc := hC_t.bound1 i
    fin_cases i <;> simp [lane10Sub, lane10Add, p10Limbs, limb10Width] at ha hc ⊢ <;> omega
  have ⟨_, _, hEF_v, hEF_t⟩ := fe10_mul_model_spec hE_b hF_b
  have ⟨_, _, hGH_v, hGH_t⟩ := fe10_mul_model_spec hG_b hH_b
  have ⟨_, _, hFG_v, hFG_t⟩ := fe10_mul_model_spec hF_b hG_b
  have ⟨_, _, hEH_v, hEH_t⟩ := fe10_mul_model_spec hE_b hH_b
  dsimp only [tw4_double_model]
  refine ⟨hEF_t, hGH_t, hFG_t, hEH_t, ?_, ?_, ?_, ?_⟩
  · rw [hEF_v, lane10Val_sub hE_ge, lane10Val_sub hF_ge, lane10Val_add, lane10Val_add, lane10Val_add,
        hS_v, lane10Val_add, hA_v, hB_v, hC_v]; ring
  · rw [hGH_v, lane10Val_sub hG_ge, lane10Val_add, hA_v, hB_v]
  · rw [hFG_v, lane10Val_sub hF_ge, lane10Val_sub hG_ge, lane10Val_add, lane10Val_add,
        hA_v, hB_v, hC_v]; ring
  · rw [hEH_v, lane10Val_sub hE_ge, lane10Val_add, hS_v, lane10Val_add, hA_v, hB_v]

/-- 4-lane twisted Edwards Niels addition (`tw4_add_niels` in `curve448_ifma.rs`):
    `p = [X, Y, Z, T]`, `q = [ymx, ypx, td, zq]`. -/
def tw4_add_niels_model (X Y Z T ymx ypx td zq : Lane10) : Lane10 × Lane10 × Lane10 × Lane10 :=
  let A := fe10_mul_model (lane10Sub 2 Y X) ymx
  let B := fe10_mul_model (lane10Add Y X) ypx
  let C := fe10_mul_model T td
  let ZZ := fe10_mul_model Z zq
  let D := lane10Add B A
  let E := lane10Sub 2 B A
  let F := lane10Sub 2 ZZ C
  let G := lane10Add ZZ C
  (fe10_mul_model E F, fe10_mul_model G D, fe10_mul_model F G, fe10_mul_model E D)

theorem tw4_add_niels_model_spec {X Y Z T ymx ypx td zq : Lane10}
    (hX : Lane10Tight X) (hY : Lane10Tight Y) (hZ : Lane10Tight Z) (hT : Lane10Tight T)
    (hymx : Lane10Bound 4 ymx) (hypx : Lane10Bound 4 ypx)
    (htd : Lane10Bound 4 td) (hzq : Lane10Bound 4 zq) :
    let (X', Y', Z', T') := tw4_add_niels_model X Y Z T ymx ypx td zq
    Lane10Tight X' ∧ Lane10Tight Y' ∧ Lane10Tight Z' ∧ Lane10Tight T' ∧
    (let A := (lane10Val Y - lane10Val X) * lane10Val ymx
     let B := (lane10Val Y + lane10Val X) * lane10Val ypx
     let C := lane10Val T * lane10Val td
     let ZZ := lane10Val Z * lane10Val zq
     let D := B + A; let E := B - A; let F := ZZ - C; let G := ZZ + C
     lane10Val X' = E * F ∧ lane10Val Y' = G * D ∧
     lane10Val Z' = F * G ∧ lane10Val T' = E * D) := by
  have hYX_ge : ∀ i : Fin 10, X i ≤ Y i + 2 * p10Limbs i := by
    intro i; rcases hX with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9⟩
    fin_cases i <;> simp [p10Limbs] <;> omega
  have hYmX_b : Lane10Bound 6 (lane10Sub 2 Y X) := fun i => by
    have hy := hY.bound1 i; fin_cases i <;> simp [lane10Sub, p10Limbs, limb10Width] at hy ⊢ <;> omega
  have hYpX_b : Lane10Bound 6 (lane10Add Y X) := fun i => by
    have hx := hX.bound1 i; have hy := hY.bound1 i; simp [lane10Add]; omega
  have hT_b : Lane10Bound 6 T := fun i => le_trans (hT.bound1 i) (Nat.mul_le_mul_right _ (by omega))
  have hZ_b : Lane10Bound 6 Z := fun i => le_trans (hZ.bound1 i) (Nat.mul_le_mul_right _ (by omega))
  have hm6 : ∀ {u}, Lane10Bound 4 u → Lane10Bound 6 u := fun hu i =>
    le_trans (hu i) (Nat.mul_le_mul_right _ (by omega))
  have ⟨_, _, hA_v, hA_t⟩ := fe10_mul_model_spec hYmX_b (hm6 hymx)
  have ⟨_, _, hB_v, hB_t⟩ := fe10_mul_model_spec hYpX_b (hm6 hypx)
  have ⟨_, _, hC_v, hC_t⟩ := fe10_mul_model_spec hT_b (hm6 htd)
  have ⟨_, _, hZZ_v, hZZ_t⟩ := fe10_mul_model_spec hZ_b (hm6 hzq)
  have hE_ge : ∀ i : Fin 10, fe10_mul_model (lane10Sub 2 Y X) ymx i ≤
      fe10_mul_model (lane10Add Y X) ypx i + 2 * p10Limbs i := by
    intro i; rcases hA_t with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩
    fin_cases i <;> simp [p10Limbs] <;> omega
  have hF_ge : ∀ i : Fin 10, fe10_mul_model T td i ≤
      fe10_mul_model Z zq i + 2 * p10Limbs i := by
    intro i; rcases hC_t with ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩
    fin_cases i <;> simp [p10Limbs] <;> omega
  have hD_b : Lane10Bound 6 (lane10Add (fe10_mul_model (lane10Add Y X) ypx)
      (fe10_mul_model (lane10Sub 2 Y X) ymx)) := fun i => by
    have ha := hA_t.bound1 i; have hb := hB_t.bound1 i; simp [lane10Add]; omega
  have hE_b : Lane10Bound 6 (lane10Sub 2 (fe10_mul_model (lane10Add Y X) ypx)
      (fe10_mul_model (lane10Sub 2 Y X) ymx)) := fun i => by
    have hb := hB_t.bound1 i; fin_cases i <;> simp [lane10Sub, p10Limbs, limb10Width] at hb ⊢ <;> omega
  have hF_b : Lane10Bound 6 (lane10Sub 2 (fe10_mul_model Z zq) (fe10_mul_model T td)) := fun i => by
    have hz := hZZ_t.bound1 i; fin_cases i <;> simp [lane10Sub, p10Limbs, limb10Width] at hz ⊢ <;> omega
  have hG_b : Lane10Bound 6 (lane10Add (fe10_mul_model Z zq) (fe10_mul_model T td)) := fun i => by
    have hc := hC_t.bound1 i; have hz := hZZ_t.bound1 i; simp [lane10Add]; omega
  have ⟨_, _, hEF_v, hEF_t⟩ := fe10_mul_model_spec hE_b hF_b
  have ⟨_, _, hGD_v, hGD_t⟩ := fe10_mul_model_spec hG_b hD_b
  have ⟨_, _, hFG_v, hFG_t⟩ := fe10_mul_model_spec hF_b hG_b
  have ⟨_, _, hED_v, hED_t⟩ := fe10_mul_model_spec hE_b hD_b
  dsimp only [tw4_add_niels_model]
  refine ⟨hEF_t, hGD_t, hFG_t, hED_t, ?_, ?_, ?_, ?_⟩
  · rw [hEF_v, lane10Val_sub hE_ge, lane10Val_sub hF_ge, hA_v, hB_v, hC_v, hZZ_v,
        lane10Val_sub hYX_ge, lane10Val_add]
  · rw [hGD_v, lane10Val_add, lane10Val_add, hA_v, hB_v, hC_v, hZZ_v,
        lane10Val_sub hYX_ge, lane10Val_add]
  · rw [hFG_v, lane10Val_sub hF_ge, lane10Val_add, hC_v, hZZ_v]
  · rw [hED_v, lane10Val_sub hE_ge, lane10Val_add, hA_v, hB_v,
        lane10Val_sub hYX_ge, lane10Val_add]

/-- 4-lane twisted Edwards Niels negation (`tw4_neg_niels` in `curve448_ifma.rs`):
    swaps lanes `0 ↔ 1` (`ymx ↔ ypx`), negates lane `2` (`2*P - td`), preserves lane `3` (`zq`). -/
def tw4_neg_niels_model (ymx ypx td zq : Lane10) : Lane10 × Lane10 × Lane10 × Lane10 :=
  (ypx, ymx, fun i => 2 * p10Limbs i - td i, zq)

theorem tw4_neg_niels_model_spec {ymx ypx td zq : Lane10}
    (hymx : Lane10Tight ymx) (hypx : Lane10Tight ypx) (htd : Lane10Tight td) (hzq : Lane10Tight zq) :
    let (ymx', ypx', td', zq') := tw4_neg_niels_model ymx ypx td zq
    (∀ i : Fin 10, td i ≤ 2 * p10Limbs i) ∧
    Lane10Bound 4 ymx' ∧ Lane10Bound 4 ypx' ∧ Lane10Bound 4 td' ∧ Lane10Bound 4 zq' ∧
    lane10Val ymx' = lane10Val ypx ∧
    lane10Val ypx' = lane10Val ymx ∧
    lane10Val td' = -lane10Val td ∧
    lane10Val zq' = lane10Val zq := by
  have hge : ∀ i : Fin 10, td i ≤ 2 * p10Limbs i := by
    intro i; rcases htd with ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9⟩
    fin_cases i <;> simp [p10Limbs] <;> omega
  have hb4 : ∀ {u}, Lane10Tight u → Lane10Bound 4 u := fun hu i =>
    le_trans (hu.bound1 i) (Nat.mul_le_mul_right _ (by omega))
  have htd_b4 : Lane10Bound 4 (fun i => 2 * p10Limbs i - td i) := fun i => by
    fin_cases i <;> simp [p10Limbs, limb10Width] <;> omega
  have htd_val : lane10Val (fun i => 2 * p10Limbs i - td i) = -lane10Val td := by
    have h0 : (fun i : Fin 10 => 2 * p10Limbs i - td i) = lane10Sub 2 (fun _ => 0) td := by
      funext i; simp [lane10Sub]
    rw [h0, lane10Val_sub (by intro i; simpa using hge i)]
    have hz : lane10Val (fun _ => 0) = 0 := by simp [lane10Val, lane10Nat]
    rw [hz, zero_sub]
  exact ⟨hge, hb4 hypx, hb4 hymx, htd_b4, hb4 hzq, rfl, rfl, htd_val, rfl⟩

/-- 4-lane twisted-to-projective-Niels conversion (`tw4_to_projective_niels` in `curve448_ifma.rs`):
    maps `[X, Y, Z, T]` to `[Y - X, Y + X, 2*d'*T, 2*Z]`. -/
def tw4_to_projective_niels_model (X Y Z T : Lane10) : Lane10 × Lane10 × Lane10 × Lane10 :=
  let m45 := 2 ^ 45
  let m44 := 2 ^ 44
  let t0 := 78164 * T 0
  let r0 := t0 % m45; let c0 := t0 / m45
  let t1 := 78164 * T 1 + c0
  let r1 := t1 % m45; let c1 := t1 / m45
  let t2 := 78164 * T 2 + c1
  let r2 := t2 % m45; let c2 := t2 / m45
  let t3 := 78164 * T 3 + c2
  let r3 := t3 % m45; let c3 := t3 / m45
  let t4 := 78164 * T 4 + c3
  let r4 := t4 % m44; let c4 := t4 / m44
  let t5 := 78164 * T 5
  let r5 := t5 % m45; let c5 := t5 / m45
  let t6 := 78164 * T 6 + c5
  let r6 := t6 % m45; let c6 := t6 / m45
  let t7 := 78164 * T 7 + c6
  let r7 := t7 % m45; let c7 := t7 / m45
  let t8 := 78164 * T 8 + c7
  let r8 := t8 % m45; let c8 := t8 / m45
  let t9 := 78164 * T 9 + c8
  let r9 := t9 % m44; let c9 := t9 / m44
  let f0 := r0 + c9
  let o0 := f0 % m45; let o1 := r1 + f0 / m45
  let f5 := r5 + c4 + c9
  let o5 := f5 % m45; let o6 := r6 + f5 / m45
  let td_mul : Lane10 := ![o0, o1, r2, r3, r4, o5, o6, r7, r8, r9]
  (lane10Sub 2 Y X, lane10Add Y X, fun i => 2 * p10Limbs i - td_mul i, lane10Add Z Z)

theorem tw4_to_projective_niels_model_spec {X Y Z T : Lane10}
    (hX : Lane10Tight X) (hY : Lane10Tight Y) (hZ : Lane10Tight Z) (hT : Lane10Tight T) :
    let (ymx, ypx, td, z2) := tw4_to_projective_niels_model X Y Z T
    (∀ i : Fin 10, 78164 * T i < 2 ^ 62) ∧
    Lane10Bound 4 ymx ∧ Lane10Bound 4 ypx ∧ Lane10Bound 4 td ∧ Lane10Bound 4 z2 ∧
    lane10Val ymx = lane10Val Y - lane10Val X ∧
    lane10Val ypx = lane10Val Y + lane10Val X ∧
    lane10Val td = 2 * dTw448F * lane10Val T ∧
    lane10Val z2 = 2 * lane10Val Z := by
  have hmul_u64 : ∀ i : Fin 10, 78164 * T i < 2 ^ 62 := fun i => by
    have ht := hT.bound1 i; fin_cases i <;> simp [limb10Width] at ht ⊢ <;> omega
  have hYX_ge : ∀ i : Fin 10, X i ≤ Y i + 2 * p10Limbs i := fun i => by
    rcases hX with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9⟩
    fin_cases i <;> simp [p10Limbs] <;> omega
  have hymx_b4 : Lane10Bound 4 (lane10Sub 2 Y X) := fun i => by
    have hy := hY.bound1 i; fin_cases i <;> simp [lane10Sub, p10Limbs, limb10Width] at hy ⊢ <;> omega
  have hypx_b4 : Lane10Bound 4 (lane10Add Y X) := fun i => by
    have hx := hX.bound1 i; have hy := hY.bound1 i; simp [lane10Add]; omega
  have hz2_b4 : Lane10Bound 4 (lane10Add Z Z) := fun i => by
    have hz := hZ.bound1 i; simp [lane10Add]; omega
  rcases hT with ⟨ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9⟩
  set t0 := 78164 * T 0; set r0 := t0 % 2 ^ 45; set c0 := t0 / 2 ^ 45
  set t1 := 78164 * T 1 + c0; set r1 := t1 % 2 ^ 45; set c1 := t1 / 2 ^ 45
  set t2 := 78164 * T 2 + c1; set r2 := t2 % 2 ^ 45; set c2 := t2 / 2 ^ 45
  set t3 := 78164 * T 3 + c2; set r3 := t3 % 2 ^ 45; set c3 := t3 / 2 ^ 45
  set t4 := 78164 * T 4 + c3; set r4 := t4 % 2 ^ 44; set c4 := t4 / 2 ^ 44
  set t5 := 78164 * T 5; set r5 := t5 % 2 ^ 45; set c5 := t5 / 2 ^ 45
  set t6 := 78164 * T 6 + c5; set r6 := t6 % 2 ^ 45; set c6 := t6 / 2 ^ 45
  set t7 := 78164 * T 7 + c6; set r7 := t7 % 2 ^ 45; set c7 := t7 / 2 ^ 45
  set t8 := 78164 * T 8 + c7; set r8 := t8 % 2 ^ 45; set c8 := t8 / 2 ^ 45
  set t9 := 78164 * T 9 + c8; set r9 := t9 % 2 ^ 44; set c9 := t9 / 2 ^ 44
  set f0 := r0 + c9; set o0 := f0 % 2 ^ 45; set o1 := r1 + f0 / 2 ^ 45
  set f5 := r5 + c4 + c9; set o5 := f5 % 2 ^ 45; set o6 := r6 + f5 / 2 ^ 45
  set td_mul : Lane10 := ![o0, o1, r2, r3, r4, o5, o6, r7, r8, r9]
  have hc4_lt : c4 < 2 ^ 18 := by omega
  have hc9_lt : c9 < 2 ^ 18 := by omega
  have htd_le : ∀ i : Fin 10, td_mul i ≤ 2 * p10Limbs i := fun i => by
    fin_cases i <;> simp [td_mul, p10Limbs] <;> omega
  have htd_b4 : Lane10Bound 4 (fun i => 2 * p10Limbs i - td_mul i) := fun i => by
    fin_cases i <;> simp [p10Limbs, limb10Width] <;> omega
  have htd_nat : lane10Nat td_mul + c9 * p448 = 78164 * lane10Nat T := by
    have hd0 : r0 + 2 ^ 45 * c0 = 78164 * T 0 := by omega
    have hd1 : r1 + 2 ^ 45 * c1 = 78164 * T 1 + c0 := by omega
    have hd2 : r2 + 2 ^ 45 * c2 = 78164 * T 2 + c1 := by omega
    have hd3 : r3 + 2 ^ 45 * c3 = 78164 * T 3 + c2 := by omega
    have hd4 : r4 + 2 ^ 44 * c4 = 78164 * T 4 + c3 := by omega
    have hd5 : r5 + 2 ^ 45 * c5 = 78164 * T 5 := by omega
    have hd6 : r6 + 2 ^ 45 * c6 = 78164 * T 6 + c5 := by omega
    have hd7 : r7 + 2 ^ 45 * c7 = 78164 * T 7 + c6 := by omega
    have hd8 : r8 + 2 ^ 45 * c8 = 78164 * T 8 + c7 := by omega
    have hd9 : r9 + 2 ^ 44 * c9 = 78164 * T 9 + c8 := by omega
    have hdf0 : o0 + 2 ^ 45 * (f0 / 2 ^ 45) = r0 + c9 := by omega
    have hdf5 : o5 + 2 ^ 45 * (f5 / 2 ^ 45) = r5 + c4 + c9 := by omega
    have ho1 : o1 = r1 + f0 / 2 ^ 45 := rfl
    have ho6 : o6 = r6 + f5 / 2 ^ 45 := rfl
    simp only [lane10Nat, td_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ho1, ho6]
    zify at hd0 hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8 hd9 hdf0 hdf5 ⊢
    have hpz : (p448 : Int) = 2 ^ 448 - 2 ^ 224 - 1 := by unfold p448; norm_num
    rw [hpz]
    linear_combination
      hdf0 + 2 ^ 224 * hdf5 +
      (hd0 + 2 ^ 45 * hd1 + 2 ^ 90 * hd2 + 2 ^ 135 * hd3 + 2 ^ 180 * hd4) +
      2 ^ 224 * (hd5 + 2 ^ 45 * hd6 + 2 ^ 90 * hd7 + 2 ^ 135 * hd8 + 2 ^ 180 * hd9)
  have htd_val : lane10Val (fun i => 2 * p10Limbs i - td_mul i) = 2 * dTw448F * lane10Val T := by
    have hsub : (fun i : Fin 10 => 2 * p10Limbs i - td_mul i) = lane10Sub 2 (fun _ => 0) td_mul := by
      funext i; simp [lane10Sub]
    rw [hsub, lane10Val_sub (by intro i; simpa using htd_le i)]
    have hz : lane10Val (fun _ => 0) = 0 := by simp [lane10Val, lane10Nat]
    have hcast : (lane10Nat td_mul : ZMod p448) = 78164 * lane10Val T := by
      have h := congrArg (Nat.cast : Nat → ZMod p448) htd_nat
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_self, mul_zero, add_zero] at h
      exact h
    rw [hz, zero_sub, lane10Val, hcast, dTw448F_eq]
    ring
  dsimp only [tw4_to_projective_niels_model]
  refine ⟨hmul_u64, hymx_b4, hypx_b4, htd_b4, hz2_b4, lane10Val_sub hYX_ge, lane10Val_add Y X,
    htd_val, by rw [lane10Val_add]; ring⟩

end rind.x86_64.curve448.Ifma
