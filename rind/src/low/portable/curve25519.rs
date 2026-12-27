// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! RFC 7748's ladder and RFC 8032's Edwards operations over fiat-crypto.
//! The extended point formulas use the twisted Edwards EFD's add-2008-hwcd-3
//! and dbl-2008-hwcd. Only verification operates on public, variable-time digits.

#[cfg_attr(rind_limb = "64", path = "../generic/fiat/curve25519_64.rs")]
#[cfg_attr(rind_limb = "32", path = "../generic/fiat/curve25519_32.rs")]
#[rustfmt::skip]
#[allow(
    clippy::all,
    clippy::allow_attributes,
    clippy::allow_attributes_without_reason,
    clippy::indexing_slicing,
    dead_code,
    trivial_numeric_casts,
    unreachable_pub,
    unused_mut,
    reason = "admin/import-fiat output indexes fixed arrays at constant offsets below their lengths"
)]
mod field;
#[cfg_attr(rind_limb = "64", path = "../generic/fiat/curve25519_scalar_64.rs")]
#[cfg_attr(rind_limb = "32", path = "../generic/fiat/curve25519_scalar_32.rs")]
#[rustfmt::skip]
#[allow(
    clippy::all,
    clippy::allow_attributes,
    clippy::allow_attributes_without_reason,
    clippy::indexing_slicing,
    dead_code,
    trivial_numeric_casts,
    unreachable_pub,
    unused_mut,
    reason = "admin/import-fiat output indexes fixed arrays at constant offsets below their lengths"
)]
mod scalar;
#[cfg(rind_limb = "64")]
#[path = "curve25519_tables_64.rs"]
mod tables;
#[cfg(rind_limb = "32")]
#[path = "curve25519_tables_32.rs"]
mod tables;

use field::{
    fiat_25519_add, fiat_25519_carry, fiat_25519_carry_mul, fiat_25519_carry_scmul_121666,
    fiat_25519_carry_square, fiat_25519_from_bytes, fiat_25519_loose_field_element as Loose,
    fiat_25519_opp, fiat_25519_sub, fiat_25519_tight_field_element as Tight, fiat_25519_to_bytes,
};
use scalar::{
    fiat_25519_scalar_add, fiat_25519_scalar_montgomery_domain_field_element as Mont,
    fiat_25519_scalar_mul,
};

use crate::low::ct::opaque;
use crate::low::public_naf;

#[cfg(rind_limb = "64")]
type Limb = u64;
#[cfg(rind_limb = "32")]
type Limb = u32;
#[cfg(rind_limb = "64")]
const N: usize = 5;
#[cfg(rind_limb = "32")]
const N: usize = 10;
#[cfg(rind_limb = "64")]
const S: usize = 4;
#[cfg(rind_limb = "32")]
const S: usize = 8;

const ZERO: Tight = Tight([0; N]);
const ONE: Tight = {
    let mut one = [0; N];
    one[0] = 1;
    Tight(one)
};

// Keep one copy of each unrolled fiat product across the ladder, comb and MSM.
#[inline(never)]
fn mul(x: &Loose, y: &Loose) -> Tight {
    let mut r = ZERO;
    fiat_25519_carry_mul(&mut r, x, y);
    r
}

#[inline(always)]
fn mul_tt(x: &Tight, y: &Tight) -> Tight {
    mul(&Loose(x.0), &Loose(y.0))
}

#[inline(never)]
fn sq(x: &Loose) -> Tight {
    let mut r = ZERO;
    fiat_25519_carry_square(&mut r, x);
    r
}

#[inline(always)]
fn sq_t(x: &Tight) -> Tight {
    sq(&Loose(x.0))
}

#[inline(always)]
fn add(x: &Tight, y: &Tight) -> Loose {
    let mut r = Loose([0; N]);
    fiat_25519_add(&mut r, x, y);
    r
}

#[inline(always)]
fn sub(x: &Tight, y: &Tight) -> Loose {
    let mut r = Loose([0; N]);
    fiat_25519_sub(&mut r, x, y);
    r
}

#[inline(always)]
fn carry(x: &Loose) -> Tight {
    let mut r = ZERO;
    fiat_25519_carry(&mut r, x);
    r
}

fn neg(x: &Tight) -> Tight {
    let mut r = Loose([0; N]);
    fiat_25519_opp(&mut r, x);
    carry(&r)
}

// These are `mid::util`'s `u64x4_to_little_endian` and
// `little_endian_to_u64x4`, which `low` cannot call, character for
// character, so that `proofs/Rind/Portable/Curve25519/Field.lean` proves them
// the same functions and reuses those functions' proofs: the zip of a mutable
// iterator they replace, Aeneas translates through backward functions no proof
// here reasons about.
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "i < 4, so (i + 1) * 8 <= 32"
)]
pub(crate) fn to_bytes(v: &[u64; 4]) -> [u8; 32] {
    let mut r = [0u8; 4 * 8];
    for (i, word) in v.iter().enumerate() {
        r[i * 8..(i + 1) * 8].copy_from_slice(&word.to_le_bytes());
    }
    r
}

// `as_chunks` here would no longer be `mid::util`'s code.
#[expect(
    clippy::chunks_exact_to_as_chunks,
    reason = "keeps `mid::util`'s code, as the comment above says"
)]
#[expect(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    reason = "ir < 4, and each of the 8-byte chunks converts to [u8; 8]"
)]
pub(crate) fn from_bytes(b: &[u8; 32]) -> [u64; 4] {
    let mut r = [0; 4];
    for (ir, b) in (0..4).zip(b.chunks_exact(8)) {
        r[ir] = u64::from_le_bytes(b.try_into().unwrap());
    }
    r
}

/// The words' 255 low bits, as RFC 7748 masks a point's top bit.
fn from_words(w: &[u64; 4]) -> Tight {
    let mut b = to_bytes(w);
    b[31] &= 0x7f;
    let mut r = ZERO;
    fiat_25519_from_bytes(&mut r, &b);
    r
}

/// The value's four words, reduced.
fn to_words(x: &Tight) -> [u64; 4] {
    let mut b = [0u8; 32];
    fiat_25519_to_bytes(&mut b, x);
    from_bytes(&b)
}

/// `x^(2^n)`, for `n` at least one.
#[expect(
    clippy::arithmetic_side_effects,
    reason = "i increases only while below n"
)]
fn sq_n(x: &Tight, n: usize) -> Tight {
    let mut r = sq_t(x);
    let mut i = 1;
    while i < n {
        r = sq_t(&r);
        i += 1;
    }
    r
}

/// `(x^(2^250 - 1), x^11)`.
fn pow_2_250_1(x: &Tight) -> (Tight, Tight) {
    let x2 = sq_t(x);
    let x9 = mul_tt(x, &sq_n(&x2, 2));
    let x11 = mul_tt(&x2, &x9);
    let e5 = mul_tt(&x9, &sq_t(&x11));
    let e10 = mul_tt(&sq_n(&e5, 5), &e5);
    let e20 = mul_tt(&sq_n(&e10, 10), &e10);
    let e40 = mul_tt(&sq_n(&e20, 20), &e20);
    let e50 = mul_tt(&sq_n(&e40, 10), &e10);
    let e100 = mul_tt(&sq_n(&e50, 50), &e50);
    let e200 = mul_tt(&sq_n(&e100, 100), &e100);
    (mul_tt(&sq_n(&e200, 50), &e50), x11)
}

/// `x^(p - 2)`.
fn invert(x: &Tight) -> Tight {
    let (e250, x11) = pow_2_250_1(x);
    mul_tt(&sq_n(&e250, 5), &x11)
}

/// `x^((p - 5) / 8)`.
fn pow_p58(x: &Tight) -> Tight {
    let (e250, _) = pow_2_250_1(x);
    mul_tt(&sq_n(&e250, 2), x)
}

/// Swaps where `bit` is one.
#[inline(always)]
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "i < N for both N-limb field elements"
)]
fn cswap(bit: u8, x: &mut Tight, y: &mut Tight) {
    let mask = opaque(Limb::MIN.wrapping_sub(bit as Limb));
    let mut i = 0;
    while i < N {
        let t = mask & (x.0[i] ^ y.0[i]);
        x.0[i] ^= t;
        y.0[i] ^= t;
        i += 1;
    }
}

fn clamp(scalar: &[u64; 4]) -> [u64; 4] {
    [
        scalar[0] & !7,
        scalar[1],
        scalar[2],
        (scalar[3] & (u64::MAX >> 1)) | (1 << 62),
    ]
}

#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "pos decreases from 255 while positive, so pos / 64 < 4"
)]
pub(crate) fn curve25519_x25519(res: &mut [u64; 4], scalar: &[u64; 4], point: &[u64; 4]) {
    let k = clamp(scalar);
    let x1 = from_words(point);
    let (mut x2, mut z2, mut x3, mut z3) = (ONE, ZERO, x1, ONE);
    let mut swap = 0;
    let mut pos = 255;
    while pos > 0 {
        pos -= 1;
        let b = ((k[pos / 64] >> (pos % 64)) & 1) as u8;
        cswap(swap ^ b, &mut x2, &mut x3);
        cswap(swap ^ b, &mut z2, &mut z3);
        swap = b;

        let d = sub(&x3, &z3);
        let b = sub(&x2, &z2);
        let a = add(&x2, &z2);
        let c = add(&x3, &z3);
        let da = mul(&d, &a);
        let cb = mul(&c, &b);
        let bb = sq(&b);
        let aa = sq(&a);
        x3 = sq(&add(&da, &cb));
        z3 = mul(&Loose(x1.0), &Loose(sq(&sub(&da, &cb)).0));
        x2 = mul_tt(&aa, &bb);
        let e = sub(&aa, &bb);
        let mut e24 = ZERO;
        fiat_25519_carry_scmul_121666(&mut e24, &e);
        z2 = mul(&e, &add(&bb, &e24));
    }
    cswap(swap, &mut x2, &mut x3);
    cswap(swap, &mut z2, &mut z3);
    *res = to_words(&mul_tt(&x2, &invert(&z2)));
}

/// A point in extended coordinates.
#[derive(Clone, Copy)]
struct Extended {
    x: Tight,
    y: Tight,
    z: Tight,
    t: Tight,
}

/// A point `(X, Y, Z)`.
#[derive(Clone, Copy)]
struct Projective {
    x: Tight,
    y: Tight,
    z: Tight,
}

/// `(X : Z, Y : T)`, what an addition or a doubling gives.
struct Completed {
    x: Loose,
    y: Loose,
    z: Loose,
    t: Loose,
}

/// `(Y + X, Y - X, Z, 2dXY)`.
#[derive(Clone, Copy)]
struct Cached {
    yplusx: Loose,
    yminusx: Loose,
    z: Tight,
    t2d: Tight,
}

/// `(y + x, y - x, 2dxy)`.
#[derive(Clone, Copy)]
struct Affine {
    yplusx: Tight,
    yminusx: Tight,
    xy2d: Tight,
}

impl Completed {
    fn projective(&self) -> Projective {
        Projective {
            x: mul(&self.x, &self.t),
            y: mul(&self.y, &self.z),
            z: mul(&self.z, &self.t),
        }
    }

    fn extended(&self) -> Extended {
        Extended {
            x: mul(&self.x, &self.t),
            y: mul(&self.y, &self.z),
            z: mul(&self.z, &self.t),
            t: mul(&self.x, &self.y),
        }
    }
}

#[inline(never)]
fn double(p: &Projective) -> Completed {
    let xx = sq_t(&p.x);
    let yy = sq_t(&p.y);
    let zz = sq_t(&p.z);
    let zz2 = carry(&add(&zz, &zz));
    let s = sq(&add(&p.x, &p.y));
    let y = add(&yy, &xx);
    let z = sub(&yy, &xx);
    Completed {
        x: sub(&s, &carry(&y)),
        t: sub(&zz2, &carry(&z)),
        y,
        z,
    }
}

impl Extended {
    fn projective(&self) -> Projective {
        Projective {
            x: self.x,
            y: self.y,
            z: self.z,
        }
    }

    fn cached(&self) -> Cached {
        Cached {
            yplusx: add(&self.y, &self.x),
            yminusx: sub(&self.y, &self.x),
            z: self.z,
            t2d: mul_tt(&self.t, &tables::D2),
        }
    }

    fn add_affine(&self, q: &Affine) -> Completed {
        let pp = mul(&add(&self.y, &self.x), &Loose(q.yplusx.0));
        let mm = mul(&sub(&self.y, &self.x), &Loose(q.yminusx.0));
        let t = mul_tt(&self.t, &q.xy2d);
        let z2 = carry(&add(&self.z, &self.z));
        Completed {
            x: sub(&pp, &mm),
            y: add(&pp, &mm),
            z: add(&z2, &t),
            t: sub(&z2, &t),
        }
    }

    fn sub_affine(&self, q: &Affine) -> Completed {
        let pp = mul(&add(&self.y, &self.x), &Loose(q.yminusx.0));
        let mm = mul(&sub(&self.y, &self.x), &Loose(q.yplusx.0));
        let t = mul_tt(&self.t, &q.xy2d);
        let z2 = carry(&add(&self.z, &self.z));
        Completed {
            x: sub(&pp, &mm),
            y: add(&pp, &mm),
            z: sub(&z2, &t),
            t: add(&z2, &t),
        }
    }

    fn add_cached(&self, q: &Cached) -> Completed {
        let pp = mul(&add(&self.y, &self.x), &q.yplusx);
        let mm = mul(&sub(&self.y, &self.x), &q.yminusx);
        let t = mul_tt(&self.t, &q.t2d);
        let zz = mul_tt(&self.z, &q.z);
        let z2 = carry(&add(&zz, &zz));
        Completed {
            x: sub(&pp, &mm),
            y: add(&pp, &mm),
            z: add(&z2, &t),
            t: sub(&z2, &t),
        }
    }

    fn sub_cached(&self, q: &Cached) -> Completed {
        let pp = mul(&add(&self.y, &self.x), &q.yminusx);
        let mm = mul(&sub(&self.y, &self.x), &q.yplusx);
        let t = mul_tt(&self.t, &q.t2d);
        let zz = mul_tt(&self.z, &q.z);
        let z2 = carry(&add(&zz, &zz));
        Completed {
            x: sub(&pp, &mm),
            y: add(&pp, &mm),
            z: sub(&z2, &t),
            t: add(&z2, &t),
        }
    }
}

const IDENTITY: Extended = Extended {
    x: ZERO,
    y: ONE,
    z: ONE,
    t: ZERO,
};

#[inline(always)]
fn affine(row: &[Limb; 3 * N]) -> Affine {
    let mut q = Affine {
        yplusx: ZERO,
        yminusx: ZERO,
        xy2d: ZERO,
    };
    q.yplusx.0.copy_from_slice(&row[..N]);
    q.yminusx.0.copy_from_slice(&row[N..2 * N]);
    q.xy2d.0.copy_from_slice(&row[2 * N..]);
    q
}

/// `[digit * 256^block]B` for a secret digit from -8 to 8, reading every
/// entry of the block.
#[inline(never)]
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "block < 32, each block has 8 rows of 3*N limbs, j < 8 and i < 3*N or N"
)]
fn select(block: usize, digit: i8) -> Affine {
    let sign = (digit >> 7) as u8;
    let magnitude = ((digit as u8) ^ sign).wrapping_sub(sign);
    let mut row = [Limb::MIN; 3 * N];
    // The identity is (1, 1, 0).
    let zero = opaque(is_equal(magnitude, 0));
    row[0] = zero & 1;
    row[N] = zero & 1;
    // Only the public block number selects a chunk. Four blocks per
    // static keep Aeneas's array literals within Lean's elaboration limits.
    let entries = {
        let chunk = block / 4;
        let base = (block % 4) * 8 * 3 * N;
        match chunk {
            0 => &tables::COMB_0[base..base + 8 * 3 * N],
            1 => &tables::COMB_1[base..base + 8 * 3 * N],
            2 => &tables::COMB_2[base..base + 8 * 3 * N],
            3 => &tables::COMB_3[base..base + 8 * 3 * N],
            4 => &tables::COMB_4[base..base + 8 * 3 * N],
            5 => &tables::COMB_5[base..base + 8 * 3 * N],
            6 => &tables::COMB_6[base..base + 8 * 3 * N],
            _ => &tables::COMB_7[base..base + 8 * 3 * N],
        }
    };
    let mut j = 0;
    while j < 8 {
        let mask = opaque(is_equal(magnitude, j as u8 + 1));
        let entry = &entries[j * 3 * N..(j + 1) * 3 * N];
        let mut i = 0;
        while i < 3 * N {
            row[i] |= entry[i] & mask;
            i += 1;
        }
        j += 1;
    }
    let mut q = affine(&row);
    let negated = neg(&q.xy2d);
    let mask = opaque(Limb::MIN.wrapping_sub((sign & 1) as Limb));
    let mut i = 0;
    while i < N {
        let t = mask & (q.yplusx.0[i] ^ q.yminusx.0[i]);
        q.yplusx.0[i] ^= t;
        q.yminusx.0[i] ^= t;
        q.xy2d.0[i] ^= mask & (q.xy2d.0[i] ^ negated.0[i]);
        i += 1;
    }
    q
}

/// All ones where `x == y`, else zero.
#[inline(always)]
fn is_equal(x: u8, y: u8) -> Limb {
    let d = opaque((x ^ y) as Limb);
    Limb::MIN.wrapping_sub(d.wrapping_sub(1) >> (Limb::BITS - 1))
}

/// `k < 2^255` in 64 digits from -8 to 8, base 16.
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "i < 64 and i / 16 < 4, carry propagation stops at i = 62"
)]
fn radix16(k: &[u64; 4]) -> [i8; 64] {
    let mut e = [0i8; 64];
    let mut i = 0;
    while i < 64 {
        e[i] = ((k[i / 16] >> (4 * (i % 16))) & 15) as i8;
        i += 1;
    }
    let mut i = 0;
    while i < 63 {
        let c = e[i].wrapping_add(8) >> 4;
        e[i] = e[i].wrapping_sub(c << 4);
        e[i + 1] = e[i + 1].wrapping_add(c);
        i += 1;
    }
    e
}

/// `[k]B` for `k < 2^255`.
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "i < 32, so 2*i and 2*i+1 are below 64"
)]
fn base_mul(k: &[u64; 4]) -> Extended {
    let e = radix16(k);
    let mut p = IDENTITY;
    let mut i = 0;
    while i < 32 {
        p = p.add_affine(&select(i, e[2 * i + 1])).extended();
        i += 1;
    }
    let mut q = double(&p.projective()).projective();
    q = double(&q).projective();
    q = double(&q).projective();
    p = double(&q).extended();
    let mut i = 0;
    while i < 32 {
        p = p.add_affine(&select(i, e[2 * i])).extended();
        i += 1;
    }
    p
}

pub(crate) fn curve25519_x25519base(res: &mut [u64; 4], scalar: &[u64; 4]) {
    let p = base_mul(&clamp(scalar));
    let n = add(&p.z, &p.y);
    let d = carry(&sub(&p.z, &p.y));
    *res = to_words(&mul(&n, &Loose(invert(&d).0)));
}

/// Computes `[scalar]B` for `scalar < 2^255`.
pub(crate) fn edwards25519_scalarmulbase(res: &mut [u64; 8], scalar: &[u64; 4]) {
    let p = base_mul(scalar);
    let zi = invert(&p.z);
    res[..4].copy_from_slice(&to_words(&mul_tt(&p.x, &zi)));
    res[4..].copy_from_slice(&to_words(&mul_tt(&p.y, &zi)));
}

/// Decodes a public encoding as RFC 8032 5.1.3 does, false if it is none.
pub(crate) fn edwards25519_decode(res: &mut [u64; 8], bytes: &[u8; 32]) -> bool {
    let mut w = from_bytes(bytes);
    let sign = w[3] >> 63;
    w[3] &= u64::MAX >> 1;
    let y = from_words(&w);
    if to_words(&y) != w {
        return false;
    }
    let yy = sq_t(&y);
    let u = carry(&sub(&yy, &ONE));
    let v = carry(&add(&mul_tt(&yy, &tables::D), &ONE));
    // x = u v^3 (u v^7)^((p - 5) / 8)
    let v3 = mul_tt(&sq_t(&v), &v);
    let uv3 = mul_tt(&u, &v3);
    let uv7 = mul_tt(&uv3, &sq_t(&sq_t(&v)));
    let mut x = mul_tt(&uv3, &pow_p58(&uv7));
    let vxx = to_words(&mul_tt(&v, &sq_t(&x)));
    if vxx != to_words(&u) {
        if vxx != to_words(&neg(&u)) {
            return false;
        }
        x = mul_tt(&x, &tables::SQRT_M1);
    }
    let mut xw = to_words(&x);
    if xw == [0; 4] && sign == 1 {
        return false;
    }
    if xw[0] & 1 != sign {
        xw = to_words(&neg(&x));
    }
    res[..4].copy_from_slice(&xw);
    res[4..].copy_from_slice(&w);
    true
}

fn word4(x: &[u64]) -> [u64; 4] {
    let mut w = [0; 4];
    w.copy_from_slice(x);
    w
}

/// `[base]B + [scalars[0]]points[0] + [scalars[1]]points[1]`, public inputs.
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "top returns at most 257 and i is decremented before indexing"
)]
pub(crate) fn edwards25519_msm(
    res: &mut [u64; 12],
    base: &[u64; 4],
    scalars: &[[u64; 4]; 2],
    points: &[[u64; 16]; 2],
) {
    let nafs = non_adjacent_forms(base, scalars);
    let table0 = odd_multiples(&points[0]);
    let table1 = odd_multiples(&points[1]);

    let mut i = top(&nafs);
    let mut acc = IDENTITY.projective();
    while i > 0 {
        i -= 1;
        let mut c = double(&acc);
        c = add_affine_digit(c, &tables::BASE, nafs[0][i]);
        c = add_affine_digit(c, &tables::BASE128, nafs[1][i]);
        c = add_cached_digit(c, &table0, nafs[2][i]);
        c = add_cached_digit(c, &table1, nafs[3][i]);
        acc = c.projective();
    }
    res[..4].copy_from_slice(&to_words(&acc.x));
    res[4..8].copy_from_slice(&to_words(&acc.y));
    res[8..].copy_from_slice(&to_words(&acc.z));
}

#[inline(never)]
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "width-8 NAF has magnitude at most 127, so i < 64 and the row fits"
)]
fn add_affine_digit(c: Completed, table: &[Limb; 64 * 3 * N], digit: i8) -> Completed {
    if digit == 0 {
        return c;
    }
    let i = usize::from(digit.unsigned_abs() / 2);
    let mut row = [0; 3 * N];
    row.copy_from_slice(&table[i * 3 * N..(i + 1) * 3 * N]);
    let q = affine(&row);
    if digit > 0 {
        c.extended().add_affine(&q)
    } else {
        c.extended().sub_affine(&q)
    }
}

#[inline(never)]
#[expect(
    clippy::indexing_slicing,
    reason = "width-5 NAF has magnitude at most 15, so the index is below 8"
)]
fn add_cached_digit(c: Completed, table: &[Cached; 8], digit: i8) -> Completed {
    if digit == 0 {
        return c;
    }
    let q = &table[usize::from(digit.unsigned_abs() / 2)];
    if digit > 0 {
        c.extended().add_cached(q)
    } else {
        c.extended().sub_cached(q)
    }
}

fn non_adjacent_forms(base: &[u64; 4], scalars: &[[u64; 4]; 2]) -> [[i8; 257]; 4] {
    let mut nafs = [[0i8; 257]; 4];
    public_naf::<8>(&base[..2], &mut nafs[0][..129]);
    public_naf::<8>(&base[2..], &mut nafs[1][..129]);
    scalar_naf(&scalars[0], &mut nafs[2]);
    scalar_naf(&scalars[1], &mut nafs[3]);
    nafs
}

/// One past the highest nonzero digit of any form.
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "i < 257 for each form and i+1 <= 257"
)]
fn top(nafs: &[[i8; 257]; 4]) -> usize {
    for i in (0..257).rev() {
        if nafs[0][i] != 0 || nafs[1][i] != 0 || nafs[2][i] != 0 || nafs[3][i] != 0 {
            return i + 1;
        }
    }
    0
}

#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "1 <= words <= 4, so 64*words+1 <= 257"
)]
fn scalar_naf(k: &[u64; 4], digits: &mut [i8; 257]) {
    let words = if k[3] != 0 {
        4
    } else if k[2] != 0 {
        3
    } else if k[1] != 0 {
        2
    } else {
        1
    };
    public_naf::<5>(&k[..words], &mut digits[..64 * words + 1]);
}

#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "1 <= i < 8 for both table indices"
)]
fn odd_multiples(p: &[u64; 16]) -> [Cached; 8] {
    let p = Extended {
        x: from_words(&word4(&p[..4])),
        y: from_words(&word4(&p[4..8])),
        z: from_words(&word4(&p[8..12])),
        t: from_words(&word4(&p[12..])),
    };
    let twice = double(&p.projective()).extended();
    let mut table = [p.cached(); 8];
    let mut i = 1;
    while i < 8 {
        table[i] = twice.add_cached(&table[i - 1]).extended().cached();
        i += 1;
    }
    table
}

pub(crate) fn bignum_mul_p25519(z: &mut [u64; 4], x: &[u64; 4], y: &[u64; 4]) {
    *z = to_words(&mul_tt(&from_words(x), &from_words(y)));
}

pub(crate) fn bignum_neg_p25519(z: &mut [u64; 4], x: &[u64; 4]) {
    *z = to_words(&neg(&from_words(x)));
}

#[cfg(rind_limb = "64")]
fn mont(x: &[u64; 4]) -> Mont {
    Mont(*x)
}
#[cfg(rind_limb = "32")]
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "i < 4 so 2*i+1 < 8"
)]
fn mont(x: &[u64; 4]) -> Mont {
    let mut r = [0u32; S];
    let mut i = 0;
    while i < 4 {
        r[2 * i] = x[i] as u32;
        r[2 * i + 1] = (x[i] >> 32) as u32;
        i += 1;
    }
    Mont(r)
}
#[cfg(rind_limb = "64")]
fn unmont(x: &Mont) -> [u64; 4] {
    x.0
}
#[cfg(rind_limb = "32")]
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "i < 4 so 2*i+1 < 8"
)]
fn unmont(x: &Mont) -> [u64; 4] {
    let mut r = [0u64; 4];
    let mut i = 0;
    while i < 4 {
        r[i] = x.0[2 * i] as u64 | (x.0[2 * i + 1] as u64) << 32;
        i += 1;
    }
    r
}

/// `x y / R mod L`, for `x, y < L`.
fn mont_mul(x: &Mont, y: &Mont) -> Mont {
    let mut r = Mont([0; S]);
    fiat_25519_scalar_mul(&mut r, x, y);
    r
}

fn mont_add(x: &Mont, y: &Mont) -> Mont {
    let mut r = Mont([0; S]);
    fiat_25519_scalar_add(&mut r, x, y);
    r
}

/// `x mod L`, from its low 252 bits and the four above.
fn reduce4(x: &[u64; 4]) -> Mont {
    let lo = [x[0], x[1], x[2], x[3] & (u64::MAX >> 4)];
    let hi = [x[3] >> 60, 0, 0, 0];
    mont_add(&mont(&lo), &mont_mul(&mont(&hi), &mont(&tables::R_2_252)))
}

/// `z := x mod L`, by 252-bit digits, each below `L`.
pub(crate) fn bignum_mod_n25519(z: &mut [u64; 4], x: &[u64; 8]) {
    let lo = [x[0], x[1], x[2], x[3] & (u64::MAX >> 4)];
    let mid = [
        x[3] >> 60 | x[4] << 4,
        x[4] >> 60 | x[5] << 4,
        x[5] >> 60 | x[6] << 4,
        (x[6] >> 60 | x[7] << 4) & (u64::MAX >> 4),
    ];
    let hi = [x[7] >> 56, 0, 0, 0];
    let r = mont(&tables::R_2_252);
    let r = mont_add(
        &mont(&lo),
        &mont_mul(&mont_add(&mont(&mid), &mont_mul(&mont(&hi), &r)), &r),
    );
    *z = unmont(&r);
}

/// `z := (x y + c) mod L`.
pub(crate) fn bignum_madd_n25519(z: &mut [u64; 4], x: &[u64; 4], y: &[u64; 4], c: &[u64; 4]) {
    let x = mont_mul(&reduce4(x), &mont(&tables::R2));
    *z = unmont(&mont_add(&mont_mul(&x, &reduce4(y)), &reduce4(c)));
}

#[cfg(test)]
mod test;
