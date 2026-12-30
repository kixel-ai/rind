// Copyright 2013-2016 The OpenSSL Project Authors. All Rights Reserved.
// Copyright (c) 2012, Intel Corporation. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0

//! Exponentiation modulo a 1024-bit prime by aws-lc's RSAZ: Montgomery
//! products on AVX2 over 36 limbs of 29 bits, and a 5-bit fixed window whose
//! table entry is gathered by masking every entry.
//!
//! This ports aws-lc's `RSAZ_1024_mod_exp_avx2`, from `rsaz_exp.c` at the
//! commit `admin/import-aws-lc` names, over its `rsaz-avx2` assembly, which
//! Shay Gueron and Vlad Krasnov wrote for OpenSSL. aws-lc runs it for
//! RSA-2048's CRT on CPUs with AVX2 but without BMI2 and ADX, where it signed
//! 1.6 times as fast as rind's 4-bit window over `bn_mul4x_mont` and
//! `bn_sqr8x_mont`. With them, s2n-bignum's Karatsuba routines are faster,
//! as aws-lc's `mulx` ones are there.
//!
//! Lean proves the assembly for both products, scatter, gather and both
//! conversions in `proofs/Rind/X86_64/Rsaz*Proof.lean`. `RsazExp.lean`
//! proves their composition. Rind tests this path against the
//! 4-bit window, Wycheproof and aws-lc-rs. Each product is below `2m` given
//! inputs below `2m`, since `4m` is below RSAZ's `R` for any odd modulus
//! below 2^1024. aws-lc also asks for the top bit set.

use super::cpu::{HaveAvx2, HaveBmi2Adx};
use crate::low;

/// Proof that RSAZ is this CPU's fastest exponentiation for 1024-bit moduli:
/// it has AVX2, and lacks the BMI2 and ADX that the faster routines need, as
/// aws-lc's `rsaz_avx2_preferred` decides.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Rsaz(HaveAvx2);

impl Rsaz {
    pub(crate) fn check() -> Option<Self> {
        if HaveBmi2Adx::check().is_some() {
            return None;
        }
        // Not `map(Self)`, whose translation Lean cannot check, so `proofs/`
        // can prove RSA's private operation.
        let token = HaveAvx2::check()?;
        Some(Self(token))
    }

    /// `z = x^e mod m`, for an odd `m` and `x` below it, where `rr` is
    /// `2^2048 mod m` and `n0` is `-m^-1 mod 2^64`.
    ///
    /// The instruction trace and memory addresses depend on none of their
    /// values.
    #[inline(never)]
    pub(crate) fn mod_exp(
        self,
        z: &mut [u64; 16],
        x: &[u64; 16],
        e: &[u64; 16],
        m: &[u64; 16],
        rr: &[u64; 16],
        n0: u64,
    ) {
        // `vpmuludq` multiplies the secrets.
        let _mcdt = low::Mcdt::enter();
        mod_exp(self.0, z, x, e, m, rr, n0);
    }
}

/// A value in RSAZ's redundant form: 36 limbs of 29 bits, each in a word,
/// padded to 40. Products are almost Montgomery: below `2m`, not `m`.
type Red = [u64; 40];

/// `table[i]` for `i` below 32 is the base to the `i`, in RSAZ's Montgomery
/// form: two limbs to a word, in 9 rows of 32 entries, so a gather reads the
/// same rows whichever entry it takes.
#[repr(C, align(64))]
struct Table([u64; 32 * 18]);

/// The exponentiation's working, laid out as aws-lc's `storage`: `mod_exp`
/// uses the first slot for the modulus when it fits on one page.
#[repr(C, align(64))]
struct Storage {
    r0: Red,
    r1: Red,
    r2: Red,
    rr: Red,
    table: Table,
}

// Aeneas can translate the exponentiation when this target-specific address
// test stays behind one inlined helper. The check only chooses disjoint
// scratch slots and never depends on secret values.
#[inline(always)]
#[expect(
    clippy::arithmetic_side_effects,
    reason = "the masked address plus 320 is at most 4415"
)]
fn storage_crosses_page(storage: &Storage) -> bool {
    (&raw const *storage as usize & 4095) + 320 > 4095
}

/// 1 and 2^80 in RSAZ's form: limb 2 is `2^58`, times `2^22`.
static ONE: Red = limb(0, 1);
static TWO80: Red = limb(2, 1 << 22);

#[expect(
    clippy::indexing_slicing,
    reason = "only constants call it, whose evaluation fails to compile for i >= 40"
)]
const fn limb(i: usize, v: u64) -> Red {
    let mut r = [0; 40];
    r[i] = v;
    r
}

#[expect(
    clippy::arithmetic_side_effects,
    reason = "i <= 31, j doubles only below 32, bit decreases by 5 to 4, and bignum_cmp_lt returns 0 or 1"
)]
fn mod_exp(
    token: HaveAvx2,
    z: &mut [u64; 16],
    x: &[u64; 16],
    e: &[u64; 16],
    m: &[u64; 16],
    rr: &[u64; 16],
    n0: u64,
) {
    let mut storage = Storage {
        r0: [0; 40],
        r1: [0; 40],
        r2: [0; 40],
        rr: [0; 40],
        table: Table([0; 32 * 18]),
    };
    let crosses_page = storage_crosses_page(&storage);
    let Storage {
        r0,
        r1,
        r2,
        rr: r2_red,
        table,
    } = &mut storage;
    // As aws-lc does, keep the modulus from crossing a page, which slows the
    // routines' loads: it goes first unless that crosses one, and otherwise
    // third, which then cannot.
    let (m_red, result, base) = match crosses_page {
        true => (r2, r0, r1),
        false => (r0, r1, r2),
    };
    norm2red(token, m_red, m);
    norm2red(token, base, x);
    norm2red(token, r2_red, rr);
    let rsaz = Routines {
        token,
        m: m_red,
        n0,
    };

    // `rr` is R^2 for R = 2^1024; RSAZ's R is 2^(36 * 29) = 2^1044. This
    // takes it to 2^4096 / 2^1044 = 2^3052, then 2^3052 * 2^80 / 2^1044 =
    // 2^2088, RSAZ's R^2.
    rsaz.mul_self(r2_red);
    rsaz.mul_by(r2_red, &TWO80);

    // table[0] = 1, and table[1] = the base, each in Montgomery form.
    rsaz.mul(result, r2_red, &ONE);
    rsaz.mul_by(base, r2_red);
    scatter(token, table, result, 0);
    scatter(token, table, base, 1);
    // table[2^i] = table[2^(i-1)]^2.
    rsaz.sqr(result, base, 1);
    scatter(token, table, result, 2);
    let mut j = 4;
    while j < 32 {
        rsaz.sqr_by(result, 1);
        scatter(token, table, result, j);
        j *= 2;
    }
    // Each odd entry is the even one before times the base, and then each
    // entry at twice it is its square.
    let mut i = 3;
    while i < 32 {
        gather(token, result, table, i - 1);
        rsaz.mul_by(result, base);
        scatter(token, table, result, i);
        let mut j = 2 * i;
        while j < 32 {
            rsaz.sqr_by(result, 1);
            scatter(token, table, result, j);
            j *= 2;
        }
        i += 2;
    }

    // The top 5 bits, then each 5 below, then the last 4: 1024 bits.
    use super::mont_exp::bits;
    let mut bit = 1019;
    gather(token, result, table, bits(e, bit, 5) as u32);
    while bit > 4 {
        bit -= 5;
        rsaz.sqr_by(result, 5);
        gather(token, base, table, bits(e, bit, 5) as u32);
        rsaz.mul_by(result, base);
    }
    rsaz.sqr_by(result, 4);
    gather(token, base, table, bits(e, 0, 4) as u32);
    rsaz.mul_by(result, base);

    // Out of Montgomery form, which leaves it at most `m`.
    rsaz.mul_by(result, &ONE);
    let mut norm = [0; 16];
    red2norm(token, &mut norm, result);
    let ge = 1 - low::bignum_cmp_lt(&norm, m);
    low::bignum_optsub(z, &norm, m, ge);
}

/// The Montgomery products, modulo `m` in RSAZ's form, with `n0` as
/// `-m^-1 mod 2^64`.
struct Routines<'a> {
    token: HaveAvx2,
    m: &'a Red,
    n0: u64,
}

impl Routines<'_> {
    /// `r = a * b / R`.
    fn mul(&self, r: &mut Red, a: &Red, b: &Red) {
        mul_call(self.token, r, a, b, self.m, self.n0);
    }

    /// `r = r * b / R`.
    fn mul_by(&self, r: &mut Red, b: &Red) {
        mul_by_call(self.token, r, b, self.m, self.n0);
    }

    /// `r = r * r / R`.
    fn mul_self(&self, r: &mut Red) {
        mul_self_call(self.token, r, self.m, self.n0);
    }

    /// `r = a` squared `count` times, each over `R`.
    fn sqr(&self, r: &mut Red, a: &Red, count: i32) {
        // SAFETY: `mod_exp` passes a positive `count`.
        unsafe { sqr_call(self.token, r, a, self.m, self.n0, count) };
    }

    /// `r = r` squared `count` times, each over `R`.
    fn sqr_by(&self, r: &mut Red, count: i32) {
        // SAFETY: as `sqr`.
        unsafe { sqr_by_call(self.token, r, self.m, self.n0, count) };
    }
}

// Each wrapper is a single call that passes its own parameters, so that
// `admin/assembly-wrapper-bindings` can describe it to Lean.

fn mul_call(_: HaveAvx2, r: &mut Red, a: &Red, b: &Red, m: &Red, n0: u64) {
    // SAFETY: each pointer is to 40 words, which the routine reads and
    // writes; the token proves AVX2.
    unsafe {
        asm_call!(unsafe extern "sysv64" rsaz_1024_mul_avx2(r.as_mut_ptr(), a.as_ptr(), b.as_ptr(), m.as_ptr(), n0))
    }
}

fn mul_by_call(_: HaveAvx2, r: &mut Red, b: &Red, m: &Red, n0: u64) {
    let r = r.as_mut_ptr();
    // SAFETY: as `mul_call`, and the routine takes `a` as `r` too, as aws-lc
    // calls it.
    unsafe {
        asm_call!(unsafe extern "sysv64" rsaz_1024_mul_avx2(r, r, b.as_ptr(), m.as_ptr(), n0))
    }
}

fn mul_self_call(_: HaveAvx2, r: &mut Red, m: &Red, n0: u64) {
    let r = r.as_mut_ptr();
    // SAFETY: as `mul_by_call`, and the routine takes `b` as `r` too.
    unsafe { asm_call!(unsafe extern "sysv64" rsaz_1024_mul_avx2(r, r, r, m.as_ptr(), n0)) }
}

/// # Safety
///
/// `count` must be positive.
unsafe fn sqr_call(_: HaveAvx2, r: &mut Red, a: &Red, m: &Red, n0: u64, count: i32) {
    // SAFETY: as `mul_call`, and the caller ensures that `count` is positive.
    unsafe {
        asm_call!(unsafe extern "sysv64" rsaz_1024_sqr_avx2(r.as_mut_ptr(), a.as_ptr(), m.as_ptr(), n0, count))
    }
}

/// # Safety
///
/// `count` must be positive.
unsafe fn sqr_by_call(_: HaveAvx2, r: &mut Red, m: &Red, n0: u64, count: i32) {
    let r = r.as_mut_ptr();
    // SAFETY: as `sqr_call`, and the routine takes `a` as `r` too, as aws-lc
    // calls it.
    unsafe { asm_call!(unsafe extern "sysv64" rsaz_1024_sqr_avx2(r, r, m.as_ptr(), n0, count)) }
}

fn norm2red(_: HaveAvx2, red: &mut Red, norm: &[u64; 16]) {
    // SAFETY: reads 16 words and writes 40, and the token proves AVX2.
    unsafe {
        asm_call!(unsafe extern "sysv64" rsaz_1024_norm2red_avx2(red.as_mut_ptr(), norm.as_ptr()))
    }
}

fn red2norm(_: HaveAvx2, norm: &mut [u64; 16], red: &Red) {
    // SAFETY: reads 40 words and writes 16, and the token proves AVX2.
    unsafe {
        asm_call!(unsafe extern "sysv64" rsaz_1024_red2norm_avx2(norm.as_mut_ptr(), red.as_ptr()))
    }
}

/// Stores `val` as `table[i]`, for a public `i` below 32.
fn scatter(_: HaveAvx2, table: &mut Table, val: &Red, i: u32) {
    assert!(i < 32);
    // SAFETY: `i` is below 32, so the routine writes 16 bytes in each of the
    // table's 9 rows of 512, and it reads 36 words of `val`; the token proves
    // AVX2.
    unsafe {
        asm_call!(unsafe extern "sysv64" rsaz_1024_scatter5_avx2(table.0.as_mut_ptr(), val.as_ptr(), i))
    }
}

/// Loads `table[i]` into `val`, for a secret `i` below 32, reading every
/// entry.
fn gather(_: HaveAvx2, val: &mut Red, table: &Table, i: u32) {
    // SAFETY: the routine reads the whole 32-byte aligned table whatever `i`
    // is, and writes 40 words; the token proves AVX2.
    unsafe {
        asm_call!(unsafe extern "sysv64" rsaz_1024_gather5_avx2(val.as_mut_ptr(), table.0.as_ptr(), i))
    }
}

/// The limb mask, which the products load.
#[repr(C, align(64))]
struct AndMask([u64; 4]);

/// The scatter's permutation, then the gather's and its index increments,
/// which the gather reads as one: 32-byte aligned.
#[repr(C, align(64))]
struct ScatterPermd([u32; 40]);

static AND_MASK: AndMask = AndMask(include!("aws_lc/rsaz-avx2.and_mask.rs"));
static SCATTER_PERMD: ScatterPermd = ScatterPermd(include!("aws_lc/rsaz-avx2.scatter_permd.rs"));

// The routines take the System V ABI on every OS, since their text is
// aws-lc's ELF and Mach-O flavors, which read their arguments from its
// registers. Give routines with aligned loops their own Mach-O section so
// they keep the ELF entry alignment, which can exceed the loop alignment.

macro_rules! rsaz_routine {
    ($(@apple($section:literal, $align:literal))? $name:ident ($($arg:ident: $ty:ty),*) $(, $table:ident = $sym:ident)*) => {
        $(#[cfg_attr(target_vendor = "apple", unsafe(link_section = $section))])?
        #[unsafe(naked)]
        unsafe extern "sysv64" fn $name($($arg: $ty),*) {
            #[cfg(not(target_vendor = "apple"))]
            core::arch::naked_asm!(
                include_str!(concat!("aws_lc/", stringify!($name), ".linux.s")),
                $($table = sym $sym,)*
                options(att_syntax)
            );
            #[cfg(target_vendor = "apple")]
            core::arch::naked_asm!(
                $($align,)?
                include_str!(concat!("aws_lc/", stringify!($name), ".apple.s")),
                $($table = sym $sym,)*
                options(att_syntax)
            );
        }
    };
}

rsaz_routine!(@apple("__TEXT,__text_sqr_z", ".p2align 6") rsaz_1024_sqr_avx2(r: *mut u64, a: *const u64, m: *const u64, n0: u64, count: i32), and_mask = AND_MASK);
rsaz_routine!(@apple("__TEXT,__text_mul_z", ".p2align 6") rsaz_1024_mul_avx2(r: *mut u64, a: *const u64, b: *const u64, m: *const u64, n0: u64), and_mask = AND_MASK);
rsaz_routine!(rsaz_1024_norm2red_avx2(red: *mut u64, norm: *const u64));
rsaz_routine!(rsaz_1024_red2norm_avx2(norm: *mut u64, red: *const u64));
rsaz_routine!(@apple("__TEXT,__text_scatter5", ".p2align 5") rsaz_1024_scatter5_avx2(table: *mut u64, val: *const u64, i: u32), scatter_permd = SCATTER_PERMD);
rsaz_routine!(rsaz_1024_gather5_avx2(val: *mut u64, table: *const u64, i: u32), scatter_permd = SCATTER_PERMD);

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;
    use crate::low::PosInt;
    use crate::test::bignum::{below, mod_exp_vectors, modulus, words};

    /// `x^e mod m` by RSAZ, and by the exponentiation the other CPUs run.
    fn both(token: HaveAvx2, x: &[u64; 16], e: &[u64; 16], m: &[u64; 16]) -> [[u64; 16]; 2] {
        let int = |words: &[u64; 16]| PosInt::<16>::from_words(words).unwrap();
        let words = |int: &PosInt<16>| -> [u64; 16] { int.as_words().try_into().unwrap() };
        let (n, x_int, mut e_int) = (int(m), int(x), int(e));
        // As wide as RSAZ takes it, which the other needs for zero.
        e_int.expand(&n);
        let rr = n.montifier();
        let n0 = n.mont_neg_inverse();
        let one = n.fixed_one().mont_mul(&rr, &n, n0);
        let want = x_int
            .to_montgomery(&rr, &n)
            .mont_exp(one, &e_int, &n, n0)
            .from_montgomery(&n);

        let mut got = [0; 16];
        Rsaz(token).mod_exp(&mut got, x, e, m, &words(&rr), n0);
        [got, words(&want)]
    }

    /// A 1024-bit modulus of 29-bit limbs, RSAZ's own, or of words, a base
    /// below it, and an exponent of edge words from one word wide to
    /// sixteen.
    fn operands() -> impl Strategy<Value = ([u64; 16], [u64; 16], [u64; 16])> {
        prop_oneof![Just(29), Just(64)]
            .prop_flat_map(|bits| {
                modulus(bits, 16).prop_flat_map(move |m| (Just(m.clone()), below(bits, m)))
            })
            .prop_flat_map(|(m, x)| (Just(m), Just(x), words(1, 16)))
            .prop_map(|(m, x, mut e)| {
                e.resize(16, 0);
                let array = |v: Vec<u64>| -> [u64; 16] { v.try_into().unwrap() };
                (array(m), array(x), array(e))
            })
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(32))]

        // Only CPUs without ADX run RSAZ, so on any with AVX2 this checks it
        // against the exponentiation the others run.
        #[test]
        fn matches_mont_exp((m, x, e) in operands()) {
            if let Some(token) = HaveAvx2::check() {
                let [got, want] = both(token, &x, &e, &m);
                prop_assert_eq!(got, want);
            }
        }
    }

    #[test]
    fn aws_lc_mod_exp() {
        let Some(token) = HaveAvx2::check() else {
            return;
        };
        let mut ran = 0;
        for v in mod_exp_vectors() {
            if v.m.len() != 16 || v.e.len() > 16 {
                continue;
            }
            let array = |v: &[u64]| -> [u64; 16] {
                let mut a = [0; 16];
                a[..v.len()].copy_from_slice(v);
                a
            };
            let [got, _] = both(token, &array(&v.a), &array(&v.e), &array(&v.m));
            assert_eq!(got[..], v.want[..], "{}", v.at);
            ran += 1;
        }
        assert!(ran > 0);
    }
}
