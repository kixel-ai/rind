// Copyright (c) 1998-2005 The OpenSSL Project.  All rights reserved.
// SPDX-License-Identifier: Apache-2.0

//! Exponentiation modulo an odd `m` in Montgomery form, by a 5-bit fixed
//! window whose table entry is gathered by reading every entry.
//!
//! This ports the `OPENSSL_BN_ASM_MONT5` branch of aws-lc's
//! `BN_mod_exp_mont_consttime`, from `exponentiation.c` at the commit
//! `admin/import-aws-lc` names, over its `x86_64-mont5` assembly. Per width
//! in words, from GitHub bench runs
//! 41401212831 and 41401209714, RSA signing on the same CPU before and
//! after:
//!
//! - A multiple of eight but 16 and 32 with BMI2 and ADX: `bn_power5` squares
//!   five times and multiplies by the gathered entry in one call, whose
//!   products skip the full reduction and copy that each `bn_sqr8x_mont`
//!   makes. It runs in place of Graviola's gather and rind's proven
//!   `bn_sqr8x_mont`, `bn_sqrx8x_mont`, `bn_mul4x_mont`, and `bn_mulx4x_mont`,
//!   though it squares through the same proven `bn_sqr8x_internal` and
//!   `bn_sqrx8x_internal`. It saved 7-8% on Zen 3 without ADX or AVX2, and
//!   0.2-2% with them on Zen 5. Its `bn_powerx5` form runs only where the
//!   CPU has BMI1 as well as BMI2 and ADX, since its postprocessing masks
//!   with BMI1's `andn`; elsewhere `bn_power5` does.
//! - Otherwise: s2n-bignum's verified products, Karatsuba at 16 and 32 words
//!   with BMI2 and ADX, by rind's `mont_sqr` and `mont_mul`. `bn_powerx5`
//!   trailed Karatsuba by 13% at 16 words on Zen 5 and 1% at 32 on an
//!   i7-8700, and led by 6% at 16 there; with the AVX2 gather below, it
//!   trailed by 4-9% at 16 on Zen 3. Each entry is gathered with AVX2 by
//!   rind's own masking of all 32, 8 to 9 times as fast as s2n-bignum's
//!   verified scalar `bignum_copy_row_from_table` on Zen 3 and an i7-8700,
//!   where it spent a fifth of a 16-word exponentiation; without AVX2, by
//!   `bignum_copy_row_from_table`. aws-lc's `bn_gather5` saved at most 5% at
//!   17 and 20 words, and its `bn_mul_mont_gather5` jumps into its routine
//!   for a multiple of eight, so it can't be carried alone.
//!
//! `bn_powerx5` is rind's structured copy of aws-lc's, which
//! `proofs/Rind/X86_64/Powerx5Proof.lean` proves, with its multiplication
//! `bn_mulx4x_internal` (`Mulx4xiProof.lean`): its squares run the proven
//! `bn_sqrx8x_internal` and `bn_postx4x_internal`. `bn_power5` is likewise
//! rind's structured copy of aws-lc's, which `Power5Proof.lean` proves, with
//! its multiplication `bn_mul4x_internal` (`Mul4xiProof.lean`): its squares
//! run the proven `bn_sqr8x_internal` and `bn_post4x_internal`.
//! `bn_power5`'s and `bn_powerx5`'s own multiplications, reductions, and
//! gathers are tested against s2n-bignum's row-copy routine, Wycheproof, and
//! aws-lc-rs. The shared AVX2 row-copy routine has the same row contract as
//! s2n-bignum's audited implementation. `bn_power5`'s
//! products are almost Montgomery: below `R`, not `m`, given inputs below
//! `R`. The final multiply takes the reduced Montgomery one first, so
//! its input product is below `m * R`, as Montgomery reduction requires.

use alloc::vec::Vec;

use super::bignum_copy_row_from_table::bignum_copy_row_from_table;
use super::bignum_copy_row_from_table_avx2::copy_row;
use super::cpu::{HaveAvx2, HaveBmi1Bmi2Adx, HaveBmi2Adx};
use super::mont::{mont_mul, mont_sqr};
use crate::low;

/// Word `j` of each of the 32 powers, as `bn_scatter5` lays out the table, so
/// a gather reads the same rows whichever power it takes.
#[derive(Clone, Copy)]
#[repr(C, align(64))]
struct Row([u64; 32]);

// SAFETY: integers only.
unsafe impl low::Zeroable for Row {}

/// `z = x^e` in Montgomery form modulo `m`, for `x` and `one`, which is
/// `R mod m`, in Montgomery form below `m`, where `n0` is `-m^-1 mod 2^64`.
///
/// The instruction trace and memory addresses depend only on the lengths of
/// `e` and `m`.
pub(crate) fn mont_exp(z: &mut [u64], x: &[u64], one: &[u64], e: &[u64], m: &[u64], n0: u64) {
    mont_exp_by(z, x, one, e, m, n0, HaveBmi2Adx::check());
}

/// The widest modulus, in words, whose powers go on the stack: an RSA-4096
/// key's primes, which take 8.5 KiB.
const STACK_WORDS: usize = 32;

/// `mont_exp` by `mulx`, `adcx`, and `adox` given the proof of BMI2 and ADX.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "k is at most a PosInt's few hundred words, so 34 * w fits in usize, and k <= STACK_WORDS, \
              a multiple of 4, bounds w by it"
)]
fn mont_exp_by(
    z: &mut [u64],
    x: &[u64],
    one: &[u64],
    e: &[u64],
    m: &[u64],
    n0: u64,
    adx: Option<HaveBmi2Adx>,
) {
    let k = m.len();
    assert!(k >= 1 && z.len() == k && x.len() == k && one.len() == k);
    // Each row of the powers takes `w` words, `k` rounded up to whole AVX2
    // vectors, so the gather loads none partly, and two rows of scratch follow.
    let w = k.next_multiple_of(4);
    if k <= STACK_WORDS {
        let mut stack = [0; 34 * STACK_WORDS];
        mont_exp_in(z, x, one, e, m, n0, adx, &mut stack[..34 * w]);
    } else {
        let mut heap = alloc::vec![0; 34 * w];
        mont_exp_in(z, x, one, e, m, n0, adx, &mut heap);
        // The powers of a secret base, on the heap.
        low::zeroise(&mut heap);
    }
}

/// `mont_exp_by` in `room`, 34 rows of `m.len()` words, each rounded up to a
/// multiple of four, whose contents it does not read before writing.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    clippy::too_many_arguments,
    reason = "k and e.len() are at most a PosInt's few hundred words, so 32 * w and 64 * e.len() fit in usize; \
              each slice is k <= w words within one of the 32 rows; lsb > 0 is a multiple of 5 before each \
              subtraction; and bignum_cmp_lt returns 0 or 1"
)]
fn mont_exp_in(
    z: &mut [u64],
    x: &[u64],
    one: &[u64],
    e: &[u64],
    m: &[u64],
    n0: u64,
    adx: Option<HaveBmi2Adx>,
    room: &mut [u64],
) {
    let k = m.len();
    let Some(top) = (e.len() * 64).checked_sub(1) else {
        z.copy_from_slice(one);
        return;
    };

    // `powers` holds `x^i` at row `i`: each even power squares its half, and
    // each odd one multiplies the power below it by `x`.
    let w = k.next_multiple_of(4);
    let (powers, scratch) = room.split_at_mut(32 * w);
    let (spare, term) = scratch.split_at_mut(w);
    let spare = &mut spare[..k];
    powers[..k].copy_from_slice(one);
    powers[w..w + k].copy_from_slice(x);
    // Rows are sliced inline, not by a closure, which Aeneas cannot
    // translate, so `proofs/` can prove RSA's private operation.
    for i in 2..32 {
        let (done, rest) = powers.split_at_mut(i * w);
        match i % 2 {
            0 => mont_sqr(&mut rest[..k], &done[i / 2 * w..][..k], m, n0),
            _ => mont_mul(&mut rest[..k], &done[(i - 1) * w..][..k], x, m, n0),
        }
    }
    let powers = &*powers;

    // The top window takes what is left above whole windows, starting `z`
    // at its power rather than squaring `one`.
    let mut lsb = top - top % 5;
    gather(term, powers, bits(e, lsb, top + 1 - lsb));
    z.copy_from_slice(&term[..k]);

    // At 16 and 32 words with ADX, the verified Karatsuba products below run
    // instead.
    if k.is_multiple_of(8) && (adx.is_none() || !matches!(k, 16 | 32)) {
        let mut table = power5_table(powers, w, k);
        while lsb > 0 {
            lsb -= 5;
            power5(z, &table, m, n0, bits(e, lsb, 5), adx);
        }
        low::zeroise(&mut table);
        mont_mul(spare, one, z, m, n0);
        let ge = 1 - low::bignum_cmp_lt(spare, m);
        low::bignum_optsub(z, spare, m, ge);
    } else {
        while lsb > 0 {
            lsb -= 5;
            // Five squares and one multiply land back in `z` without swapping
            // mutable references, which Aeneas cannot translate.
            for _ in 0..2usize {
                mont_sqr(spare, z, m, n0);
                mont_sqr(z, spare, m, n0);
            }
            mont_sqr(spare, z, m, n0);
            gather(term, powers, bits(e, lsb, 5));
            mont_mul(z, spare, &term[..k], m, n0);
        }
    }
}

/// The 32 powers of `powers`, rows of `w` words of which the first `k` are
/// the value, laid out as `bn_scatter5` does for `bn_power5`.
// Inline so the optimizer sees both the stride and the allocation bounds.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "table has k rows, i < 32 and j < k <= w, so i * w + j < powers.len() = 32 * w"
)]
#[inline(always)]
fn power5_table(powers: &[u64], w: usize, k: usize) -> Vec<Row> {
    let mut table = alloc::vec![Row([0; 32]); k];
    // Indexed rather than `chunks_exact`, which divides by `w`, and
    // `admin/ct-vartime` refuses a division here.
    for i in 0..32 {
        for j in 0..k {
            table[j].0[i] = powers[i * w + j];
        }
    }
    table
}

/// Copies power `i` of the 32 rows of `powers`, each row as long as `z`.
/// Every row is read, so the trace and addresses are the same whichever it takes.
fn gather(z: &mut [u64], powers: &[u64], i: u64) {
    match HaveAvx2::check() {
        Some(token) => copy_row(z, powers, 32, i, token),
        None => bignum_copy_row_from_table(z, powers, 32, z.len() as u64, i),
    }
}

/// The `width` bits of `e` from bit `lsb` up, which must lie within it. Only
/// the positions decide which words are read, so the bits may be secret.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "the bits lie within e and width <= 5, so word + 1 indexes e when they cross a word and shifts are under 64"
)]
pub(super) fn bits(e: &[u64], lsb: usize, width: usize) -> u64 {
    let (word, shift) = (lsb / 64, lsb % 64);
    let mut bits = e[word] >> shift;
    if shift + width > 64 {
        bits |= e[word + 1] << (64 - shift);
    }
    bits & ((1 << width) - 1)
}

/// Squares `z` five times and multiplies it by power `i % 32` of `table`,
/// each product almost Montgomery modulo `m`, for a multiple of eight words,
/// by `bn_powerx5` given the proof of BMI2 and ADX where the CPU also has
/// BMI1, and by `bn_power5` otherwise.
fn power5(z: &mut [u64], table: &[Row], m: &[u64], n0: u64, i: u64, adx: Option<HaveBmi2Adx>) {
    let k = m.len();
    // The baseline prologue scales the word count by 24 in 32 bits.
    assert!(k >= 8 && k.is_multiple_of(8) && k < 1 << 27 && z.len() == k && table.len() == k);
    // SAFETY: Both leaves read k words of z and m, write k words of z in
    // place and read k aligned rows of 32 powers. The token additionally
    // proves the CPU can run the accelerated leaf.
    unsafe {
        match (adx, HaveBmi1Bmi2Adx::check()) {
            (Some(_), Some(token)) => powerx5_call(z, table, m, n0, i, token),
            _ => power5_call(z, table, m, n0, i),
        }
    }
}

// Both leaves mask the secret index without a bounds check.
unsafe fn power5_call(z: &mut [u64], table: &[Row], m: &[u64], n0: u64, i: u64) {
    let z = z.as_mut_ptr();
    // SAFETY: The caller checked the three buffer lengths and word count.
    unsafe {
        asm_call!(unsafe extern "sysv64" bn_power5(
            z, z, table.as_ptr().cast(), m.as_ptr(), &n0, m.len() as i32, (i % 32) as i32,
        ))
    }
}

unsafe fn powerx5_call(
    z: &mut [u64],
    table: &[Row],
    m: &[u64],
    n0: u64,
    i: u64,
    _: HaveBmi1Bmi2Adx,
) {
    let z = z.as_mut_ptr();
    // SAFETY: The same buffers as power5_call, with BMI1, BMI2 and ADX.
    unsafe {
        asm_call!(unsafe extern "sysv64" bn_powerx5(
            z, z, table.as_ptr().cast(), m.as_ptr(), &n0, m.len() as i32, (i % 32) as i32,
        ))
    }
}

/// The gather's index increments, which the routines load 16-byte aligned.
#[repr(C, align(64))]
struct Inc([u32; 8]);

static INC: Inc = Inc(include!("aws_lc/x86_64-mont5.inc.rs"));

/// The exponentiation's step without BMI1, BMI2, or ADX: rind's structured
/// copy of aws-lc's `bn_power5`, which calls rind's copies of the routines
/// aws-lc's carries, and which `proofs/` models.
#[unsafe(naked)]
#[cfg_attr(target_vendor = "apple", unsafe(link_section = "__TEXT,__text_power5"))]
unsafe extern "sysv64" fn bn_power5(
    rp: *mut u64,
    ap: *const u64,
    table: *const u64,
    np: *const u64,
    n0: *const u64,
    num: i32,
    power: i32,
) {
    // aws-lc's alignment and CFI frame, as `bn_powerx5`'s.
    #[cfg(not(target_vendor = "apple"))]
    core::arch::naked_asm!(
        ".align 32",
        ".cfi_startproc",
        include_str!("power5.s"),
        ".cfi_endproc",
        bn_sqr8x_internal = sym super::mont::bn_sqr8x_internal,
        bn_post4x_internal = sym bn_post4x_internal,
        bn_mul4x_internal = sym bn_mul4x_internal,
        options(att_syntax),
    );
    #[cfg(target_vendor = "apple")]
    core::arch::naked_asm!(
        ".cfi_startproc",
        include_str!("power5.s"),
        ".cfi_endproc",
        bn_sqr8x_internal = sym super::mont::bn_sqr8x_internal,
        bn_post4x_internal = sym bn_post4x_internal,
        bn_mul4x_internal = sym bn_mul4x_internal,
        options(att_syntax),
    );
}

/// `bn_power5`'s multiplication by the table entry it gathers, which takes
/// its arguments in the registers and frame that routine sets up, so only
/// it calls this: `bn_mulx4x_internal` without BMI2 and ADX. rind's
/// structured copy of aws-lc's `mul4x_internal`, which `proofs/` models.
#[unsafe(naked)]
#[cfg_attr(
    target_vendor = "apple",
    unsafe(link_section = "__TEXT,__text_mul4x_i")
)]
unsafe extern "sysv64" fn bn_mul4x_internal() {
    // As `bn_mulx4x_internal`'s.
    #[cfg(not(target_vendor = "apple"))]
    core::arch::naked_asm!(
        ".align 32",
        ".cfi_startproc",
        ".cfi_def_cfa rsp, 8",
        include_str!("mul4x_internal.s"),
        ".cfi_endproc",
        inc = sym INC,
        options(att_syntax),
    );
    #[cfg(target_vendor = "apple")]
    core::arch::naked_asm!(include_str!("mul4x_internal.s"), inc = sym INC, options(att_syntax));
}

/// `bn_power5`'s step after each `bn_sqr8x_internal`, which takes its
/// arguments in the registers and frame that routine leaves, so only
/// `bn_power5` calls this: `bn_postx4x_internal` without BMI1. rind's
/// structured copy of aws-lc's `__bn_post4x_internal`, which `proofs/`
/// models.
#[unsafe(naked)]
#[cfg_attr(
    target_vendor = "apple",
    unsafe(link_section = "__TEXT,__text_post4x_i")
)]
unsafe extern "sysv64" fn bn_post4x_internal() {
    // As `bn_postx4x_internal`'s.
    #[cfg(not(target_vendor = "apple"))]
    core::arch::naked_asm!(
        ".align 32",
        ".cfi_startproc",
        ".cfi_def_cfa rsp, 8",
        include_str!("post4x_internal.s"),
        ".cfi_endproc",
        options(att_syntax),
    );
    #[cfg(target_vendor = "apple")]
    core::arch::naked_asm!(
        ".p2align 5",
        include_str!("post4x_internal.s"),
        options(att_syntax)
    );
}

/// `bn_power5` by `mulx`, `adcx`, and `adox`, and BMI1's `andn`: rind's
/// structured copy of aws-lc's, which calls rind's copies of the routines
/// aws-lc's carries, and which `proofs/` models.
#[unsafe(naked)]
#[cfg_attr(
    target_vendor = "apple",
    unsafe(link_section = "__TEXT,__text_powerx5")
)]
unsafe extern "sysv64" fn bn_powerx5(
    rp: *mut u64,
    ap: *const u64,
    table: *const u64,
    np: *const u64,
    n0: *const u64,
    num: i32,
    power: i32,
) {
    // aws-lc's alignment and CFI frame, as `bn_sqrx8x_mont`'s in `mont`.
    #[cfg(not(target_vendor = "apple"))]
    core::arch::naked_asm!(
        ".align 32",
        ".cfi_startproc",
        include_str!("powerx5.s"),
        ".cfi_endproc",
        bn_sqrx8x_internal = sym super::mont::bn_sqrx8x_internal,
        bn_postx4x_internal = sym bn_postx4x_internal,
        bn_mulx4x_internal = sym bn_mulx4x_internal,
        options(att_syntax),
    );
    #[cfg(target_vendor = "apple")]
    core::arch::naked_asm!(
        ".cfi_startproc",
        include_str!("powerx5.s"),
        ".cfi_endproc",
        bn_sqrx8x_internal = sym super::mont::bn_sqrx8x_internal,
        bn_postx4x_internal = sym bn_postx4x_internal,
        bn_mulx4x_internal = sym bn_mulx4x_internal,
        options(att_syntax),
    );
}

/// `bn_powerx5`'s multiplication by the table entry it gathers, which takes
/// its arguments in the registers and frame that routine sets up, so only
/// it calls this: the almost Montgomery product of `rp` and the gathered
/// entry, its top reduced once by the modulus where it carried or its top
/// word exceeds the modulus's, into `rp`. rind's structured copy of aws-lc's
/// `mulx4x_internal`, which `proofs/` models.
#[unsafe(naked)]
#[cfg_attr(
    target_vendor = "apple",
    unsafe(link_section = "__TEXT,__text_mulx4x_i")
)]
unsafe extern "sysv64" fn bn_mulx4x_internal() {
    // As `bn_sqrx8x_internal`'s in `mont`.
    #[cfg(not(target_vendor = "apple"))]
    core::arch::naked_asm!(
        ".align 32",
        ".cfi_startproc",
        ".cfi_def_cfa rsp, 8",
        include_str!("mulx4x_internal.s"),
        ".cfi_endproc",
        inc = sym INC,
        options(att_syntax),
    );
    #[cfg(target_vendor = "apple")]
    core::arch::naked_asm!(include_str!("mulx4x_internal.s"), inc = sym INC, options(att_syntax));
}

/// `bn_powerx5`'s step after each `bn_sqrx8x_internal`, which takes its
/// arguments in the registers and frame that routine leaves, so only
/// `bn_powerx5` calls this: it subtracts the modulus from the square's upper
/// half where the reduction carried, into `rp`, by BMI1's `andn`. rind's
/// structured copy of aws-lc's, which `proofs/` proves.
#[unsafe(naked)]
#[cfg_attr(
    target_vendor = "apple",
    unsafe(link_section = "__TEXT,__text_postx4x_i")
)]
unsafe extern "sysv64" fn bn_postx4x_internal() {
    // As `bn_sqrx8x_internal`'s in `mont`.
    #[cfg(not(target_vendor = "apple"))]
    core::arch::naked_asm!(
        ".align 32",
        ".cfi_startproc",
        ".cfi_def_cfa rsp, 8",
        include_str!("postx4x_internal.s"),
        ".cfi_endproc",
        options(att_syntax),
    );
    #[cfg(target_vendor = "apple")]
    core::arch::naked_asm!(
        ".p2align 5",
        include_str!("postx4x_internal.s"),
        options(att_syntax)
    );
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use proptest::prelude::*;

    use super::super::adx_mux::tests::Rng;
    use super::super::{bignum_montmul, bignum_negmodinv};
    use super::*;
    use crate::test::bignum::{below, mod_exp_vectors, modulus, mul_r, words};

    #[test]
    fn gather_matches_table_copy() {
        let mut rng = Rng(0x3c6e_f372_fe94_f82b);
        for w in [4, 8, 12, 16, 20, 28, 32, 36] {
            let powers = rng.words::<1152>(64 * 32 * w as u32);
            let powers = &powers[..32 * w];
            for i in 0..32 {
                let (mut want, mut got) = ([1; 36], [2; 36]);
                bignum_copy_row_from_table(&mut want[..w], powers, 32, w as u64, i);
                gather(&mut got[..w], powers, i);
                assert_eq!(got[..w], want[..w], "{w} words, row {i}");
            }
        }
    }

    /// `x^e` in Montgomery form modulo `m`, for `x` in it, by each path:
    /// with and without `mulx` where the CPU has BMI2 and ADX.
    fn each_path(x: &[u64], e: &[u64], m: &[u64]) -> Vec<(&'static str, Vec<u64>)> {
        let k = m.len();
        let mut n0 = [0];
        bignum_negmodinv::bignum_negmodinv(&mut n0, &m[..1]);
        let mut unit = vec![0; k];
        unit[0] = 1;
        let one = mul_r(&unit, m);
        let mut out = Vec::new();
        for (name, adx) in [("nohw", None), ("mulx", HaveBmi2Adx::check())] {
            if name == "nohw" || adx.is_some() {
                let mut z = vec![0; k];
                mont_exp_by(&mut z, x, &one, e, m, n0[0], adx);
                out.push((name, z));
            }
        }
        out
    }

    /// A modulus of a width either side of a multiple of eight, a base
    /// below it, and an exponent of edge words from one word to as wide.
    fn operands() -> impl Strategy<Value = (Vec<u64>, Vec<u64>, Vec<u64>)> {
        const WIDTHS: &[usize] = &[1, 2, 7, 8, 9, 16, 17, 20, 24, 32, 33, 48, 64];
        prop::sample::select(WIDTHS)
            .prop_flat_map(|k| modulus(64, k))
            .prop_flat_map(|m| (Just(m.clone()), below(64, m.clone()), words(1, m.len())))
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(64))]

        // Every other test runs only the path this CPU picks, so here each
        // is checked against square-and-multiply over s2n-bignum's generic
        // `bignum_montmul`.
        #[test]
        fn matches_square_and_multiply((m, x, e) in operands()) {
            let k = m.len();
            let mut unit = vec![0; k];
            unit[0] = 1;
            let mut want = mul_r(&unit, &m);
            for i in (0..e.len() * 64).rev() {
                let mut t = vec![0; k];
                bignum_montmul::bignum_montmul(&mut t, &want, &want, &m);
                if e[i / 64] >> (i % 64) & 1 == 1 {
                    bignum_montmul::bignum_montmul(&mut want, &t, &x, &m);
                } else {
                    want = t;
                }
            }
            for (name, got) in each_path(&x, &e, &m) {
                prop_assert_eq!(&got, &want, "{}", name);
            }
        }
    }

    #[test]
    fn aws_lc_mod_exp() {
        let mut ran = 0;
        for v in mod_exp_vectors() {
            let want = mul_r(&v.want, &v.m);
            for (name, got) in each_path(&mul_r(&v.a, &v.m), &v.e, &v.m) {
                assert_eq!(got, want, "{name}, {}", v.at);
                ran += 1;
            }
        }
        assert!(ran > 0);
    }
}
