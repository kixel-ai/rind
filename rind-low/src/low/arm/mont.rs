// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Montgomery multiplication modulo an RSA modulus or prime, by aws-lc's
//! `armv4-mont` routines as its `bn_mul_mont` picks them: NEON where the CPU
//! has it and the width is a multiple of eight 32-bit words, and integer
//! code otherwise.
//!
//! The assembly is aws-lc's, imported by `admin/import-aws-lc`.
//! `proofs/hol-light/armv7/bn_mul_mont_nohw.ml` and `bn_mul8x_mont_neon.ml`
//! prove, on s2n-bignum's AArch32 model, that for `k` 32-bit words and
//! `x * y <= 2^(32k) * m` both routines leave `x * y / 2^(32k) mod m`: the
//! integer one for `k >= 2`, and the NEON one for `k` a multiple of eight
//! below 8192. For both, branches and memory accesses from entry to return
//! depend only on the public addresses and width. `proofs/Rind/Armv7/Mont.lean`
//! proves the dispatch and the extra reduction through the 8192-bit RSA limit.
//!
//! The routines take 32-bit words. A little-endian slice of 64-bit words is
//! the same bytes as twice as many 32-bit words, and the low half of
//! `-m^-1 mod 2^64` is `-m^-1 mod 2^32`, as aws-lc's two-word `n0` holds it.

use super::cpu::HaveNeon;
use crate::low::ct;

unsafe extern "C" {
    #[link_name = aws_lc_symbol!("bn_mul_mont_nohw")]
    fn bn_mul_mont_nohw(
        rp: *mut u64,
        ap: *const u64,
        bp: *const u64,
        np: *const u64,
        n0: *const u64,
        num: usize,
    ) -> i32;

    #[link_name = aws_lc_symbol!("bn_mul8x_mont_neon")]
    fn bn_mul8x_mont_neon(
        rp: *mut u64,
        ap: *const u64,
        bp: *const u64,
        np: *const u64,
        n0: *const u64,
        num: usize,
    );
}

// As in `aesv8_armx`: ARM mode with NEON, then the target's `.fpu` again.
core::arch::global_asm!(
    ".text",
    ".fpu neon",
    ".code 32",
    include_str!("aws_lc/armv4-mont.s"),
    ".fpu vfpv3",
    bn_mul_mont_nohw = sym bn_mul_mont_nohw,
    bn_mul8x_mont_neon = sym bn_mul8x_mont_neon,
);

/// `z = x * y / 2^(64k) mod m`, for `x` and `y` below the odd `m`, where `k`
/// is the length of each and `n0` is `-m^-1 mod 2^64`.
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "k >= 1 is asserted, so k - 1 indexes m and num = 2 * k >= 2, and k is a u64 slice's length, so \
              2 * k fits in usize"
)]
pub(crate) fn mont_mul(z: &mut [u64], x: &[u64], y: &[u64], m: &[u64], n0: u64) {
    let k = m.len();
    assert!(k >= 1 && z.len() == k && x.len() == k && y.len() == k);
    let num = k * 2;
    match HaveNeon::check() {
        // SAFETY: the slices each span num words and num is a positive multiple of eight.
        Some(neon) if num.is_multiple_of(8) => unsafe { mul_neon(neon, z, x, y, m, n0, num) },
        // Where m's top 32 bits are zero, as for a 2056-bit key's 1028-bit
        // primes, so are x's and y's, and the integer routine runs a word
        // narrower, as aws-lc's does at the modulus's own width; one more
        // reduction step then divides by the word it left out. The modulus's
        // width is public: the key's encoding gives it.
        _ if k > 1 && ct::into_public(fits_limb(m[k - 1])) => {
            // SAFETY: each slice spans num words and num - 1 is at least three.
            unsafe { mul_nohw(z, x, y, m, n0, num - 1) };
            reduce_limb(z, m, n0 as u32);
        }
        // SAFETY: each slice spans num words, at least two.
        _ => unsafe { mul_nohw(z, x, y, m, n0, num) },
    }
}

// Give the comparison a bool type before the generic into_public call
// (UPSTREAM.md, "Aeneas types a comparison by its use").
fn fits_limb(top: u64) -> bool {
    top >> 32 == 0
}

// Keep the raw pointers at the assembly boundary so Aeneas translates the dispatch.
// SAFETY: each slice must span at least num 32-bit words and num must be at least two.
#[inline(always)]
unsafe fn mul_nohw(z: &mut [u64], x: &[u64], y: &[u64], m: &[u64], n0: u64, num: usize) {
    // SAFETY: the caller supplies the lengths and n0 contains the required low word.
    unsafe {
        asm_call!(unsafe extern "C" bn_mul_mont_nohw(z.as_mut_ptr(), x.as_ptr(), y.as_ptr(), m.as_ptr(), &n0, num));
    }
}

// SAFETY: each slice must span at least num 32-bit words and num must be a positive multiple of eight.
#[inline(always)]
unsafe fn mul_neon(
    _: HaveNeon,
    z: &mut [u64],
    x: &[u64],
    y: &[u64],
    m: &[u64],
    n0: u64,
    num: usize,
) {
    // SAFETY: as for mul_nohw, with the multiple of eight and the CPU token.
    unsafe {
        asm_call!(unsafe extern "C" bn_mul8x_mont_neon(z.as_mut_ptr(), x.as_ptr(), y.as_ptr(), m.as_ptr(), &n0, num))
    }
}

/// `z = x^2 / 2^(64k) mod m`, for `x` below the odd `m`, where `k` is the
/// length of each and `n0` is `-m^-1 mod 2^64`.
pub(crate) fn mont_sqr(z: &mut [u64], x: &[u64], m: &[u64], n0: u64) {
    mont_mul(z, x, x, m, n0);
}

const LOW: u64 = u32::MAX as u64;

// The two halves of one word of z + u * m, before discarding the low
// half of each carry. Each sum is at most (2^32 - 1)^2 + 2 (2^32 - 1)
// = 2^64 - 1. Wrapping avoids a secret-dependent debug overflow check.
#[inline(always)]
fn reduce_word(z: u64, m: u64, u: u64, carry: u64) -> (u64, u64) {
    let lo = u
        .wrapping_mul(m & LOW)
        .wrapping_add(z & LOW)
        .wrapping_add(carry);
    let hi = u
        .wrapping_mul(m >> 32)
        .wrapping_add(z >> 32)
        .wrapping_add(lo >> 32);
    (lo, hi)
}

/// `z := z / 2^32 mod m`, for `z` below the odd `m`, whose top 32 bits are
/// zero, and ignoring the top 32 bits of `z`; `n0` is `-m^-1 mod 2^32`.
///
/// One step of Montgomery reduction: adding `u * m` for `u = z * n0 mod 2^32`
/// clears the low limb, and `(z + u * m) / 2^32 < (m + (2^32 - 1) m) / 2^32
/// = m`, so no subtraction follows.
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "mont_mul passes z and m of equal length k > 1, so 0 and k - 1 index both"
)]
fn reduce_limb(z: &mut [u64], m: &[u64], n0: u32) {
    let k = m.len();
    z[k - 1] &= LOW;
    let u = u64::from((z[0] as u32).wrapping_mul(n0));

    // The first low limb vanishes. Write each shifted word when its
    // upper half becomes available, keeping the next half and carry in hi.
    let (_, hi) = reduce_word(z[0], m[0], u, 0);
    reduce_rest(z, m, u, hi);
}

// A fresh mutable borrow here lets Aeneas join the loop back edge after
// the shared read of z[0] above (UPSTREAM.md, "Aeneas cannot translate several kinds of Rust").
#[inline(always)]
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "reduce_limb passes equal lengths k > 1 and 1 <= j < k"
)]
fn reduce_rest(z: &mut [u64], m: &[u64], u: u64, mut hi: u64) {
    let k = m.len();
    for j in 1..k {
        let (lo, next) = reduce_word(z[j], m[j], u, hi >> 32);
        z[j - 1] = (hi & LOW) | lo << 32;
        hi = next;
    }
    z[k - 1] = hi & LOW;
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use proptest::prelude::*;

    use super::*;
    use crate::low::generic::bignum::bignum_negmodinv;
    use crate::low::generic::limbs::mont::{bignum_montredc, bignum_mul};
    use crate::test::bignum::{below, div_r, mod_mul_vectors, modulus};

    /// Each routine's `x * y / 2^(64k) mod m` that takes `m`'s width, not
    /// only the one this CPU and width pick.
    fn products(x: &[u64], y: &[u64], m: &[u64]) -> Vec<(&'static str, Vec<u64>)> {
        let k = m.len();
        let mut n0 = [0];
        bignum_negmodinv(&mut n0, &m[..1]);
        let n0 = n0[0];
        let num = k * 2;
        let mut out = Vec::new();
        let mut run = |name, f: &dyn Fn(*mut u64)| {
            let mut z = vec![0; k];
            f(z.as_mut_ptr());
            out.push((name, z));
        };
        // SAFETY: each operand is `num` 32-bit words.
        run("nohw", &|z| unsafe {
            asm_call!(unsafe extern "C" bn_mul_mont_nohw(z, x.as_ptr(), y.as_ptr(), m.as_ptr(), &n0, num));
        });
        if num.is_multiple_of(8) && HaveNeon::check().is_some() {
            // SAFETY: as above, and the CPU has NEON.
            run("neon", &|z| unsafe {
                asm_call!(unsafe extern "C" bn_mul8x_mont_neon(z, x.as_ptr(), y.as_ptr(), m.as_ptr(), &n0, num))
            });
        }
        // Prefill the output to check that the extra reduction clears the
        // stale high half left by the shortened call.
        let mut z = vec![u64::MAX; k];
        mont_mul(&mut z, x, y, m, n0);
        out.push(("mont_mul", z));
        out
    }

    /// A modulus in the routines' 32-bit limbs, sometimes with one or two
    /// leading zero limbs, and two values below it.
    fn operands() -> impl Strategy<Value = (Vec<u64>, Vec<u64>, Vec<u64>)> {
        const WIDTHS: &[usize] = &[1, 2, 3, 4, 5, 8, 12, 16, 17, 24, 32, 64];
        (prop::sample::select(WIDTHS), 0..=2u32)
            .prop_flat_map(|(k, zero_limbs)| {
                modulus(32, k).prop_map(move |mut m| {
                    if k > 1 {
                        m[k - 1] = match zero_limbs {
                            1 => (m[k - 1] & u64::from(u32::MAX)).max(1),
                            2 => 0,
                            _ => m[k - 1],
                        };
                    }
                    m
                })
            })
            .prop_flat_map(|m| (Just(m.clone()), below(32, m.clone()), below(32, m)))
    }

    proptest! {
        // Every other test runs only the routine the CPU and width pick, so
        // here each is checked against the portable product and reduction.
        #[test]
        fn matches_portable((m, x, y) in operands()) {
            let k = m.len();
            let mut product = vec![0; 2 * k];
            bignum_mul(&mut product, &x, &y);
            let mut want = vec![0; k];
            bignum_montredc(&mut want, &product, &m, k as u64);
            for (name, got) in products(&x, &y, &m) {
                prop_assert_eq!(&got, &want, "{}", name);
            }
        }
    }

    #[test]
    fn aws_lc_mod_mul() {
        let mut ran = 0;
        for v in mod_mul_vectors() {
            let want = div_r(&v.want, &v.m);
            for (name, got) in products(&v.a, &v.b, &v.m) {
                assert_eq!(got, want, "{name}, {}", v.at);
                ran += 1;
            }
        }
        assert!(ran > 0);
    }
}
