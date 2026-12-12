// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! The s2n-bignum routines `low::PosInt` uses that need no multiplication,
//! with their contracts, in portable Rust for armv7 and the portable
//! backend; `mont` has those that multiply, and `safegcd` inversion and
//! coprimality.
//!
//! Each runs in time that depends only on its lengths, never on its values:
//! loops run a count fixed by those, and selects are masks. Arithmetic on
//! values wraps, though the bounds rule out overflow, since a debug build's
//! overflow check would branch on them.

/// The widest value any of these takes: an 8192-bit modulus.
pub(super) const MAX_WORDS: usize = 128;

/// Add, z := x + y
///
/// Inputs x[m], y[n]; outputs function return (carry-out) and z[p]
///
/// Truncates modulo p words, returning the carry out of the p'th place.
pub(crate) fn bignum_add(z: &mut [u64], x: &[u64], y: &[u64]) -> u64 {
    let mut carry = 0;
    for (i, z) in z.iter_mut().enumerate() {
        let (sum, c1) = word(x, i).overflowing_add(word(y, i));
        let (sum, c2) = sum.overflowing_add(carry);
        *z = sum;
        carry = u64::from(c1 | c2);
    }
    carry
}

/// Return size of bignum in bits
///
/// Input x[k]; output function return
///
/// In the case of a zero bignum as input the result is 0
// Indexed rather than enumerated, which Aeneas cannot translate.
#[allow(
    clippy::needless_range_loop,
    reason = "indexes, for Aeneas, as the comment above says"
)]
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "i < x.len(), and a slice of words is shorter than 2^61, so 64 * i + 64 fits in u64"
)]
pub(crate) fn bignum_bitsize(x: &[u64]) -> usize {
    let mut bits = 0;
    for i in 0..x.len() {
        let here = (i as u64 * 64).wrapping_add(word_bits(x[i]));
        bits = select(nonzero(x[i]), here, bits);
    }
    bits as usize
}

/// How many bits `x` takes, `64 - x.leading_zeros()`, and zero for zero.
///
/// Not `leading_zeros` itself: a core without a count-leading-zeros
/// instruction, such as ARMv6-M, calls the compiler's `__clzsi2` for it,
/// which branches on its operand. So a binary search over halves of the
/// word, each step a select by mask.
pub(super) fn word_bits(x: u64) -> u64 {
    let mut x = x;
    let mut bits = 0;
    let high = nonzero(x >> 32);
    bits |= mask(high) & 32;
    x = select(high, x >> 32, x);
    let high = nonzero(x >> 16);
    bits |= mask(high) & 16;
    x = select(high, x >> 16, x);
    let high = nonzero(x >> 8);
    bits |= mask(high) & 8;
    x = select(high, x >> 8, x);
    let high = nonzero(x >> 4);
    bits |= mask(high) & 4;
    x = select(high, x >> 4, x);
    let high = nonzero(x >> 2);
    bits |= mask(high) & 2;
    x = select(high, x >> 2, x);
    let high = nonzero(x >> 1);
    bits |= mask(high) & 1;
    x = select(high, x >> 1, x);
    // What is left of x is its top bit, zero only when x was zero: the one
    // bit the steps above have not counted. Added, not ored: the last step
    // may have set bit 0 of `bits`.
    bits.wrapping_add(x)
}

/// How many zeros end `x`, `x.trailing_zeros()`, and 64 for zero.
///
/// The bits below `x`'s lowest one are those set in both `!x` and `x - 1`,
/// so their length is the count, without the compiler's `__ctzsi2`, which
/// branches on its operand as `__clzsi2` does.
pub(super) fn word_trailing_zeros(x: u64) -> u64 {
    word_bits(!x & x.wrapping_sub(1))
}

/// Compare bignums, x < y
///
/// Inputs x[m], y[n]; output function return
pub(crate) fn bignum_cmp_lt(x: &[u64], y: &[u64]) -> u64 {
    let mut borrow = 0;
    for i in 0..x.len().max(y.len()) {
        let (diff, b1) = word(x, i).overflowing_sub(word(y, i));
        let (_, b2) = diff.overflowing_sub(borrow);
        borrow = u64::from(b1 | b2);
    }
    borrow
}

/// Given table: uint64_t[height*width], copy table[idx*width...(idx+1)*width-1]
///
/// into z[0..width-1], reading every row.
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "callers pass z at least width words long and a table of height rows of width words, so row * width + width <= table.len()"
)]
pub(crate) fn bignum_copy_row_from_table(
    z: &mut [u64],
    table: &[u64],
    height: u64,
    width: u64,
    index: u64,
) {
    let width = width as usize;
    let z = &mut z[..width];
    z.fill(0);
    // Indexed rather than `chunks_exact`, which divides by `width`, and
    // `admin/ct-vartime` refuses a division here.
    for row in 0..height as usize {
        let entry = &table[row * width..][..width];
        let keep = mask(nonzero(row as u64 ^ index) ^ 1);
        for (z, e) in z.iter_mut().zip(entry) {
            *z |= e & keep;
        }
    }
}

/// Count trailing zero digits (64-bit words)
///
/// Input x[k]; output function return
///
/// In the case of a zero bignum as input the result is 64 * k
#[expect(
    clippy::arithmetic_side_effects,
    reason = "a slice of words is shorter than 2^61, so 64 times its length fits in u64"
)]
pub(crate) fn bignum_ctz(x: &[u64]) -> usize {
    let mut zeros = 64 * x.len() as u64;
    for (i, w) in x.iter().enumerate().rev() {
        let here = (i as u64 * 64).wrapping_add(word_trailing_zeros(*w));
        zeros = select(nonzero(*w), here, zeros);
    }
    zeros as usize
}

/// Return size of bignum in digits (64-bit word)
///
/// Input x[k]; output function return
///
/// In the case of a zero bignum as input the result is 0
#[expect(
    clippy::arithmetic_side_effects,
    reason = "i < x.len(), shorter than 2^61, so i + 1 fits in u64"
)]
pub(crate) fn bignum_digitsize(x: &[u64]) -> usize {
    let mut digits = 0;
    for (i, w) in x.iter().enumerate() {
        digits = select(nonzero(*w), i as u64 + 1, digits);
    }
    digits as usize
}

/// Add modulo m, z := (x + y) mod m, assuming x and y reduced
///
/// Inputs x[k], y[k], m[k]; output z[k]
pub(crate) fn bignum_modadd(z: &mut [u64], x: &[u64], y: &[u64], m: &[u64]) {
    let carry = bignum_add(z, x, y);
    let below = bignum_cmp_lt(z, m);
    sub_masked(z, m, mask(carry | (below ^ 1)));
}

/// Subtract modulo m, z := (x - y) mod m, assuming x and y reduced
///
/// Inputs x[k], y[k], m[k]; output z[k]
pub(crate) fn bignum_modsub(z: &mut [u64], x: &[u64], y: &[u64], m: &[u64]) {
    z.copy_from_slice(x);
    mod_sub_masked(z, y, m, u64::MAX);
}

/// Negated modular inverse, z := (-1/x) mod 2^{64k}
///
/// Input x[k]; output z[k]
///
/// For one word, as `PosInt` takes it, and an odd x.
#[expect(
    clippy::indexing_slicing,
    reason = "z and x are one word each, asserted above"
)]
pub(crate) fn bignum_negmodinv(z: &mut [u64], x: &[u64]) {
    assert!(z.len() == 1 && x.len() == 1);
    // Correct to 5 bits, then Newton's iteration doubles that each time.
    let x = x[0];
    let mut inv = x.wrapping_mul(3) ^ 2;
    for _ in 0..4 {
        inv = inv.wrapping_mul(2u64.wrapping_sub(x.wrapping_mul(inv)));
    }
    z[0] = inv.wrapping_neg();
}

/// Optionally subtract, z := x - y (if p nonzero) or z := x (if p zero)
///
/// Inputs x[k], p, y[k]; output z[k]
pub(crate) fn bignum_optsub(z: &mut [u64], x: &[u64], y: &[u64], p: u64) {
    z.copy_from_slice(x);
    sub_masked(z, y, mask(nonzero(p)));
}

/// `x := x - y mod m` where `keep` is all ones, for `x` and `y` below `m`.
fn mod_sub_masked(x: &mut [u64], y: &[u64], m: &[u64], keep: u64) {
    let borrow = sub_masked(x, y, keep);
    add_masked(x, m, mask(borrow));
}

/// `x := x + y` where `keep` is all ones, returning the carry.
fn add_masked(x: &mut [u64], y: &[u64], keep: u64) -> u64 {
    let mut carry = 0;
    for (x, y) in x.iter_mut().zip(y) {
        let (sum, c1) = x.overflowing_add(y & keep);
        let (sum, c2) = sum.overflowing_add(carry);
        *x = sum;
        carry = u64::from(c1 | c2);
    }
    carry
}

/// `x := x - y` where `keep` is all ones, returning the borrow.
fn sub_masked(x: &mut [u64], y: &[u64], keep: u64) -> u64 {
    let mut borrow = 0;
    for (x, y) in x.iter_mut().zip(y) {
        let (diff, b1) = x.overflowing_sub(y & keep);
        let (diff, b2) = diff.overflowing_sub(borrow);
        *x = diff;
        borrow = u64::from(b1 | b2);
    }
    borrow
}

/// Single-word reciprocal, underestimate of floor(2^128 / a) - 2^64
///
/// Input a; output function return
///
/// For `a`'s top bit set, `2^64 + x` is `ceil(2^128 / a) - 1`.
///
/// s2n-bignum's x86 routine, an instruction at a time, so its HOL Light
/// proof is this function's correctness argument: a table-free first
/// approximation refined by three Newton steps, then one exact correction.
/// It multiplies 64 bits by 64 into 128 twice, which the 32-bit targets
/// this runs on take as a few multiplies each, once per divisor.
pub(crate) fn word_recip(a: u64) -> u64 {
    // b overestimates a / 2^16 and x underestimates 2^64 / b, to ~2 bits.
    let b = (a >> 16).wrapping_add(1);
    let mut x = (0x1_FFFF_FFFF_FFFF ^ (a >> 16)) >> 32;

    // With x = 2^64 / b * (1 - e) and c = 2^15 * e, x * (1 + e + e^2 + e^3 +
    // e^4), accurate to ~10 bits.
    let d = b.wrapping_mul(x).wrapping_neg();
    let t = (d >> 49).wrapping_mul(d >> 49);
    let d = (d >> 34).wrapping_add(t);
    let t = ((t | 0x4000_0000).wrapping_mul(d) >> 30).wrapping_mul(x);
    x = (x << 30).wrapping_add(t) >> 30;

    // Two 64-bit Newton steps, scaling x up by 16 and then 31 bits.
    let d = (b.wrapping_mul(x).wrapping_neg() >> 24).wrapping_mul(x) >> 24;
    x = (x << 16).wrapping_add(d);
    let d = (b.wrapping_mul(x).wrapping_neg() >> 32).wrapping_mul(x) >> 17;
    x = (x << 31).wrapping_add(d);

    // A full-size Newton step on a * x =~= 2^127, complementing rather than
    // negating the product's bits, then dropping x's known top bit.
    let product = u128::from(a).wrapping_mul(u128::from(x));
    let l = !((product >> 60) as u64);
    let l = l.wrapping_mul(x >> 33) >> 33;
    x = (x << 1).wrapping_add(l);

    // x + 1, unless that wraps at a = 2^63, where it stays; then x or x + 1,
    // whichever (2^64 + x + 1) * a is below 2^128 for.
    let (plus, wrapped) = x.overflowing_add(1);
    let plus = plus.wrapping_sub(u64::from(wrapped));
    let high = (u128::from(a).wrapping_mul(u128::from(plus)) >> 64) as u64;
    let (_, over) = high.overflowing_add(a);
    plus.wrapping_sub(u64::from(over))
}

/// The `i`th word of `x`, or zero beyond its length.
pub(super) fn word(x: &[u64], i: usize) -> u64 {
    x.get(i).copied().unwrap_or(0)
}

/// One if `x` is nonzero, zero if not.
pub(super) fn nonzero(x: u64) -> u64 {
    (x | x.wrapping_neg()) >> 63
}

/// `x` where `bit` is one, `y` where it is zero.
pub(super) fn select(bit: u64, x: u64, y: u64) -> u64 {
    y ^ ((x ^ y) & mask(bit))
}

/// All ones for one and zero for zero, through `black_box` so the compiler
/// cannot turn the select it feeds into a branch.
fn mask(bit: u64) -> u64 {
    core::hint::black_box(0u64.wrapping_sub(bit))
}

/// Checks each routine against s2n-bignum's, word for word.
///
/// The values are marked secret, so under `admin/ctgrind` these also check
/// each routine is constant time in them.
#[cfg(test)]
#[cfg(any(rind_backend = "x86_64", rind_backend = "aarch64"))]
#[cfg_attr(coverage_nightly, coverage(off))]
pub(super) mod tests {
    use proptest::prelude::*;

    use super::*;
    use crate::low;
    use crate::low::ct::{into_public, into_secret, public_slice, secret_slice};
    use crate::test::bignum::{below, words};

    /// An odd modulus above one of up to `max` words, with its top word
    /// random, one, zero, or full, and two values below it.
    pub(in super::super) fn modulus(
        max: usize,
    ) -> impl Strategy<Value = (Vec<u64>, Vec<u64>, Vec<u64>)> {
        (1..=max, 0..4u8, any::<u64>()).prop_flat_map(|(k, top, seed)| {
            let m = prop::collection::vec(any::<u64>(), k).prop_map(move |mut m| {
                match top {
                    0 if k > 1 => m[k - 1] = 1,
                    1 if k > 2 => m[k - 1] = 0,
                    2 => m.fill(u64::MAX),
                    _ => {}
                }
                m[0] |= 1;
                if m == [1] {
                    m[0] = seed | 3;
                }
                m
            });
            m.prop_flat_map(|m| (Just(m.clone()), below(64, m.clone()), below(64, m)))
        })
    }

    /// A copy of `x` whose words, but not length, are secret.
    pub(in super::super) fn secret(x: &[u64]) -> Vec<u64> {
        let mut x = x.to_vec();
        secret_slice(&mut x);
        x
    }

    /// `x`'s words, made public to compare.
    pub(in super::super) fn public(x: &[u64]) -> Vec<u64> {
        let mut x = x.to_vec();
        public_slice(&mut x);
        x
    }

    // The reference results are public but marked so anyway: memcheck can
    // count the secret arithmetic's stale flags against a flag a reference
    // routine sets itself, such as the `stc` before `bignum_add_p521`'s
    // `adc` chain on x86_64. See UPSTREAM.md, "Memcheck blames a public
    // flag on a secret carry".
    proptest! {
        #[test]
        fn plain(x in words(0, 8), y in words(0, 8), p in 0..12usize, index in 0..4u64) {
            let (sx, sy) = (secret(&x), secret(&y));
            let (mut ours, mut theirs) = (vec![0; p], vec![0; p]);
            let carry = bignum_add(&mut ours, &sx, &sy);
            prop_assert_eq!(into_public(carry), low::bignum_add(&mut theirs, &x, &y));
            prop_assert_eq!(public(&ours), theirs);

            prop_assert_eq!(into_public(bignum_cmp_lt(&sx, &sy)), low::bignum_cmp_lt(&x, &y));
            prop_assert_eq!(into_public(bignum_bitsize(&sx)), low::bignum_bitsize(&x));
            prop_assert_eq!(into_public(bignum_digitsize(&sx)), low::bignum_digitsize(&x));
            prop_assert_eq!(into_public(bignum_ctz(&sx)), low::bignum_ctz(&x));

            let k = x.len().min(y.len());
            let (mut ours, mut theirs) = (vec![0; k], vec![0; k]);
            bignum_optsub(&mut ours, &sx[..k], &sy[..k], index);
            low::bignum_optsub(&mut theirs, &x[..k], &y[..k], index);
            prop_assert_eq!(public(&ours), theirs);

            let width = x.len().min(y.len());
            if width > 0 {
                let table = [&x[..width], &y[..width], &vec![!0; width]].concat();
                let (mut ours, mut theirs) = (vec![0; width], vec![0; width]);
                bignum_copy_row_from_table(&mut ours, &table, 3, width as u64, into_secret(index));
                low::bignum_copy_row_from_table(&mut theirs, &table, 3, width as u64, index);
                prop_assert_eq!(public(&ours), theirs);
            }
        }

        #[test]
        fn modular((m, x, y) in modulus(20)) {
            let k = m.len();
            let (sm, sx, sy) = (secret(&m), secret(&x), secret(&y));
            let (mut ours, mut theirs) = (vec![0; k], vec![0; k]);

            bignum_modadd(&mut ours, &sx, &sy, &sm);
            low::bignum_modadd(&mut theirs, &x, &y, &m);
            prop_assert_eq!(public(&ours), theirs.clone());

            bignum_modsub(&mut ours, &sx, &sy, &sm);
            low::bignum_modsub(&mut theirs, &x, &y, &m);
            prop_assert_eq!(public(&ours), theirs);

            let (mut ours, mut theirs) = ([0], [0]);
            bignum_negmodinv(&mut ours, &sm[..1]);
            low::bignum_negmodinv(&mut theirs, &m[..1]);
            prop_assert_eq!(into_public(ours), into_public(theirs));
        }
    }

    proptest! {
        #[test]
        fn reciprocal(a in any::<u64>()) {
            let a = a | 1 << 63;
            // The closed form, not `low::word_recip`, which on the portable
            // and arm backends is this function.
            let want = (u128::MAX / u128::from(a) - (1 << 64)) as u64;
            prop_assert_eq!(into_public(word_recip(into_secret(a))), want);
        }
    }

    // Only the top bit set is where an exclusive or of `x` and `-x` would
    // drop it.
    #[test]
    fn nonzero_at_the_top_bit() {
        assert_eq!((nonzero(0), nonzero(1), nonzero(1 << 63)), (0, 1, 1));
    }
}

/// Checks the word bit scans against `leading_zeros` and `trailing_zeros`,
/// and the bignum scans built on them against the same, on every backend.
///
/// The values are marked secret, so under `admin/ctgrind` these also check
/// each scan is constant time in them.
#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod scan_tests {
    use proptest::prelude::*;

    use super::*;
    use crate::low::ct::{into_public, into_secret};

    fn check_word(x: u64) {
        assert_eq!(
            into_public(word_bits(into_secret(x))),
            64 - u64::from(x.leading_zeros()),
            "{x:#x}"
        );
        assert_eq!(
            into_public(word_trailing_zeros(into_secret(x))),
            u64::from(x.trailing_zeros()),
            "{x:#x}"
        );
    }

    /// Zero, one, all ones, each single bit, and each run of ones from the
    /// bottom and from the top, with each bit's neighbours.
    #[test]
    fn word_scans_at_every_bit() {
        check_word(0);
        check_word(1);
        check_word(u64::MAX);
        for k in 0..64 {
            let bit = 1u64 << k;
            check_word(bit);
            check_word(bit - 1);
            check_word(!(bit - 1));
            check_word(bit | 1);
            check_word(bit | 1 << 63);
            check_word(!bit);
        }
    }

    /// The bit length and the trailing zero count of `x` in words, by
    /// `leading_zeros` and `trailing_zeros`.
    fn reference(x: &[u64]) -> (usize, usize) {
        let top = x.iter().rposition(|&w| w != 0);
        let bits = top.map_or(0, |i| 64 * i + 64 - x[i].leading_zeros() as usize);
        let bottom = x.iter().position(|&w| w != 0);
        let zeros = bottom.map_or(64 * x.len(), |i| 64 * i + x[i].trailing_zeros() as usize);
        (bits, zeros)
    }

    fn check_words(x: &[u64]) {
        let mut secret = x.to_vec();
        crate::low::ct::secret_slice(&mut secret);
        let got = (
            into_public(bignum_bitsize(&secret)),
            into_public(bignum_ctz(&secret)),
        );
        assert_eq!(got, reference(x), "{x:x?}");
    }

    /// Each single bit set in up to three words, and the empty and zero
    /// values.
    #[test]
    fn bignum_scans_at_every_bit() {
        check_words(&[]);
        for k in 1..=3 {
            check_words(&vec![0; k]);
            check_words(&vec![u64::MAX; k]);
            for bit in 0..64 * k {
                let mut x = vec![0; k];
                x[bit / 64] = 1 << (bit % 64);
                check_words(&x);
            }
        }
    }

    proptest! {
        #[test]
        fn word_scans(x in any::<u64>(), shift in 0..64u32) {
            check_word(x);
            check_word(x >> shift);
            check_word(x << shift);
        }

        #[test]
        fn bignum_scans(x in prop::collection::vec(any::<u64>(), 0..6), shift in 0..64u32, zero in any::<prop::sample::Index>()) {
            check_words(&x);
            // A value with zero words below and above, and a word with
            // zero bits at either end.
            let mut x = x;
            if !x.is_empty() {
                let i = zero.index(x.len());
                x[i] = x[i] >> shift << shift;
                x[0] = 0;
                if let Some(top) = x.last_mut() {
                    *top >>= shift;
                }
            }
            check_words(&x);
        }
    }
}
