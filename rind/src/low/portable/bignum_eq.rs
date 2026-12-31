// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

/// Constant-time equality of two little-endian bignums, of any widths.
///
/// Always inlined, so a caller widening the bool to a word, as a secret
/// verdict must stay, does so before PowerPC keeps it in a condition
/// register bit, which without `isel` it makes a value with a branch.
#[inline(always)]
pub(crate) fn bignum_eq(x: &[u64], y: &[u64]) -> bool {
    let mut diff = 0u64;
    for i in 0..x.len().max(y.len()) {
        diff |= word(x, i) ^ word(y, i);
    }
    crate::low::ct::flag(crate::low::ct::is_zero(diff))
}

/// The `i`th word of `x`, or zero beyond its length. Apart from the loop, in
/// which Aeneas cannot translate the `match`.
#[inline(always)]
fn word(x: &[u64], i: usize) -> u64 {
    match x.get(i) {
        Some(&word) => word,
        None => 0,
    }
}
