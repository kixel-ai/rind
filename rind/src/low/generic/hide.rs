// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! An optimisation barrier for 32-bit values, [`ct::opaque`] by the name MD5
//! and the 26-bit Poly1305 call it, whose proofs model it as `Rind.Hide`.

use crate::low::ct;

/// `v`, which the compiler cannot see through, without a trip through memory.
///
/// MD5 hides each step's sum so it is not reassociated onto the critical
/// path, where `black_box` measured 9% slower on an i7-8700. Poly1305's
/// 26-bit limbs hide `finish`'s mask, so the compiler cannot turn the select
/// on a secret into a branch, and each 16-bit half `mul16` multiplies, so it
/// cannot fuse the halves back into one long multiply.
#[inline(always)]
pub(crate) fn hide(v: u32) -> u32 {
    ct::opaque(v)
}
