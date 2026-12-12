// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! The edwards25519 point decoding over curve25519-dalek that the portable
//! Ed25519 verification uses.

use curve25519_dalek::edwards::{CompressedEdwardsY, EdwardsPoint};

/// A point on edwards25519.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Point(pub(crate) EdwardsPoint);

impl Point {
    /// RFC 8032 5.1.3's decoding, or `None` for an encoding it rejects: `y`
    /// not below `p`, no point with that `y`, or `x = 0` with the sign bit
    /// set, as s2n-bignum's `edwards25519_decode` does on the other
    /// backends.
    ///
    /// Only public encodings are decoded: whether one decodes is public.
    pub(crate) fn from_bytes(bytes: &[u8; 32]) -> Option<Self> {
        // dalek reduces `y` modulo `p`, and takes a set sign bit on `x = 0`
        // (where `y = ±1`) as `x = 0`, so each point would have a second
        // encoding.
        let mut y = *bytes;
        y[31] &= 0x7f;
        let negative_zero = bytes[31] >> 7 == 1 && (y == ONE || y == P_MINUS_ONE);
        if !is_below_p(&y) || negative_zero {
            return None;
        }
        CompressedEdwardsY(*bytes).decompress().map(Self)
    }
}

/// `y = 1`, little-endian.
const ONE: [u8; 32] = {
    let mut one = [0u8; 32];
    one[0] = 1;
    one
};

/// `y = p - 1 = 2^255 - 20`, little-endian.
const P_MINUS_ONE: [u8; 32] = {
    let mut p = [0xffu8; 32];
    p[0] = 0xec;
    p[31] = 0x7f;
    p
};

/// Whether the little-endian `y` is below `p = 2^255 - 19`: whether, at its
/// highest byte that differs from `p - 1`'s, it is the smaller, or no byte
/// differs.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i starts at y.len() and is decremented only while above zero, so it indexes y and P_MINUS_ONE, both 32 bytes"
)]
fn is_below_p(y: &[u8; 32]) -> bool {
    let mut i = y.len();
    while i > 0 {
        i -= 1;
        if y[i] != P_MINUS_ONE[i] {
            return y[i] < P_MINUS_ONE[i];
        }
    }
    true
}
