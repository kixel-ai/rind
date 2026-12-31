// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! The portable public-key arithmetic on 32-bit limbs, for 32-bit targets,
//! 32-bit ARM among them, whose 32 by 32-bit product is one instruction where a
//! 64-bit limb's high half would be a library call. wasm32 is one: it
//! multiplies 64-bit values natively, but only to their low half without
//! its `wide-arithmetic` instructions, which stable Rust enables from 1.101.
//! The build script picks the width, as `rind_limb`.
//!
//! Each module here is also [`super::limb64`]'s, over 64-bit limbs.

// fiat-crypto's field arithmetic on 32-bit words, with each select's mask
// behind a value barrier: see admin/import-fiat.
#[path = "fiat/p256_32.rs"]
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
    reason = "fiat-crypto's generated code, as admin/import-fiat prints it: it indexes fixed-size arrays at constant offsets below their lengths"
)]
mod fiat_p256;
#[path = "fiat/p256_scalar_32.rs"]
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
    reason = "fiat-crypto's generated code, as admin/import-fiat prints it: it indexes fixed-size arrays at constant offsets below their lengths"
)]
mod fiat_p256_scalar;
#[path = "fiat/p384_32.rs"]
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
    reason = "fiat-crypto's generated code, as admin/import-fiat prints it: it indexes fixed-size arrays at constant offsets below their lengths"
)]
mod fiat_p384;
#[path = "fiat/p384_scalar_32.rs"]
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
    reason = "fiat-crypto's generated code, as admin/import-fiat prints it: it indexes fixed-size arrays at constant offsets below their lengths"
)]
mod fiat_p384_scalar;
#[path = "fiat/p521_32.rs"]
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
    reason = "fiat-crypto's generated code, as admin/import-fiat prints it: it indexes fixed-size arrays at constant offsets below their lengths"
)]
mod fiat_p521;

/// One limb.
type Limb = u32;
/// Twice a limb, which holds a product of two and two more limbs.
type Wide = u64;
/// A limb, signed, as `safegcd` takes its values.
type Signed = i32;
/// Twice a signed limb.
type SignedWide = i64;

/// `x`'s limbs, low first, which `buf` holds.
// Index loops rather than chunk iterators and zips, which Aeneas cannot
// translate, so `proofs/` can prove them.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "x is a slice of 8-byte words, so 2 * x.len() fits in usize; mont's callers pass at most MAX_WORDS words with MAX_LIMBS = 2 * MAX_WORDS limbs of buf, so 2 * x.len() <= N; and i < x.len(), so 2 * i + 1 < 2 * x.len()"
)]
fn limbs<'a, const N: usize>(x: &[u64], buf: &'a mut [Limb; N]) -> &'a [Limb] {
    let buf = &mut buf[..2 * x.len()];
    for i in 0..x.len() {
        buf[2 * i] = x[i] as u32;
        buf[2 * i + 1] = (x[i] >> 32) as u32;
    }
    buf
}

/// Joins pairs of `x`'s limbs into the words of `z`, as far as both go.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "i < n <= x.len() / 2, so 2 * i + 1 < x.len(), and i < n <= z.len()"
)]
fn join(x: &[Limb], z: &mut [u64]) {
    let n = z.len().min(x.len() / 2);
    for i in 0..n {
        z[i] = u64::from(x[2 * i]) | u64::from(x[2 * i + 1]) << 32;
    }
}

#[path = "mont.rs"]
#[allow(
    clippy::allow_attributes,
    clippy::duplicate_mod,
    reason = "shared with `limb64`"
)]
pub(crate) mod mont;
#[path = "p256.rs"]
#[allow(
    clippy::allow_attributes,
    clippy::duplicate_mod,
    reason = "shared with `limb64`"
)]
pub(crate) mod p256;
#[path = "p256_mul32.rs"]
mod p256_mul;
#[path = "p384.rs"]
#[allow(
    clippy::allow_attributes,
    clippy::duplicate_mod,
    reason = "shared with `limb64`"
)]
pub(crate) mod p384;
#[path = "p384_mul32.rs"]
mod p384_mul;
#[path = "p521.rs"]
#[allow(
    clippy::allow_attributes,
    clippy::duplicate_mod,
    reason = "shared with `limb64`"
)]
pub(crate) mod p521;
#[path = "safegcd.rs"]
#[allow(
    clippy::allow_attributes,
    clippy::duplicate_mod,
    reason = "shared with `limb64`"
)]
pub(crate) mod safegcd;
