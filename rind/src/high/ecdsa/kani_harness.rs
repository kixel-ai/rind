// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Kani's bounded proof that DER ECDSA signature decoding neither panics,
//! overflows, nor indexes out of bounds, up to its bound, as in
//! `high/asn1/kani_harness.rs`. Verification runs it before any curve
//! arithmetic.

use super::der_to_fixed;

/// `der_to_fixed`, the `SEQUENCE { r INTEGER, s INTEGER }` parse and both
/// halves' writes, over every signature up to 16 bytes and every buffer up to
/// 12. The shortest signature it takes, two one-byte INTEGERs, is 8; the
/// longest in range carries two five-byte INTEGERs, so a six-byte half takes
/// one with its leading zero stripped, and a shorter half refuses it.
#[kani::proof]
#[kani::unwind(16)]
fn der_to_fixed_never_panics() {
    let signature: [u8; 16] = kani::any();
    let mut fixed: [u8; 12] = kani::any();
    let _ = der_to_fixed(
        kani::slice::any_slice_of_array(&signature),
        kani::slice::any_slice_of_array_mut(&mut fixed),
    );
}
