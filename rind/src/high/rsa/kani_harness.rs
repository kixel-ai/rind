// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Kani's bounded proofs that RSA key parsing neither panics, overflows, nor
//! indexes out of bounds, up to each harness's bound, as in
//! `high/asn1/kani_harness.rs`. They stop where parsing ends: the modulus
//! and exponent `RsaPublicKey::new` checks, and the private key's
//! arithmetic, are past what a model checker can explore, and the Lean
//! `PanicFree` theorems cover them.

use super::{
    pkcs1_components, pkcs8_private_components, private_components, public_exponent,
    spki_components,
};

/// PKCS#1 `RSAPublicKey`, over every input up to 16 bytes: the shortest it
/// takes, two one-byte INTEGERs, is 8.
#[kani::proof]
#[kani::unwind(16)]
fn pkcs1_public_key_never_panics() {
    let der: [u8; 16] = kani::any();
    let _ = pkcs1_components(kani::slice::any_slice_of_array(&der));
}

/// An RSA `SubjectPublicKeyInfo`, over every input up to 32 bytes: the
/// shortest it takes, `rsaEncryption` with `NULL` around that shortest
/// `RSAPublicKey`, is 28.
#[kani::proof]
#[kani::unwind(32)]
fn spki_public_key_never_panics() {
    let der: [u8; 32] = kani::any();
    let _ = spki_components(kani::slice::any_slice_of_array(&der));
}

/// PKCS#1 `RSAPrivateKey`, over every input up to 32 bytes: the shortest it
/// takes, a version and eight one-byte INTEGERs, is 29.
#[kani::proof]
#[kani::unwind(32)]
fn pkcs1_private_key_never_panics() {
    let der: [u8; 32] = kani::any();
    let _ = private_components(kani::slice::any_slice_of_array(&der));
}

/// PKCS#8 around an `RSAPrivateKey`, over every input up to 40 bytes: every
/// refusal of the document, and of a private key too short to be whole; the
/// shortest whole key, 51 bytes, is past the bound.
#[kani::proof]
#[kani::unwind(40)]
fn pkcs8_private_key_never_panics() {
    let der: [u8; 40] = kani::any();
    let _ = pkcs8_private_components(kani::slice::any_slice_of_array(&der));
}

/// The public exponent, over every exponent up to 12 bytes, past the 8 a
/// `u64` holds. One it returns came from at most 8.
#[kani::proof]
#[kani::unwind(13)]
fn public_exponent_never_panics() {
    let e: [u8; 12] = kani::any();
    let e = kani::slice::any_slice_of_array(&e);
    if public_exponent(e).is_ok() {
        assert!(e.len() <= 8);
    }
}

/// Kani's own check, run with the harnesses above: `public_exponent` without
/// its length check, accumulating by multiplication, as a broken parser
/// would, must overflow over `public_exponent_never_panics`'s input and
/// bound, or that harness proves nothing.
#[kani::proof]
#[kani::should_panic]
#[kani::unwind(13)]
fn planted_overflow_is_caught() {
    let e: [u8; 12] = kani::any();
    let _ = planted_public_exponent(kani::slice::any_slice_of_array(&e));
}

/// `public_exponent` with its length check removed.
fn planted_public_exponent(e: &[u8]) -> u64 {
    let mut value = 0u64;
    for &byte in e {
        value = value * 256 + u64::from(byte);
    }
    value
}
