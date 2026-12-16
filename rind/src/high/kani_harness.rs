// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Kani's bounded proofs that the key-document parsers and the public-key
//! loaders that do no arithmetic neither panic, overflow, nor index out of
//! bounds on any input up to each harness's bound, as in
//! `asn1/kani_harness.rs`. The loaders that go on to curve or RSA arithmetic
//! are checked here up to where that arithmetic begins, which is past what a
//! model checker can explore; the Lean `PanicFree` theorems cover them whole.
//! That leaves a loader these harnesses call whole only where it does no
//! arithmetic; elsewhere a harness calls the same decoder the loader does,
//! named in its comment, and stops before the arithmetic. Each unwind bound
//! is its array's length plus one, which a loop that walks a whole input
//! needs, and unconfirmed until `sh/kani.sh` runs Kani.

use super::asn1::{self, Type, oid};
use super::{agreement, ecdsa, ed448, ed25519, hpke, kem, pkcs8, sec1, spki};
use crate::error::Error;
use crate::low::Entry;

/// An EC `SubjectPublicKeyInfo` on P-256, as ECDSA and ECDH keys name it,
/// over every input up to 32 bytes: the shortest it takes,
/// `id-ecPublicKey` with the curve and an empty key, is 26.
#[kani::proof]
#[kani::unwind(33)]
fn spki_never_panics() {
    let der: [u8; 32] = kani::any();
    let _ = spki::decode(
        kani::slice::any_slice_of_array(&der),
        &[&oid::id_ecPublicKey, &oid::id_ecDH],
        Some(asn1::Any::ObjectId(oid::id_prime256v1.clone())),
    );
}

/// PKCS#8 on P-256, over every input up to 40 bytes: the shortest it takes, a
/// version, `id-ecPublicKey` with the curve, and an empty private key, is 28,
/// which leaves room for the attributes and public key it may carry.
#[kani::proof]
#[kani::unwind(41)]
fn pkcs8_never_panics() {
    let der: [u8; 40] = kani::any();
    if let Ok(key) = pkcs8::Key::decode(
        kani::slice::any_slice_of_array(&der),
        &[&oid::id_ecPublicKey],
        Some(asn1::Any::ObjectId(oid::id_prime256v1.clone())),
    ) {
        let _ = key.v1_private_key();
        let _ = key.public_key();
    }
}

/// The PKCS#8 documents of RFC 8410's keys, Ed25519's, Ed448's, X25519's,
/// and X448's, down to the `OCTET STRING` around the private key, as their
/// loaders read them, over every input up to 40 bytes: the shortest it takes
/// is 16. The loaders then check the key's length, which refuses every key
/// in range, as the shortest whole one, Ed25519's, takes 48 bytes. The
/// loaders themselves derive the public key from a whole one, past what a
/// model checker can explore, so this calls the `pkcs8::Key::decode` and
/// `OctetString` reads they do first.
#[kani::proof]
#[kani::unwind(41)]
fn rfc8410_pkcs8_never_panics() {
    let der: [u8; 40] = kani::any();
    let algorithm = match kani::any::<u8>() {
        0 => &oid::id_ed25519,
        1 => &oid::id_ed448,
        2 => &oid::id_X25519,
        _ => &oid::id_X448,
    };
    if let Ok(key) = pkcs8::Key::decode(kani::slice::any_slice_of_array(&der), &[algorithm], None) {
        let _ = asn1::OctetString::from_bytes(key.private_key());
        let _ = key.public_key();
    }
}

/// SEC 1's `ECPrivateKey` on P-256, over every input up to 32 bytes: the
/// shortest it takes, a version and an empty private key, is 7, with the
/// curve 19, and with an empty public key too 24.
#[kani::proof]
#[kani::unwind(33)]
fn sec1_never_panics() {
    let der: [u8; 32] = kani::any();
    let _ = sec1::decode(kani::slice::any_slice_of_array(&der), &oid::id_prime256v1);
}

/// PKCS#8 around SEC 1's `ECPrivateKey` on P-256, over every input up to 40
/// bytes: the shortest it takes is 35.
#[kani::proof]
#[kani::unwind(41)]
fn sec1_pkcs8_never_panics() {
    let der: [u8; 40] = kani::any();
    let _ = sec1::decode_pkcs8(kani::slice::any_slice_of_array(&der), &oid::id_prime256v1);
}

/// X9.62 point encodings, over every point up to 12 bytes and every output up
/// to 12: the hybrid rewrite, the choice by prefix, with a decompression that
/// refuses every point standing in for a curve's, and the comparison with an
/// uncompressed point of up to 12 bytes.
#[kani::proof]
// `is_public_key` may compare all 12 bytes of both points, and `memcmp`'s
// loop takes one more unwinding than that to see it has ended.
#[kani::unwind(13)]
fn point_encodings_never_panic() {
    let encoded: [u8; 12] = kani::any();
    let encoded = kani::slice::any_slice_of_array(&encoded);
    let mut output = [0u8; 12];
    let _ = sec1::uncompressed(
        encoded,
        refuse,
        kani::slice::any_slice_of_array_mut(&mut output),
    );
    let uncompressed: [u8; 12] = kani::any();
    let _ = sec1::is_public_key(kani::slice::any_slice_of_array(&uncompressed), encoded);
}

fn refuse<'a>(_: &[u8], _: &'a mut [u8]) -> Result<&'a [u8], Error> {
    Err(Error::WrongLength)
}

/// An ECDSA public key's copy before its curve parses it, over every point up
/// to 136 bytes, past P-521's 133.
#[kani::proof]
fn ecdsa_point_copy_never_panics() {
    let encoded: [u8; 136] = kani::any();
    if let Ok(point) = ecdsa::EncodedPoint::copy_from(kani::slice::any_slice_of_array(&encoded)) {
        assert!(point.as_ref().len() <= 133);
    }
}

/// An X25519 or X448 peer's public key, which takes any value of its length,
/// whole, over every input up to 64 bytes, past X448's 56.
#[kani::proof]
#[kani::unwind(65)]
fn montgomery_public_key_never_panics() {
    let bytes: [u8; 64] = kani::any();
    let algorithm = if kani::any() {
        &agreement::X25519
    } else {
        &agreement::X448
    };
    let _ = agreement::PublicKey::new(algorithm, kani::slice::any_slice_of_array(&bytes));
}

/// An X25519 public key's `SubjectPublicKeyInfo`, whole, over every input up
/// to 48 bytes: the shortest it takes, with a 32-byte key, is 44.
#[kani::proof]
#[kani::unwind(49)]
fn x25519_spki_never_panics() {
    let der: [u8; 48] = kani::any();
    let _ =
        agreement::PublicKey::from_spki(&agreement::X25519, kani::slice::any_slice_of_array(&der));
}

/// An HPKE recipient's DHKEM(X25519) or DHKEM(X448) public key, whole, over
/// every input up to 64 bytes, past X448's 56.
#[kani::proof]
#[kani::unwind(65)]
fn hpke_montgomery_public_key_never_panics() {
    let bytes: [u8; 64] = kani::any();
    let kem = if kani::any() {
        &hpke::DHKEM_X25519_HKDF_SHA256
    } else {
        &hpke::DHKEM_X448_HKDF_SHA512
    };
    let _ = hpke::PublicKey::new(kem, kani::slice::any_slice_of_array(&bytes));
}

/// An HPKE recipient's DHKEM(P-256) public key, up to where its point is
/// parsed: every input up to 64 bytes, short of the 65 of an uncompressed
/// point, is refused by its length.
#[kani::proof]
#[kani::unwind(65)]
fn hpke_p256_short_public_key_is_refused() {
    let bytes: [u8; 64] = kani::any();
    let key = hpke::PublicKey::new(
        &hpke::DHKEM_P256_HKDF_SHA256,
        kani::slice::any_slice_of_array(&bytes),
    );
    assert!(key.is_err());
}

/// An HPKE recipient's DHKEM(P-256) public key of 65 bytes whose first byte
/// marks a hybrid point, which RFC 9180 does not define and `PublicKey::new`
/// refuses before the point is parsed.
#[kani::proof]
#[kani::unwind(66)]
fn hpke_p256_hybrid_public_key_is_refused() {
    let bytes: [u8; 65] = kani::any();
    kani::assume(bytes[0] == 0x06 || bytes[0] == 0x07);
    assert!(hpke::PublicKey::new(&hpke::DHKEM_P256_HKDF_SHA256, &bytes).is_err());
}

/// An HPKE recipient's ML-KEM-512, -768, -1024, and MLKEM768-X25519 public
/// keys, up to where their coefficients are checked: every input up to 799
/// bytes, short of ML-KEM-512's 800, the shortest, is refused by its length.
#[kani::proof]
fn hpke_pq_short_public_key_is_refused() {
    let _entry = Entry::new_public();
    let bytes: [u8; 799] = kani::any();
    let bytes = kani::slice::any_slice_of_array(&bytes);
    assert!(hpke::PublicKey::new(&hpke::ML_KEM_512, bytes).is_err());
    assert!(hpke::PublicKey::new(&hpke::ML_KEM_768, bytes).is_err());
    assert!(hpke::PublicKey::new(&hpke::ML_KEM_1024, bytes).is_err());
    assert!(hpke::PublicKey::new(&hpke::MLKEM768_X25519, bytes).is_err());
}

/// The ciphertexts of ML-KEM-512, -768, and -1024 and X-Wing, over every
/// input up to 1569 bytes, past ML-KEM-1024's 1568: each takes exactly its
/// length. HPKE's `decapsulate` takes `enc` through this same
/// `Ciphertext::new`, but it needs a decapsulation key, whose seed expansion
/// is past what a model checker can explore, so the harness calls it here.
#[kani::proof]
fn kem_ciphertext_never_panics() {
    let enc: [u8; 1569] = kani::any();
    let enc = kani::slice::any_slice_of_array(&enc);
    assert_eq!(
        kem::Ciphertext::<kem::MlKem512>::new(enc).is_ok(),
        enc.len() == 768
    );
    assert_eq!(
        kem::Ciphertext::<kem::MlKem768>::new(enc).is_ok(),
        enc.len() == 1088
    );
    assert_eq!(
        kem::Ciphertext::<kem::MlKem1024>::new(enc).is_ok(),
        enc.len() == 1568
    );
    assert_eq!(
        kem::Ciphertext::<kem::XWing>::new(enc).is_ok(),
        enc.len() == 1120
    );
}

/// Ed25519's and Ed448's small-order refusals, which their `PublicKey::new`
/// runs before decoding the point, whole, over every encoding up to 64
/// bytes, past Ed448's 57. Point decoding, which follows, is curve
/// arithmetic.
#[kani::proof]
#[kani::unwind(65)]
fn eddsa_small_order_never_panics() {
    let _entry = Entry::new_public();
    let bytes: [u8; 64] = kani::any();
    let bytes = kani::slice::any_slice_of_array(&bytes);
    let _ = ed25519::has_small_order(bytes);
    let _ = ed448::has_small_order(bytes);
}

/// An Ed25519 or Ed448 public key's `SubjectPublicKeyInfo`, as their
/// `PublicKey::from_spki` reads it, then the small-order refusal the key
/// goes to, over every input up to 48 bytes: the shortest Ed25519 one it
/// takes, with its 32-byte key, is 44. `PublicKey::from_spki` follows this
/// decode with the point's decompression, past what a model checker can
/// explore, so this calls `spki::decode` and the small-order refusal that
/// precede it. A signature's length check, which `verify` makes on such a
/// decoded key, is past it too.
#[kani::proof]
#[kani::unwind(49)]
fn eddsa_spki_never_panics() {
    let _entry = Entry::new_public();
    let der: [u8; 48] = kani::any();
    let der = kani::slice::any_slice_of_array(&der);
    if kani::any() {
        if let Ok(key) = spki::decode(der, &[&oid::id_ed25519], None) {
            let _ = ed25519::has_small_order(key);
        }
    } else if let Ok(key) = spki::decode(der, &[&oid::id_ed448], None) {
        let _ = ed448::has_small_order(key);
    }
}
