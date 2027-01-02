// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

#[cfg(target_os = "none")]
use alloc::vec::Vec;

#[cfg(feature = "ml-dsa")]
use rind::ml_dsa::{self, MlDsa44, MlDsa65, MlDsa87, ParameterSet};
use rind::{Error, ecdsa, ed25519, rsa};

// Each reader of a generated key pair's public key sees the same key,
// whichever reads first.
#[cfg_attr(not(target_os = "none"), test)]
pub(crate) fn ecdsa_generated_public_key_agrees_whichever_reads_first() {
    fn check<S: ecdsa::Scheme>() {
        type Reader<S> = fn(&ecdsa::KeyPair<S>) -> Vec<u8>;
        let readers: [Reader<S>; 4] = [
            |pair| pair.public_key().as_ref().to_vec(),
            |pair| pair.public_key().to_spki().as_ref().to_vec(),
            |pair| {
                let pkcs8 = pair.to_pkcs8();
                let loaded = ecdsa::KeyPair::<S>::from_pkcs8(pkcs8.as_ref()).unwrap();
                loaded.public_key().to_spki().as_ref().to_vec()
            },
            |pair| {
                let sec1 = pair.to_sec1();
                let loaded = ecdsa::KeyPair::<S>::from_sec1(sec1.as_ref()).unwrap();
                loaded.public_key().to_spki().as_ref().to_vec()
            },
        ];
        for first in 0..readers.len() {
            let pair = ecdsa::KeyPair::<S>::generate().unwrap();
            readers[first](&pair);
            let point = pair.public_key().as_ref().to_vec();
            let spki = pair.public_key().to_spki().as_ref().to_vec();
            for (i, reader) in readers.iter().enumerate() {
                let read = reader(&pair);
                let expected = if i == 0 { &point } else { &spki };
                assert_eq!(&read, expected, "{first} first, {i}");
            }
        }
    }
    check::<ecdsa::P256Sha256Asn1>();
    check::<ecdsa::P256Sha256Fixed>();
    check::<ecdsa::P384Sha384Asn1>();
    check::<ecdsa::P384Sha384Fixed>();
    check::<ecdsa::P521Sha512Asn1>();
    check::<ecdsa::P521Sha512Fixed>();
}

// Keys that keep a value their uses build, an ECDSA key pair's public key and
// an ML-DSA public key's expansion, shared by threads that race to build it,
// sign and verify as on one thread: ThreadSanitizer, in `sanitizers.yml`,
// fails a read of the kept value that races its build.
#[test]
// wasm32-wasip2 cannot spawn threads.
#[cfg(not(target_family = "wasm"))]
fn keys_shared_across_threads() {
    let pair = ecdsa::KeyPair::<ecdsa::P256Sha256Asn1>::generate().unwrap();
    #[cfg(feature = "ml-dsa")]
    let (public, signature) = {
        let signer = ml_dsa::KeyPair::<MlDsa44>::generate().unwrap();
        let public = ml_dsa::PublicKey::<MlDsa44>::new(signer.public_key().as_ref()).unwrap();
        (
            public,
            signer.sign(ml_dsa::Context::EMPTY, b"message").unwrap(),
        )
    };
    std::thread::scope(|s| {
        for _ in 0..4 {
            s.spawn(|| {
                for _ in 0..2 {
                    let ecdsa = pair.sign(b"message").unwrap();
                    pair.public_key()
                        .verify(b"message", ecdsa.as_ref())
                        .unwrap();
                    #[cfg(feature = "ml-dsa")]
                    public
                        .verify(ml_dsa::Context::EMPTY, b"message", signature.as_ref())
                        .unwrap();
                }
            });
        }
    });
}

struct EcdsaCase {
    scheme: core::any::TypeId,
    sign: fn() -> (Vec<u8>, ecdsa::Signature),
    verify: fn(&[u8], &[u8]) -> Result<(), Error>,
    digest: fn(),
}

fn ecdsa_algorithms() -> [EcdsaCase; 18] {
    use rind::digest::{Sha256, Sha384, Sha512};
    fn case<S: ecdsa::Scheme<Hash = H>, H: rind::digest::Algorithm>() -> EcdsaCase {
        EcdsaCase {
            scheme: core::any::TypeId::of::<S>(),
            sign: || {
                let pair = ecdsa::KeyPair::<S>::generate().unwrap();
                let signature = pair.sign(b"message").unwrap();
                let encoded = pair.public_key();
                encoded.verify(b"message", signature.as_ref()).unwrap();
                assert_eq!(
                    encoded.verify(b"other", signature.as_ref()),
                    Err(Error::BadSignature)
                );
                (encoded.as_ref().to_vec(), signature)
            },
            verify: |point, signature| {
                ecdsa::PublicKey::<S>::new(point)?.verify(b"message", signature)
            },
            digest: check_ecdsa_digest::<S>,
        }
    }
    [
        case::<ecdsa::P256Sha256Asn1, Sha256>(),
        case::<ecdsa::P256Sha256Fixed, Sha256>(),
        case::<ecdsa::P256Sha384Asn1, Sha384>(),
        case::<ecdsa::P256Sha384Fixed, Sha384>(),
        case::<ecdsa::P256Sha512Asn1, Sha512>(),
        case::<ecdsa::P256Sha512Fixed, Sha512>(),
        case::<ecdsa::P384Sha256Asn1, Sha256>(),
        case::<ecdsa::P384Sha256Fixed, Sha256>(),
        case::<ecdsa::P384Sha384Asn1, Sha384>(),
        case::<ecdsa::P384Sha384Fixed, Sha384>(),
        case::<ecdsa::P384Sha512Asn1, Sha512>(),
        case::<ecdsa::P384Sha512Fixed, Sha512>(),
        case::<ecdsa::P521Sha256Asn1, Sha256>(),
        case::<ecdsa::P521Sha256Fixed, Sha256>(),
        case::<ecdsa::P521Sha384Asn1, Sha384>(),
        case::<ecdsa::P521Sha384Fixed, Sha384>(),
        case::<ecdsa::P521Sha512Asn1, Sha512>(),
        case::<ecdsa::P521Sha512Fixed, Sha512>(),
    ]
}

#[test]
fn ecdsa_verifies_only_under_its_algorithm() {
    let schemes = ecdsa_algorithms();
    for (i, signer) in schemes.iter().enumerate() {
        let (point, signature) = (signer.sign)();
        for (j, verifier) in schemes.iter().enumerate() {
            let result = (verifier.verify)(&point, signature.as_ref());
            assert_eq!(result.is_ok(), i == j, "signer {i}, verifier {j}");
        }
    }
}

// Wycheproof lacks P-256/SHA-384 and P-521/SHA-256 or SHA-384 vectors.
#[test]
#[cfg(not(any(miri, target_family = "wasm")))]
fn ecdsa_verification_matches_aws_lc_rs() {
    use aws_lc_rs::signature as theirs;
    fn check<S: ecdsa::Scheme>(theirs: &'static theirs::EcdsaVerificationAlgorithm) {
        let pair = ecdsa::KeyPair::<S>::generate().unwrap();
        let signature = pair.sign(b"message").unwrap();
        let encoded = pair.public_key();
        theirs::UnparsedPublicKey::new(theirs, encoded.as_ref())
            .verify(b"message", signature.as_ref())
            .unwrap_or_else(|_| panic!("aws-lc-rs refused {}", core::any::type_name::<S>()));

        encoded.verify(b"message", signature.as_ref()).unwrap();
        assert_eq!(
            encoded.verify(b"other", signature.as_ref()),
            Err(Error::BadSignature)
        );
    }
    check::<ecdsa::P256Sha256Asn1>(&theirs::ECDSA_P256_SHA256_ASN1);
    check::<ecdsa::P256Sha384Asn1>(&theirs::ECDSA_P256_SHA384_ASN1);
    check::<ecdsa::P256Sha512Asn1>(&theirs::ECDSA_P256_SHA512_ASN1);
    check::<ecdsa::P384Sha256Asn1>(&theirs::ECDSA_P384_SHA256_ASN1);
    check::<ecdsa::P384Sha384Asn1>(&theirs::ECDSA_P384_SHA384_ASN1);
    check::<ecdsa::P384Sha512Asn1>(&theirs::ECDSA_P384_SHA512_ASN1);
    check::<ecdsa::P521Sha256Asn1>(&theirs::ECDSA_P521_SHA256_ASN1);
    check::<ecdsa::P521Sha384Asn1>(&theirs::ECDSA_P521_SHA384_ASN1);
    check::<ecdsa::P521Sha512Asn1>(&theirs::ECDSA_P521_SHA512_ASN1);
    check::<ecdsa::P256Sha256Fixed>(&theirs::ECDSA_P256_SHA256_FIXED);
    check::<ecdsa::P384Sha384Fixed>(&theirs::ECDSA_P384_SHA384_FIXED);
    check::<ecdsa::P521Sha512Fixed>(&theirs::ECDSA_P521_SHA512_FIXED);
}
#[test]
fn ecdsa_pins_the_digest_hash() {
    for case in ecdsa_algorithms() {
        (case.digest)();
    }
}

fn check_ecdsa_digest<S: ecdsa::Scheme>() {
    use rind::digest::digest;
    let pair = ecdsa::KeyPair::<S>::generate().unwrap();
    let loaded = ecdsa::KeyPair::<S>::from_pkcs8(pair.to_pkcs8().as_ref()).unwrap();
    let parsed = ecdsa::PublicKey::<S>::new(loaded.public_key().as_ref()).unwrap();
    use crate::unit::ct;

    // ctgrind marks the key secret too. Only the hash identifier is public.
    let mut message = [0xa5; 100];
    ct::secret_slice(&mut message);
    let hash = digest::<S::Hash>(&message);
    let signature = ct::into_public(pair.sign_digest(&hash).unwrap());
    let hash = ct::into_public(hash);
    let message = ct::into_public(message);
    parsed.verify(&message, signature.as_ref()).unwrap();
    let signed_message = pair.sign(&message).unwrap();
    parsed
        .verify_digest(&hash, signed_message.as_ref())
        .unwrap();

    let other = digest::<S::Hash>(b"other");
    for key in [&parsed, pair.public_key()] {
        assert_eq!(
            key.verify_digest(&other, signature.as_ref()),
            Err(Error::BadSignature)
        );
    }
}

#[cfg_attr(not(target_os = "none"), test)]
pub(crate) fn rsa_signs_as_long_as_the_modulus() {
    use rind::rsa::{KeyPair, PublicKey, sign, verify};

    let pair = KeyPair::from_pkcs1(include_bytes!(
        "../../../../../rind/src/high/rsa/rsa2048.der"
    ))
    .unwrap();
    let signature = pair.sign(&sign::PSS_SHA256, b"message").unwrap();
    assert_eq!(signature.as_ref().len(), 256);

    let public_key = pair.public_key();
    public_key
        .verify(&verify::PSS_SHA256, b"message", signature.as_ref())
        .unwrap();
    assert_eq!(
        public_key.verify(&verify::PSS_SHA256, b"other", signature.as_ref()),
        Err(Error::BadSignature)
    );
    assert_eq!(
        public_key.verify(&verify::PKCS1_SHA256, b"message", signature.as_ref()),
        Err(Error::BadSignature)
    );

    // The encoding parses back.
    PublicKey::from_pkcs1(public_key.as_ref())
        .unwrap()
        .verify(&verify::PSS_SHA256, b"message", signature.as_ref())
        .unwrap();
}

#[cfg_attr(not(target_os = "none"), test)]
pub(crate) fn ed25519_seed_round_trips() {
    use rind::ed25519::KeyPair;

    // The seed stays secret, so ctgrind checks the copy out and the load
    // back in.
    let pair = KeyPair::generate().unwrap();
    let seed = pair.to_seed();
    let public = pair.public_key();
    let reloaded = KeyPair::from_seed_and_public_key(seed.as_bytes(), public).unwrap();
    assert_eq!(reloaded.to_pkcs8().as_ref(), pair.to_pkcs8().as_ref());
}

#[test]
fn public_keys_round_trip_through_spki() {
    /// Parses an SPKI as one kind of key, returning its encoding.
    type Parse = fn(&[u8]) -> Result<Vec<u8>, Error>;

    let rsa = rsa::KeyPair::from_pkcs1(include_bytes!(
        "../../../../../rind/src/high/rsa/rsa2048.der"
    ))
    .unwrap();
    let ed25519 = ed25519::KeyPair::generate().unwrap();
    // Each kind of key: its encoding, its SPKI, and its parser.
    let mut keys: Vec<(String, Vec<u8>, Vec<u8>, Parse)> = vec![
        (
            "RSA".into(),
            rsa.public_key().as_ref().to_vec(),
            rsa.public_key().to_spki().as_ref().to_vec(),
            |der| rsa::PublicKey::from_spki(der).map(|key| key.as_ref().to_vec()),
        ),
        (
            "Ed25519".into(),
            ed25519.public_key().as_ref().to_vec(),
            ed25519.public_key().to_spki().as_ref().to_vec(),
            |der| ed25519::PublicKey::from_spki(der).map(|key| key.as_ref().to_vec()),
        ),
    ];
    #[cfg(feature = "ml-dsa")]
    {
        let ml_dsa = ml_dsa::KeyPair::<MlDsa44>::generate().unwrap();
        keys.push((
            "ML-DSA-44".into(),
            ml_dsa.public_key().as_ref().to_vec(),
            ml_dsa.public_key().to_spki().as_ref().to_vec(),
            |der| ml_dsa::PublicKey::<MlDsa44>::from_spki(der).map(|key| key.as_ref().to_vec()),
        ));
    }
    fn ec<S: ecdsa::Scheme>() -> (String, Vec<u8>, Vec<u8>, Parse) {
        let pair = ecdsa::KeyPair::<S>::generate().unwrap();
        let public = pair.public_key();
        (
            core::any::type_name::<S>().into(),
            public.as_ref().to_vec(),
            public.to_spki().as_ref().to_vec(),
            |der| ecdsa::PublicKey::<S>::from_spki(der).map(|key| key.as_ref().to_vec()),
        )
    }
    keys.push(ec::<ecdsa::P256Sha256Asn1>());
    keys.push(ec::<ecdsa::P384Sha384Asn1>());
    keys.push(ec::<ecdsa::P521Sha512Asn1>());
    for (kind, key, spki, parse) in &keys {
        assert_eq!(parse(spki).unwrap(), *key, "{kind}");
        // The bare key is no SPKI.
        assert!(parse(key).is_err(), "{kind}");
        // Nor is another kind's.
        for (other, _, other_spki, _) in &keys {
            assert_eq!(kind == other, parse(other_spki).is_ok(), "{kind} {other}");
        }
    }
}

/// A cloned public key verifies what the original does, with an expansion
/// of its own, and a cloned signature is the same bytes.
#[cfg(feature = "ml-dsa")]
#[test]
fn post_quantum_clones_verify() {
    let key = ml_dsa::KeyPair::<MlDsa44>::generate().unwrap();
    let signature = key.sign(ml_dsa::Context::EMPTY, b"message").unwrap();
    let copy = signature.clone();
    assert_eq!(copy.as_ref(), signature.as_ref());
    let public_key = key.public_key().clone();
    for _ in 0..2 {
        public_key
            .verify(ml_dsa::Context::EMPTY, b"message", copy.as_ref())
            .unwrap();
    }
    assert_eq!(public_key.as_ref(), key.public_key().as_ref());
    let clone = public_key.clone();
    clone
        .verify(ml_dsa::Context::EMPTY, b"message", signature.as_ref())
        .unwrap();
}

/// Ed25519 and RSA signatures show as their bytes.
#[test]
fn signatures_debug_as_bytes() {
    let key = ed25519::KeyPair::from_seed(&[7; 32]);
    let signature = key.sign(b"message");
    assert_eq!(
        format!("{signature:?}"),
        format!("Signature({:?})", signature.as_ref())
    );
    let key = rsa::KeyPair::from_pkcs8(include_bytes!(
        "../../../../../rind/src/high/rsa/rsa2048.pkcs8.der"
    ))
    .unwrap();
    let signature = key.sign(&rsa::sign::PKCS1_SHA256, b"message").unwrap();
    assert_eq!(
        format!("{signature:?}"),
        format!("Signature({:?})", signature.as_ref())
    );
}

/// A modulus a bit under an algorithm's floor verifies only once the floor is
/// counted in whole bytes, as ring counts it.
#[cfg_attr(not(target_os = "none"), test)]
pub(crate) fn byte_floor_takes_a_modulus_a_bit_short() {
    let key = rsa::KeyPair::from_pkcs1(include_bytes!(
        "../../../../../rind/src/high/rsa/rsa2047.der"
    ))
    .unwrap();
    assert_eq!(key.public_key().modulus_bits(), 2047);
    let signature = key.sign(&rsa::sign::PKCS1_SHA256, b"message").unwrap();
    let public = key.public_key();

    let bits = rsa::verify::PKCS1_SHA256.floor_in_bytes();
    assert!(
        public
            .verify(&rsa::verify::PKCS1_SHA256, b"message", signature.as_ref())
            .is_err()
    );
    public
        .verify(&bits, b"message", signature.as_ref())
        .unwrap();
}

/// A message given in pieces takes a context of at most 255 bytes, as one
/// given whole does; a signer's or verifier's clone goes on from the same
/// pieces; and neither shows more than its algorithm.
#[cfg_attr(not(target_os = "none"), test)]
#[cfg(feature = "ml-dsa")]
pub(crate) fn ml_dsa_streams() {
    ml_dsa_streams_as::<MlDsa44>("ML-DSA-44");
    ml_dsa_streams_as::<MlDsa65>("ML-DSA-65");
    ml_dsa_streams_as::<MlDsa87>("ML-DSA-87");
}

#[cfg(feature = "ml-dsa")]
fn ml_dsa_streams_as<P: ParameterSet>(name: &str) {
    let pair = ml_dsa::KeyPair::<P>::generate().unwrap();
    let public = pair.public_key();
    assert_eq!(
        format!("{public:?}"),
        format!(
            "PublicKey {{ algorithm: {name}, bytes: {:?} }}",
            public.as_ref()
        )
    );
    assert_eq!(ml_dsa::Context::EMPTY, ml_dsa::Context::new(b"").unwrap());
    assert!(ml_dsa::Context::new(&[0; 255]).is_ok());
    assert_eq!(ml_dsa::Context::new(&[0; 256]), Err(Error::WrongLength));
    let context = ml_dsa::Context::new(&[7; 255]).unwrap();

    let mut signer = pair.signer(context);
    assert_eq!(
        format!("{signer:?}"),
        format!("Signer {{ algorithm: {name}, .. }}")
    );
    signer.update(b"mess");
    let mut other = signer.clone();
    signer.update(b"age");
    other.update(b"ing");
    let signature = signer.sign().unwrap();
    public
        .verify(context, b"messing", other.sign().unwrap().as_ref())
        .unwrap();

    let mut verifier = public.verifier(context);
    assert_eq!(
        format!("{verifier:?}"),
        format!("Verifier {{ algorithm: {name}, .. }}")
    );
    verifier.update(b"mess");
    let mut other = verifier.clone();
    verifier.update(b"age");
    other.update(b"ing");
    verifier.verify(signature.as_ref()).unwrap();
    assert_eq!(
        other.verify(signature.as_ref()).expect_err("accepted"),
        Error::BadSignature
    );
}

// A caller generic over the parameter set may rely on the auto traits of every
// ML-DSA key and signature. Compiling it is the test.
#[test]
#[cfg(feature = "ml-dsa")]
fn ml_dsa_generic_auto_traits() {
    use std::panic::{RefUnwindSafe, UnwindSafe};

    fn all<T: Send + Sync + Unpin + UnwindSafe + RefUnwindSafe>() {}
    fn every<P: ParameterSet>() {
        all::<ml_dsa::PublicKey<P>>();
        all::<ml_dsa::KeyPair<P>>();
        all::<ml_dsa::Signer<'_, P>>();
        all::<ml_dsa::Verifier<'_, P>>();
        all::<ml_dsa::Signature<P>>();
    }
    every::<MlDsa44>();
    every::<MlDsa65>();
    every::<MlDsa87>();
}

#[test]
fn ecdsa_cloned_public_key_outlives_signer() {
    fn check<S: ecdsa::Scheme>() {
        let pair = ecdsa::KeyPair::<S>::generate().unwrap();
        let signature = pair.sign(b"message").unwrap();
        let original = pair.public_key();
        // The second verification keeps a table, which the second clone copies.
        let clones = [(); 2].map(|()| {
            original.verify(b"message", signature.as_ref()).unwrap();
            original.clone()
        });
        for cloned in &clones {
            assert_eq!(cloned.as_ref(), original.as_ref());
        }
        drop(pair);
        for cloned in clones {
            cloned.verify(b"message", signature.as_ref()).unwrap();
            assert_eq!(
                cloned.verify(b"changed", signature.as_ref()),
                Err(Error::BadSignature)
            );
        }
    }
    check::<ecdsa::P256Sha256Asn1>();
    check::<ecdsa::P256Sha256Fixed>();
    check::<ecdsa::P384Sha384Asn1>();
    check::<ecdsa::P384Sha384Fixed>();
    check::<ecdsa::P521Sha512Asn1>();
    check::<ecdsa::P521Sha512Fixed>();
}

#[test]
fn ecdsa_algorithms_are_distinct() {
    crate::unit::assert_distinct(&ecdsa_algorithms().each_ref().map(|case| &case.scheme));
}

#[test]
fn rsa_algorithms_are_distinct() {
    use rind::rsa::verify::legacy;
    use rind::rsa::{sign, verify};

    crate::unit::assert_distinct(&[
        &sign::PKCS1_SHA256,
        &sign::PKCS1_SHA384,
        &sign::PKCS1_SHA512,
        &sign::PSS_SHA256,
        &sign::PSS_SHA384,
        &sign::PSS_SHA512,
    ]);
    crate::unit::assert_distinct(&[
        &verify::PKCS1_SHA256,
        &verify::PKCS1_SHA384,
        &verify::PKCS1_SHA512,
        &verify::PSS_SHA256,
        &verify::PSS_SHA384,
        &verify::PSS_SHA512,
        &verify::PSS_SHA256_ANY_SALT,
        &verify::PSS_SHA384_ANY_SALT,
        &verify::PSS_SHA512_ANY_SALT,
        &legacy::PKCS1_SHA1,
        &legacy::PKCS1_1024_SHA1,
        &legacy::PKCS1_1024_SHA256,
        &legacy::PKCS1_1024_SHA512,
        &legacy::PKCS1_3072_SHA384,
    ]);
}

// Algorithms built at run time compare by what they verify and their floor,
// not by address.
#[test]
fn rsa_built_algorithms_compare_by_value() {
    use rind::rsa::verify::legacy;
    use rind::rsa::{PssSaltLength, SigningAlgorithm, VerificationAlgorithm, sign, verify};

    let floored = verify::PKCS1_SHA256.floor_in_bytes();
    assert_eq!(floored, verify::PKCS1_SHA256.floor_in_bytes());
    assert_ne!(floored, verify::PKCS1_SHA256);
    assert_ne!(floored, legacy::PKCS1_1024_SHA256.floor_in_bytes());
    // Flooring again changes nothing.
    assert_eq!(floored.floor_in_bytes(), floored);

    let custom = |len| VerificationAlgorithm::pss_sha256(PssSaltLength::Custom(len));
    assert_eq!(custom(20), custom(20));
    assert_ne!(custom(20), custom(21));
    assert_ne!(
        custom(20),
        VerificationAlgorithm::pss_sha384(PssSaltLength::Custom(20))
    );
    assert_ne!(
        custom(20),
        VerificationAlgorithm::pss_sha256(PssSaltLength::Max)
    );
    assert_ne!(
        VerificationAlgorithm::pss_sha256(PssSaltLength::Max),
        verify::PSS_SHA256_ANY_SALT
    );
    // A salt as long as the hash names its length apart from the hash's, as
    // `Debug` shows.
    assert_ne!(custom(32), verify::PSS_SHA256);

    let custom = |len| SigningAlgorithm::pss_sha256(PssSaltLength::Custom(len));
    assert_eq!(custom(20), custom(20));
    assert_ne!(custom(20), custom(21));
    assert_ne!(
        custom(20),
        SigningAlgorithm::pss_sha512(PssSaltLength::Custom(20))
    );
    assert_ne!(custom(20), SigningAlgorithm::pss_sha256(PssSaltLength::Max));
    assert_ne!(custom(32), sign::PSS_SHA256);
}
