// Copyright 2015-2016 Brian Smith.
// SPDX-License-Identifier: ISC
// Modifications copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

use aws_lc_rs::digest;
use aws_lc_rs::digest::{
    SHA1_FOR_LEGACY_USE_ONLY, SHA3_256, SHA3_384, SHA3_512, SHA256, SHA384, SHA512, SHA512_256,
};
use aws_lc_rs::encoding::{AsBigEndian, AsDer, EcPrivateKeyRfc5915Der};
use aws_lc_rs::rand::SystemRandom;
use aws_lc_rs::signature::{
    self, EcdsaCurve, EcdsaKeyPair, EcdsaSignatureFormat, EcdsaSigningAlgorithm,
    EcdsaVerificationAlgorithm, KeyPair, ParsedPublicKey, Signature, UnparsedPublicKey,
    VerificationAlgorithm,
};

use crate::{test, test_file};

// rind-aws-lc-rs: rind has no ECDSA on secp256k1, nor with any digest but these.
const ECDSA_CURVES: [EcdsaCurve; 3] = [EcdsaCurve::P256, EcdsaCurve::P384, EcdsaCurve::P521];
const ECDSA_SIGNATURE_FORMATS: [EcdsaSignatureFormat; 2] =
    [EcdsaSignatureFormat::ASN1, EcdsaSignatureFormat::Fixed];
const ECDSA_SIGNING_DIGESTS: [&digest::Algorithm; 3] = [&SHA256, &SHA384, &SHA512];

/// The length in bytes of a fixed-format (`r || s`) signature for a curve.
fn fixed_signature_len(curve: EcdsaCurve) -> usize {
    match curve {
        EcdsaCurve::P256 => 2 * 32,
        EcdsaCurve::P384 => 2 * 48,
        EcdsaCurve::P521 => 2 * 66,
        _ => unreachable!(),
    }
}

#[test]
fn ecdsa_traits() {
    test::compile_time_assert_send::<EcdsaKeyPair>();
    test::compile_time_assert_sync::<EcdsaKeyPair>();
    test::compile_time_assert_clone::<EcdsaKeyPair>();
    test::compile_time_assert_send::<Signature>();
    test::compile_time_assert_sync::<Signature>();

    test::compile_time_assert_eq::<EcdsaVerificationAlgorithm>();
    test::compile_time_assert_eq::<EcdsaSigningAlgorithm>();
    test::compile_time_assert_eq::<EcdsaCurve>();
    test::compile_time_assert_copy::<EcdsaCurve>();
    test::compile_time_assert_eq::<EcdsaSignatureFormat>();
    test::compile_time_assert_copy::<EcdsaSignatureFormat>();
}

/// The lookups return values equal to the predefined non-legacy ECDSA constants.
#[test]
fn ecdsa_algorithm_lookups_match_constants() {
    macro_rules! assert_lookup {
        ($ty:ident: $($constant:ident = ($curve:ident, $digest:ident, $format:ident);)+) => {
            $(
                let algorithm =
                    $ty::get(EcdsaCurve::$curve, &$digest, EcdsaSignatureFormat::$format).unwrap();
                assert_eq!(*algorithm, signature::$constant, stringify!($constant));
            )+
        };
    }

    assert_lookup! { EcdsaVerificationAlgorithm:
        ECDSA_P256_SHA256_FIXED = (P256, SHA256, Fixed);
        ECDSA_P384_SHA384_FIXED = (P384, SHA384, Fixed);
        ECDSA_P521_SHA256_FIXED = (P521, SHA256, Fixed);
        ECDSA_P521_SHA384_FIXED = (P521, SHA384, Fixed);
        ECDSA_P521_SHA512_FIXED = (P521, SHA512, Fixed);
        ECDSA_P256_SHA256_ASN1 = (P256, SHA256, ASN1);
        ECDSA_P256_SHA384_ASN1 = (P256, SHA384, ASN1);
        ECDSA_P256_SHA512_ASN1 = (P256, SHA512, ASN1);
        ECDSA_P384_SHA256_ASN1 = (P384, SHA256, ASN1);
        ECDSA_P384_SHA384_ASN1 = (P384, SHA384, ASN1);
        ECDSA_P384_SHA512_ASN1 = (P384, SHA512, ASN1);
        ECDSA_P521_SHA256_ASN1 = (P521, SHA256, ASN1);
        ECDSA_P521_SHA384_ASN1 = (P521, SHA384, ASN1);
        ECDSA_P521_SHA512_ASN1 = (P521, SHA512, ASN1);
    }

    assert_lookup! { EcdsaSigningAlgorithm:
        ECDSA_P256_SHA256_FIXED_SIGNING = (P256, SHA256, Fixed);
        ECDSA_P384_SHA384_FIXED_SIGNING = (P384, SHA384, Fixed);
        ECDSA_P521_SHA256_FIXED_SIGNING = (P521, SHA256, Fixed);
        ECDSA_P521_SHA384_FIXED_SIGNING = (P521, SHA384, Fixed);
        ECDSA_P521_SHA512_FIXED_SIGNING = (P521, SHA512, Fixed);
        ECDSA_P256_SHA256_ASN1_SIGNING = (P256, SHA256, ASN1);
        ECDSA_P384_SHA384_ASN1_SIGNING = (P384, SHA384, ASN1);
        ECDSA_P521_SHA256_ASN1_SIGNING = (P521, SHA256, ASN1);
        ECDSA_P521_SHA384_ASN1_SIGNING = (P521, SHA384, ASN1);
        ECDSA_P521_SHA512_ASN1_SIGNING = (P521, SHA512, ASN1);
    }
}

/// The predefined values and accessors remain usable in `const` contexts.
#[test]
fn ecdsa_algorithm_const_accessors() {
    const SIGNING: EcdsaSigningAlgorithm = signature::ECDSA_P384_SHA384_FIXED_SIGNING;
    const VERIFYING_VALUE: EcdsaVerificationAlgorithm = signature::ECDSA_P384_SHA384_FIXED;
    const VERIFYING: &EcdsaVerificationAlgorithm = SIGNING.verification_algorithm();
    const CURVE: EcdsaCurve = SIGNING.curve();
    const DIGEST: &digest::Algorithm = SIGNING.digest_algorithm();
    const FORMAT: EcdsaSignatureFormat = SIGNING.signature_format();

    assert_eq!(CURVE, EcdsaCurve::P384);
    assert_eq!(DIGEST, &SHA384);
    assert_eq!(FORMAT, EcdsaSignatureFormat::Fixed);
    assert_eq!(*VERIFYING, VERIFYING_VALUE);
    assert_eq!(VERIFYING.curve(), CURVE);
    assert_eq!(VERIFYING.digest_algorithm(), DIGEST);
    assert_eq!(VERIFYING.signature_format(), FORMAT);
}

#[test]
fn ecdsa_algorithm_const_selection() {
    // Select a combination that has no named constant.
    const CURVE: EcdsaCurve = EcdsaCurve::P384;
    const FORMAT: EcdsaSignatureFormat = EcdsaSignatureFormat::Fixed;
    const SIGNING: &EcdsaSigningAlgorithm = match EcdsaSigningAlgorithm::get(CURVE, &SHA256, FORMAT)
    {
        Some(algorithm) => algorithm,
        None => panic!("expected a signing algorithm"),
    };
    const VERIFYING: &EcdsaVerificationAlgorithm =
        match EcdsaVerificationAlgorithm::get(CURVE, &SHA256, FORMAT) {
            Some(algorithm) => algorithm,
            None => panic!("expected a verification algorithm"),
        };
    const MESSAGE: &[u8] = b"compile-time ECDSA algorithm selection";

    assert_eq!(SIGNING.verification_algorithm(), VERIFYING);
    let key_pair = EcdsaKeyPair::generate(SIGNING).unwrap();
    let signature = key_pair.sign(&SystemRandom::new(), MESSAGE).unwrap();
    UnparsedPublicKey::new(VERIFYING, key_pair.public_key().as_ref())
        .verify(MESSAGE, signature.as_ref())
        .unwrap();
}

/// Every signing combination resolves to an algorithm with the requested parameters and can
/// generate a key, sign, and verify, including combinations with no predefined constant.
#[test]
fn ecdsa_algorithm_lookup_matrix() {
    const MESSAGE: &[u8] = b"runtime ECDSA algorithm lookup";
    let rng = SystemRandom::new();

    for curve in ECDSA_CURVES {
        for digest_alg in ECDSA_SIGNING_DIGESTS {
            let message_digest = digest::digest(digest_alg, MESSAGE);
            for format in ECDSA_SIGNATURE_FORMATS {
                let signing: &'static EcdsaSigningAlgorithm =
                    EcdsaSigningAlgorithm::get(curve, digest_alg, format).unwrap();
                let verifying: &'static EcdsaVerificationAlgorithm =
                    EcdsaVerificationAlgorithm::get(curve, digest_alg, format).unwrap();
                assert_eq!(signing.verification_algorithm(), verifying);
                assert_eq!(signing.curve(), curve);
                assert_eq!(signing.digest_algorithm(), digest_alg);
                assert_eq!(signing.signature_format(), format);
                assert_eq!(verifying.curve(), curve);
                assert_eq!(verifying.digest_algorithm(), digest_alg);
                assert_eq!(verifying.signature_format(), format);

                let key_pair = EcdsaKeyPair::generate(signing).unwrap();
                assert_eq!(key_pair.algorithm(), signing);
                let public_key = key_pair.public_key().as_ref();
                let parsed_public_key = ParsedPublicKey::new(verifying, public_key)
                    .unwrap_or_else(|err| panic!("{verifying:?}: {err:?}"));
                for signature in [
                    key_pair.sign(&rng, MESSAGE),
                    key_pair.sign_digest(&message_digest),
                ] {
                    let signature = signature.unwrap_or_else(|err| panic!("{signing:?}: {err:?}"));
                    if format == EcdsaSignatureFormat::Fixed {
                        assert_eq!(signature.as_ref().len(), fixed_signature_len(curve));
                    }
                    UnparsedPublicKey::new(verifying, public_key)
                        .verify(MESSAGE, signature.as_ref())
                        .unwrap_or_else(|err| panic!("{verifying:?}: {err:?}"));
                    parsed_public_key
                        .verify_sig(MESSAGE, signature.as_ref())
                        .unwrap_or_else(|err| panic!("{verifying:?}: {err:?}"));
                    parsed_public_key
                        .verify_digest_sig(&message_digest, signature.as_ref())
                        .unwrap_or_else(|err| panic!("{verifying:?}: {err:?}"));
                    verifying
                        .verify_digest_sig(public_key, &message_digest, signature.as_ref())
                        .unwrap_or_else(|err| panic!("{verifying:?}: {err:?}"));
                }
            }
        }
    }
}

#[test]
fn ecdsa_lookups_reject_sha1() {
    // Even a combination with a named legacy verifier is not selectable in const code.
    const _: () = {
        let curve = EcdsaCurve::P521;
        let format = EcdsaSignatureFormat::Fixed;
        match (
            EcdsaSigningAlgorithm::get(curve, &SHA1_FOR_LEGACY_USE_ONLY, format),
            EcdsaVerificationAlgorithm::get(curve, &SHA1_FOR_LEGACY_USE_ONLY, format),
        ) {
            (None, None) => {}
            _ => panic!("SHA-1 must not be selectable"),
        }
    };

    assert_ecdsa_lookups_reject(&SHA1_FOR_LEGACY_USE_ONLY);
}

// rind-aws-lc-rs: aws-lc-rs finds an algorithm for each of these.
#[test]
fn ecdsa_lookups_reject_digests_rind_lacks() {
    for digest_alg in [&SHA512_256, &SHA3_256, &SHA3_384, &SHA3_512] {
        assert_ecdsa_lookups_reject(digest_alg);
    }
}

// rind-aws-lc-rs: aws-lc-rs finds an algorithm for each of these.
#[test]
fn ecdsa_lookups_reject_secp256k1() {
    for digest_alg in ECDSA_SIGNING_DIGESTS {
        for format in ECDSA_SIGNATURE_FORMATS {
            let curve = EcdsaCurve::P256K1;
            assert_eq!(EcdsaSigningAlgorithm::get(curve, digest_alg, format), None);
            assert_eq!(
                EcdsaVerificationAlgorithm::get(curve, digest_alg, format),
                None
            );
        }
    }
}

fn assert_ecdsa_lookups_reject(digest_alg: &'static digest::Algorithm) {
    for curve in ECDSA_CURVES {
        for format in ECDSA_SIGNATURE_FORMATS {
            assert_eq!(EcdsaSigningAlgorithm::get(curve, digest_alg, format), None);
            assert_eq!(
                EcdsaVerificationAlgorithm::get(curve, digest_alg, format),
                None
            );
        }
    }
}

/// The predefined ASN.1 signing algorithm for a curve, used as the algorithm a key pair is
/// initially bound to before `with_algorithm` rebinds it.
fn default_asn1_signing_algorithm(curve: EcdsaCurve) -> &'static EcdsaSigningAlgorithm {
    match curve {
        EcdsaCurve::P256 => &signature::ECDSA_P256_SHA256_ASN1_SIGNING,
        EcdsaCurve::P384 => &signature::ECDSA_P384_SHA384_ASN1_SIGNING,
        EcdsaCurve::P521 => &signature::ECDSA_P521_SHA512_ASN1_SIGNING,
        _ => unreachable!(),
    }
}

/// `with_algorithm` rebinds a key pair to any algorithm for its curve without changing the key
/// material, and both handles remain independently usable.
#[test]
fn ecdsa_key_pair_with_algorithm() {
    const MESSAGE: &[u8] = b"EcdsaKeyPair::with_algorithm";
    let rng = SystemRandom::new();

    for curve in ECDSA_CURVES {
        let original_alg = default_asn1_signing_algorithm(curve);
        let original = EcdsaKeyPair::generate(original_alg).unwrap();
        assert_eq!(
            original.with_algorithm(original_alg).unwrap().algorithm(),
            original_alg
        );
        let public_key = original.public_key().as_ref().to_vec();
        let pkcs8 = original.to_pkcs8v1().unwrap();

        for digest_alg in ECDSA_SIGNING_DIGESTS {
            let message_digest = digest::digest(digest_alg, MESSAGE);
            for format in ECDSA_SIGNATURE_FORMATS {
                let alg = EcdsaSigningAlgorithm::get(curve, digest_alg, format).unwrap();
                let rebound = original.with_algorithm(alg).unwrap();
                assert_eq!(rebound.algorithm(), alg);
                assert_eq!(rebound.public_key().as_ref(), public_key.as_slice());
                assert_eq!(rebound.to_pkcs8v1().unwrap().as_ref(), pkcs8.as_ref());
                assert_eq!(format!("{rebound:?}"), format!("{original:?}"));

                for signature in [
                    rebound.sign(&rng, MESSAGE),
                    rebound.sign_digest(&message_digest),
                ] {
                    let signature = signature.unwrap_or_else(|err| panic!("{alg:?}: {err:?}"));
                    let verifying = alg.verification_algorithm();
                    verifying
                        .verify_sig(&public_key, MESSAGE, signature.as_ref())
                        .unwrap_or_else(|err| panic!("{verifying:?}: {err:?}"));
                    verifying
                        .verify_digest_sig(&public_key, &message_digest, signature.as_ref())
                        .unwrap_or_else(|err| panic!("{verifying:?}: {err:?}"));
                    // The signature is specific to the rebound algorithm.
                    if alg != original_alg {
                        assert!(
                            original_alg
                                .verification_algorithm()
                                .verify_sig(&public_key, MESSAGE, signature.as_ref())
                                .is_err()
                        );
                    }
                }

                // The original handle is unaffected.
                assert_eq!(original.algorithm(), original_alg);
                let signature = original.sign(&rng, MESSAGE).unwrap();
                original_alg
                    .verification_algorithm()
                    .verify_sig(&public_key, MESSAGE, signature.as_ref())
                    .unwrap();
            }
        }
    }
}

/// Keys and verification wrappers built from looked-up algorithms outlive local parameters and
/// the original key; the looked-up references also outlive the rebound key.
#[test]
fn ecdsa_algorithm_lifetimes() {
    const MESSAGE: &[u8] = b"canonical ECDSA algorithm lifetimes";
    let rng = SystemRandom::new();
    let message_digest = digest::digest(&SHA256, MESSAGE);

    for format in ECDSA_SIGNATURE_FORMATS {
        let (key_pair, verifying, unparsed, parsed) = {
            let curve = EcdsaCurve::P384;
            let digest_alg = SHA256;
            let original_alg =
                EcdsaSigningAlgorithm::get(curve, &SHA384, EcdsaSignatureFormat::ASN1).unwrap();
            let original = EcdsaKeyPair::generate(original_alg).unwrap();
            let signing = EcdsaSigningAlgorithm::get(curve, &digest_alg, format).unwrap();
            let verifying = EcdsaVerificationAlgorithm::get(curve, &digest_alg, format).unwrap();
            let key_pair = original.with_algorithm(signing).unwrap();
            let public_key = key_pair.public_key().as_ref();
            let unparsed = UnparsedPublicKey::new(verifying, public_key.to_vec());
            let parsed = ParsedPublicKey::new(verifying, public_key).unwrap();
            (key_pair, verifying, unparsed, parsed)
        };

        let signature = key_pair.sign(&rng, MESSAGE).unwrap();
        let signing: &'static EcdsaSigningAlgorithm = key_pair.algorithm();
        drop(key_pair);

        assert_eq!(signing.curve(), EcdsaCurve::P384);
        assert_eq!(signing.digest_algorithm(), &SHA256);
        assert_eq!(signing.signature_format(), format);
        assert_eq!(verifying, signing.verification_algorithm());
        unparsed.verify(MESSAGE, signature.as_ref()).unwrap();
        unparsed
            .verify_digest(&message_digest, signature.as_ref())
            .unwrap();
        parsed.verify_sig(MESSAGE, signature.as_ref()).unwrap();
        parsed
            .verify_digest_sig(&message_digest, signature.as_ref())
            .unwrap();
    }
}

#[test]
fn ecdsa_key_pair_with_algorithm_rejects_curve_mismatch() {
    for curve in ECDSA_CURVES {
        let key_pair = EcdsaKeyPair::generate(default_asn1_signing_algorithm(curve)).unwrap();
        for wrong_curve in ECDSA_CURVES.into_iter().filter(|other| *other != curve) {
            for format in ECDSA_SIGNATURE_FORMATS {
                let alg = EcdsaSigningAlgorithm::get(wrong_curve, &SHA256, format).unwrap();
                let err = key_pair.with_algorithm(alg).unwrap_err();
                assert_eq!(
                    err.description_(),
                    "WrongAlgorithm",
                    "{curve:?}/{wrong_curve:?}"
                );
            }
        }
    }
}

#[test]
fn ecdsa_key_pair_clone() {
    const MESSAGE: &[u8] = b"hello, world";

    let rng = SystemRandom::new();
    let key_pair = EcdsaKeyPair::generate(&signature::ECDSA_P256_SHA256_ASN1_SIGNING).unwrap();
    let cloned = key_pair.clone();
    assert_eq!(key_pair.public_key().as_ref(), cloned.public_key().as_ref());
    let public_key = cloned.public_key().as_ref().to_vec();

    // The clone must remain usable after the original is dropped.
    drop(key_pair);

    let sig = cloned.sign(&rng, MESSAGE).unwrap();
    UnparsedPublicKey::new(&signature::ECDSA_P256_SHA256_ASN1, &public_key)
        .verify(MESSAGE, sig.as_ref())
        .unwrap();
}

#[test]
fn ecdsa_from_pkcs8_test() {
    test::run(
        test_file!("data/ecdsa_from_pkcs8_tests.txt"),
        |section, test_case| {
            assert_eq!(section, "");

            let curve_name = test_case.consume_string("Curve");
            let ((this_fixed, this_asn1), (other_fixed, other_asn1)) = match curve_name.as_str() {
                "P-256" => (
                    (
                        &signature::ECDSA_P256_SHA256_FIXED_SIGNING,
                        &signature::ECDSA_P256_SHA256_ASN1_SIGNING,
                    ),
                    (
                        &signature::ECDSA_P384_SHA384_FIXED_SIGNING,
                        &signature::ECDSA_P384_SHA384_ASN1_SIGNING,
                    ),
                ),
                "P-384" => (
                    (
                        &signature::ECDSA_P384_SHA384_FIXED_SIGNING,
                        &signature::ECDSA_P384_SHA384_ASN1_SIGNING,
                    ),
                    (
                        &signature::ECDSA_P256_SHA256_FIXED_SIGNING,
                        &signature::ECDSA_P256_SHA256_ASN1_SIGNING,
                    ),
                ),
                "P-521" => (
                    (
                        &signature::ECDSA_P521_SHA512_FIXED_SIGNING,
                        &signature::ECDSA_P521_SHA512_ASN1_SIGNING,
                    ),
                    (
                        &signature::ECDSA_P384_SHA384_FIXED_SIGNING,
                        &signature::ECDSA_P384_SHA384_ASN1_SIGNING,
                    ),
                ),
                _ => unreachable!(),
            };

            let input = test_case.consume_bytes("Input");

            let error = test_case.consume_optional_string("Error");

            match (EcdsaKeyPair::from_pkcs8(this_fixed, &input), error.clone()) {
                (Ok(_), None) => (),
                (Err(e), None) => panic!(
                    "Failed with error \"{}\", but expected to succeed. Input: {}",
                    e,
                    test::to_hex(&input)
                ),
                (Ok(_), Some(e)) => panic!(
                    "Succeeded, but expected error \"{}\" - Input: {}",
                    e,
                    test::to_hex(&input)
                ),
                // rind-aws-lc-rs: `description_()`, since `Display` gives rind's reason.
                (Err(actual), Some(expected)) => assert_eq!(
                    actual.description_(),
                    expected,
                    "Input: {}",
                    test::to_hex(&input)
                ),
            }

            match (EcdsaKeyPair::from_pkcs8(this_asn1, &input), error) {
                (Ok(_), None) => (),
                (Err(e), None) => {
                    panic!("Failed with error \"{e}\", but expected to succeed");
                }
                (Ok(_), Some(e)) => panic!("Succeeded, but expected error \"{e}\""),
                // rind-aws-lc-rs: `description_()`, as above.
                (Err(actual), Some(expected)) => assert_eq!(actual.description_(), expected),
            }

            assert!(
                EcdsaKeyPair::from_pkcs8(other_fixed, &input).is_err(),
                "Input: {}",
                test::to_hex(&input)
            );
            assert!(
                EcdsaKeyPair::from_pkcs8(other_asn1, &input).is_err(),
                "Input: {}",
                test::to_hex(&input)
            );

            Ok(())
        },
    );
}

// Verify that, at least, we generate PKCS#8 documents that we can read.
#[test]
fn ecdsa_generate_pkcs8_test() {
    let rng = SystemRandom::new();

    for alg in &[
        &signature::ECDSA_P256_SHA256_ASN1_SIGNING,
        &signature::ECDSA_P256_SHA256_FIXED_SIGNING,
        &signature::ECDSA_P384_SHA384_ASN1_SIGNING,
        &signature::ECDSA_P384_SHA384_FIXED_SIGNING,
        &signature::ECDSA_P521_SHA512_FIXED_SIGNING,
        &signature::ECDSA_P521_SHA512_ASN1_SIGNING,
    ] {
        let pkcs8 = EcdsaKeyPair::generate_pkcs8(alg, &rng).unwrap();
        println!();
        for b in pkcs8.as_ref() {
            print!("{:02x}", *b);
        }
        println!();
        println!();

        let key_pair = EcdsaKeyPair::from_pkcs8(alg, pkcs8.as_ref()).unwrap();
        assert_eq!(key_pair.algorithm(), *alg);
    }
}

#[test]
fn signature_ecdsa_verify_asn1_test() {
    test_signature_ecdsa_verify_asn1(test_file!("data/ecdsa_verify_asn1_tests.txt"));
}

fn test_signature_ecdsa_verify_asn1(data_file: test::File) {
    test::run(data_file, |section, test_case| {
        assert_eq!(section, "");

        let curve_name = test_case.consume_string("Curve");
        let digest_name = test_case.consume_string("Digest");
        let msg = test_case.consume_bytes("Msg");
        let public_key = test_case.consume_bytes("Q");
        let sig = test_case.consume_bytes("Sig");
        let is_valid = test_case.consume_string("Result") == "P (0 )";

        let (alg, digest_alg) = match (curve_name.as_str(), digest_name.as_str()) {
            ("P-256", "SHA256") => (&signature::ECDSA_P256_SHA256_ASN1, &SHA256),
            ("P-256", "SHA384") => (&signature::ECDSA_P256_SHA384_ASN1, &SHA384),
            ("P-256", "SHA512") => (&signature::ECDSA_P256_SHA512_ASN1, &SHA512),
            ("P-384", "SHA256") => (&signature::ECDSA_P384_SHA256_ASN1, &SHA256),
            ("P-384", "SHA384") => (&signature::ECDSA_P384_SHA384_ASN1, &SHA384),
            ("P-384", "SHA512") => (&signature::ECDSA_P384_SHA512_ASN1, &SHA512),
            ("P-521", "SHA256") => (&signature::ECDSA_P521_SHA256_ASN1, &SHA256),
            ("P-521", "SHA384") => (&signature::ECDSA_P521_SHA384_ASN1, &SHA384),
            ("P-521", "SHA512") => (&signature::ECDSA_P521_SHA512_ASN1, &SHA512),
            // rind-aws-lc-rs: rind offers no ECDSA with SHA-1, SHA-224, or SHA-3, nor on secp256k1.
            ("P-256", "SHA1")
            | ("P-384", "SHA3-384")
            | ("P-521", "SHA1")
            | ("P-521", "SHA224")
            | ("P-521", "SHA3-512")
            | ("secp256k1", "SHA256")
            | ("secp256k1", "SHA3-256") => return Ok(()),
            _ => {
                panic!("Unsupported curve+digest: {curve_name}+{digest_name}");
            }
        };

        {
            let upk = UnparsedPublicKey::new(alg, &public_key);
            assert_eq!(upk.as_ref(), public_key.as_slice());

            let actual_result = upk.verify(&msg, &sig);
            assert_eq!(actual_result.is_ok(), is_valid);

            let digest = digest::digest(digest_alg, &msg);
            let actual_digest_result = upk.verify_digest(&digest, &sig);
            assert_eq!(actual_digest_result.is_ok(), is_valid);
        }

        {
            let ppk = ParsedPublicKey::new(alg, &public_key).unwrap();
            assert_eq!(ppk.as_ref(), public_key.as_slice());
            let actual_result = ppk.verify_sig(&msg, &sig);
            assert_eq!(actual_result.is_ok(), is_valid);

            let digest = digest::digest(digest_alg, &msg);
            let actual_digest_result = ppk.verify_digest_sig(&digest, &sig);
            assert_eq!(actual_digest_result.is_ok(), is_valid);

            let x509_bytes = ppk.as_der().unwrap();
            let actual_x509_result = alg.verify_sig(x509_bytes.as_ref(), &msg, &sig);
            assert_eq!(actual_x509_result.is_ok(), is_valid);
        }

        Ok(())
    });
}

#[test]
fn signature_ecdsa_verify_fixed_test() {
    test_signature_ecdsa_verify_fixed(test_file!("data/ecdsa_verify_fixed_tests.txt"));
}

fn test_signature_ecdsa_verify_fixed(data_file: test::File) {
    test::run(data_file, |section, test_case| {
        assert_eq!(section, "");

        let curve_name = test_case.consume_string("Curve");
        let digest_name = test_case.consume_string("Digest");

        let msg = test_case.consume_bytes("Msg");
        let public_key = test_case.consume_bytes("Q");
        let sig = test_case.consume_bytes("Sig");
        let expected_result = test_case.consume_string("Result");

        let (alg, digest_alg) = match (curve_name.as_str(), digest_name.as_str()) {
            ("P-256", "SHA256") => (&signature::ECDSA_P256_SHA256_FIXED, &SHA256),
            ("P-384", "SHA384") => (&signature::ECDSA_P384_SHA384_FIXED, &SHA384),
            ("P-521", "SHA256") => (&signature::ECDSA_P521_SHA256_FIXED, &SHA256),
            ("P-521", "SHA384") => (&signature::ECDSA_P521_SHA384_FIXED, &SHA384),
            ("P-521", "SHA512") => (&signature::ECDSA_P521_SHA512_FIXED, &SHA512),
            // rind-aws-lc-rs: rind offers no ECDSA with SHA-1, SHA-224, or SHA-3, nor on secp256k1.
            ("P-384", "SHA3-384")
            | ("P-521", "SHA1")
            | ("P-521", "SHA224")
            | ("P-521", "SHA3-512")
            | ("secp256k1", "SHA256")
            | ("secp256k1", "SHA3-256") => return Ok(()),
            _ => {
                panic!("Unsupported curve+digest: {curve_name}+{digest_name}");
            }
        };

        let is_valid = expected_result == "P (0 )";

        let upk = UnparsedPublicKey::new(alg, &public_key);

        let actual_result = upk.verify(&msg, &sig);
        assert_eq!(actual_result.is_ok(), is_valid);

        let digest = digest::digest(digest_alg, &msg);
        let actual_digest_result = upk.verify_digest(&digest, &sig);
        assert_eq!(actual_digest_result.is_ok(), is_valid);

        Ok(())
    });
}

#[test]
fn ecdsa_test_public_key_coverage() {
    const PRIVATE_KEY: &[u8] = include_bytes!("data/ecdsa_test_private_key_p256.p8");
    const PUBLIC_KEY: &[u8] = include_bytes!("data/ecdsa_test_public_key_p256.der");
    const PUBLIC_KEY_DEBUG: &str = include_str!("data/ecdsa_test_public_key_p256_debug.txt");

    let key_pair =
        EcdsaKeyPair::from_pkcs8(&signature::ECDSA_P256_SHA256_FIXED_SIGNING, PRIVATE_KEY).unwrap();

    // Test `AsRef<[u8]>`
    assert_eq!(key_pair.public_key().as_ref(), PUBLIC_KEY);

    // Test `Clone`.
    #[allow(let_underscore_drop, clippy::let_underscore_untyped)]
    let _ = key_pair.public_key().clone();

    // Test `Copy`.
    #[allow(let_underscore_drop)]
    let _: <EcdsaKeyPair as KeyPair>::PublicKey = *key_pair.public_key();

    // Test `Debug`.
    assert_eq!(PUBLIC_KEY_DEBUG, format!("{:?}", key_pair.public_key()));
    assert_eq!(
        format!("EcdsaKeyPair {{ public_key: {:?} }}", key_pair.public_key()),
        format!("{key_pair:?}")
    );
}

#[test]
fn signature_ecdsa_sign_fixed_sign_and_verify_test() {
    test_signature_ecdsa_sign_fixed_sign_and_verify(test_file!("data/ecdsa_sign_fixed_tests.txt"));
}

// This test is not a known-answer test, though it re-uses the known-answer
// test vectors. Because the nonce is randomized, the signature will be
// different each time. Because of that, here we simply verify that the
// signature verifies correctly.
fn test_signature_ecdsa_sign_fixed_sign_and_verify(data_file: test::File) {
    let rng = SystemRandom::new();

    test::run(data_file, |section, test_case| {
        assert_eq!(section, "");

        let curve_name = test_case.consume_string("Curve");
        let digest_name = test_case.consume_string("Digest");

        let msg = test_case.consume_bytes("Msg");
        let d = test_case.consume_bytes("d");
        let q = test_case.consume_bytes("Q");

        // Ignored since the actual signature will use a randomized nonce.
        let _k = test_case.consume_optional_bytes("k");
        let _expected_result = test_case.consume_bytes("Sig");

        let (signing_alg, verification_alg, digest_alg) =
            match (curve_name.as_str(), digest_name.as_str()) {
                ("P-256", "SHA256") => (
                    &signature::ECDSA_P256_SHA256_FIXED_SIGNING,
                    &signature::ECDSA_P256_SHA256_FIXED,
                    &SHA256,
                ),
                ("P-384", "SHA384") => (
                    &signature::ECDSA_P384_SHA384_FIXED_SIGNING,
                    &signature::ECDSA_P384_SHA384_FIXED,
                    &SHA384,
                ),
                ("P-521", "SHA256") => (
                    &signature::ECDSA_P521_SHA256_FIXED_SIGNING,
                    &signature::ECDSA_P521_SHA256_FIXED,
                    &SHA256,
                ),
                ("P-521", "SHA384") => (
                    &signature::ECDSA_P521_SHA384_FIXED_SIGNING,
                    &signature::ECDSA_P521_SHA384_FIXED,
                    &SHA384,
                ),
                ("P-521", "SHA512") => (
                    &signature::ECDSA_P521_SHA512_FIXED_SIGNING,
                    &signature::ECDSA_P521_SHA512_FIXED,
                    &SHA512,
                ),
                // rind-aws-lc-rs: rind offers no ECDSA with SHA-1, SHA-224, or SHA-3, nor on secp256k1.
                ("P-384", "SHA3-384")
                | ("P-521", "SHA224")
                | ("P-521", "SHA3-512")
                | ("secp256k1", "SHA256")
                | ("secp256k1", "SHA3-256") => return Ok(()),
                _ => {
                    panic!("Unsupported curve+digest: {curve_name}+{digest_name}");
                }
            };

        let private_key =
            EcdsaKeyPair::from_private_key_and_public_key(signing_alg, &d, &q).unwrap();

        let signature = private_key.sign(&rng, &msg).unwrap();

        // rind-aws-lc-rs: rind offers no `Digest::import_less_safe`.
        let digest = digest::digest(digest_alg, &msg);
        let digest_signature = private_key.sign_digest(&digest).unwrap();

        let public_key = UnparsedPublicKey::new(verification_alg, q);
        let vfy_result = public_key.verify(&msg, signature.as_ref());
        assert!(vfy_result.is_ok());

        let vfy_digest_result = public_key.verify_digest(&digest, digest_signature.as_ref());
        assert!(vfy_digest_result.is_ok());

        Ok(())
    });
}

#[test]
fn signature_ecdsa_sign_asn1_test() {
    test_signature_ecdsa_sign_asn1(test_file!("data/ecdsa_sign_asn1_tests.txt"));
}

// Signing uses a randomized nonce, so its output cannot be compared with the reference
// signature. Verify both independently supplied reference signatures and generated signatures.
#[allow(clippy::too_many_lines)]
fn test_signature_ecdsa_sign_asn1(data_file: test::File) {
    let rng = SystemRandom::new();

    test::run(data_file, |section, test_case| {
        assert_eq!(section, "");

        let curve_name = test_case.consume_string("Curve");
        let digest_name = test_case.consume_string("Digest");

        let msg = test_case.consume_bytes("Msg");
        let d = test_case.consume_bytes("d");
        let q = test_case.consume_bytes("Q");

        // Ignored since the actual signature will use a randomized nonce.
        let _k = test_case.consume_optional_bytes("k");
        let known_signature = test_case.consume_bytes("Sig");

        let (curve, digest_alg) = match (curve_name.as_str(), digest_name.as_str()) {
            // rind-aws-lc-rs: rind offers no ECDSA with SHA-224 or SHA-3, nor on secp256k1.
            (_, "SHA224" | "SHA3-384" | "SHA3-512") | ("secp256k1", _) => return Ok(()),
            ("P-256", "SHA256") => (EcdsaCurve::P256, &SHA256),
            ("P-256", "SHA384") => (EcdsaCurve::P256, &SHA384),
            ("P-256", "SHA512") => (EcdsaCurve::P256, &SHA512),
            ("P-384", "SHA256") => (EcdsaCurve::P384, &SHA256),
            ("P-384", "SHA384") => (EcdsaCurve::P384, &SHA384),
            ("P-384", "SHA512") => (EcdsaCurve::P384, &SHA512),
            ("P-521", "SHA256") => (EcdsaCurve::P521, &SHA256),
            ("P-521", "SHA384") => (EcdsaCurve::P521, &SHA384),
            ("P-521", "SHA512") => (EcdsaCurve::P521, &SHA512),
            _ => panic!("Unsupported curve+digest: {curve_name}+{digest_name}"),
        };
        let signing_alg =
            EcdsaSigningAlgorithm::get(curve, digest_alg, EcdsaSignatureFormat::ASN1).unwrap();
        let verification_alg =
            EcdsaVerificationAlgorithm::get(curve, digest_alg, EcdsaSignatureFormat::ASN1).unwrap();

        let private_key =
            EcdsaKeyPair::from_private_key_and_public_key(signing_alg, &d, &q).unwrap();

        let signature = private_key.sign(&rng, &msg).unwrap();

        let digest = digest::digest(digest_alg, &msg);
        let digest_signature = private_key.sign_digest(&digest).unwrap();

        let public_key = UnparsedPublicKey::new(verification_alg, q.as_slice());
        let parsed_public_key = public_key.parse().unwrap();
        for signature in [
            known_signature.as_slice(),
            signature.as_ref(),
            digest_signature.as_ref(),
        ] {
            public_key.verify(&msg, signature).unwrap();
            public_key.verify_digest(&digest, signature).unwrap();
            parsed_public_key.verify_sig(&msg, signature).unwrap();
            parsed_public_key
                .verify_digest_sig(&digest, signature)
                .unwrap();
        }

        // The same key parsed under the curve's default algorithm and rebound.
        let rebound = EcdsaKeyPair::from_private_key_and_public_key(
            default_asn1_signing_algorithm(signing_alg.curve()),
            &d,
            &q,
        )
        .unwrap()
        .with_algorithm(signing_alg)
        .unwrap();
        assert_eq!(rebound.public_key().as_ref(), q.as_slice());
        let signature = rebound.sign(&rng, &msg).unwrap();
        public_key.verify(&msg, signature.as_ref()).unwrap();
        let digest_signature = rebound.sign_digest(&digest).unwrap();
        public_key
            .verify_digest(&digest, digest_signature.as_ref())
            .unwrap();

        Ok(())
    });
}

#[test]
fn test_to_pkcs8() {
    for signing_alg in [
        &signature::ECDSA_P521_SHA512_ASN1_SIGNING,
        &signature::ECDSA_P521_SHA512_FIXED_SIGNING,
        &signature::ECDSA_P384_SHA384_ASN1_SIGNING,
        &signature::ECDSA_P384_SHA384_FIXED_SIGNING,
        &signature::ECDSA_P256_SHA256_ASN1_SIGNING,
        &signature::ECDSA_P256_SHA256_FIXED_SIGNING,
    ] {
        let rnd = SystemRandom::new();
        let key_pair_doc = EcdsaKeyPair::generate_pkcs8(signing_alg, &rnd).unwrap();
        let key_pair = EcdsaKeyPair::from_pkcs8(signing_alg, key_pair_doc.as_ref()).unwrap();

        let key_pair_export_doc = key_pair.to_pkcs8v1().unwrap();
        // Verify that the exported bytes match the original generated bytes
        assert_eq!(key_pair_doc.as_ref(), key_pair_export_doc.as_ref());
    }
}

#[test]
fn test_private_key() {
    for signing_alg in [
        &signature::ECDSA_P521_SHA512_ASN1_SIGNING,
        &signature::ECDSA_P521_SHA512_FIXED_SIGNING,
        &signature::ECDSA_P384_SHA384_ASN1_SIGNING,
        &signature::ECDSA_P384_SHA384_FIXED_SIGNING,
        &signature::ECDSA_P256_SHA256_ASN1_SIGNING,
        &signature::ECDSA_P256_SHA256_FIXED_SIGNING,
    ] {
        let rnd = SystemRandom::new();
        let key_pair_doc = EcdsaKeyPair::generate_pkcs8(signing_alg, &rnd).unwrap();
        let key_pair = EcdsaKeyPair::from_pkcs8(signing_alg, key_pair_doc.as_ref()).unwrap();

        {
            let private_key = key_pair.private_key().as_be_bytes().unwrap();
            let public_key = key_pair.public_key();
            let key_pair_copy = EcdsaKeyPair::from_private_key_and_public_key(
                signing_alg,
                private_key.as_ref(),
                public_key.as_ref(),
            )
            .unwrap();
            let key_pair_copy_doc = key_pair_copy.to_pkcs8v1().unwrap();
            assert_eq!(key_pair_doc.as_ref(), key_pair_copy_doc.as_ref());
        }
        {
            let private_key_der: EcPrivateKeyRfc5915Der = key_pair.private_key().as_der().unwrap();
            assert_eq!("EcPrivateKeyRfc5915Der", format!("{private_key_der:?}"));
            assert!(EcdsaKeyPair::from_pkcs8(signing_alg, private_key_der.as_ref()).is_err());

            let key_pair_copy =
                EcdsaKeyPair::from_private_key_der(signing_alg, private_key_der.as_ref()).unwrap();
            let key_pair_copy_doc = key_pair_copy.to_pkcs8v1().unwrap();
            assert_eq!(key_pair_doc.as_ref(), key_pair_copy_doc.as_ref());
        }
    }
}
#[test]
// For code coverage
fn test_wrong_digest() {
    let key_pair = EcdsaKeyPair::generate(&signature::ECDSA_P256_SHA256_ASN1_SIGNING).unwrap();
    let msg = "Hello World!";

    let digest_sha256 = digest::digest(&SHA256, msg.as_bytes());
    let digest_sha384 = digest::digest(&SHA384, msg.as_bytes());

    let signature_sha256 = key_pair.sign_digest(&digest_sha256).unwrap();
    assert!(key_pair.sign_digest(&digest_sha384).is_err());

    let public_key = key_pair.public_key();
    let upk = UnparsedPublicKey::new(&signature::ECDSA_P256_SHA256_ASN1, public_key.as_ref());
    upk.verify(msg.as_bytes(), signature_sha256.as_ref())
        .unwrap();

    assert!(
        upk.verify_digest(&digest_sha384, signature_sha256.as_ref())
            .is_err()
    );
}
