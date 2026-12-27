//! The algorithm lookups, ML-DSA contexts, and other items aws-lc-rs 1.20
//! added, checked against aws-lc-rs: what each finds or refuses, and that
//! either crate verifies what the other signs.

use std::fmt::Debug;

use aws_lc_rs as theirs;
use ours::signature::KeyPair as _;
use rind_aws_lc_rs as ours;
use theirs::signature::KeyPair as _;

const RSA_2048: &[u8] = include_bytes!("../aws-lc-rs/data/rsa_test_private_key_2048.p8");
const MSG: &[u8] = b"message";

/// The digests both crates offer, by name. rind signs with the first three.
macro_rules! digests {
    ($c:ident) => {
        [
            &$c::digest::SHA256,
            &$c::digest::SHA384,
            &$c::digest::SHA512,
            &$c::digest::SHA1_FOR_LEGACY_USE_ONLY,
            &$c::digest::SHA512_256,
            &$c::digest::SHA3_256,
            &$c::digest::SHA3_384,
            &$c::digest::SHA3_512,
        ]
    };
}
const SUPPORTED_DIGESTS: usize = 3;

/// Everything `$c` offers that names an RSA or ECDSA algorithm, as text, and
/// which of them are equal: `(texts, equalities)` for each type.
macro_rules! algorithms {
    ($c:ident) => {{
        use $c::rsa::{KeySize, RsaParameters, RsaPssSaltLength, RsaSignaturePadding};
        use $c::signature::*;

        let digests = &digests!($c)[..SUPPORTED_DIGESTS];
        let paddings = [RsaSignaturePadding::PKCS1, RsaSignaturePadding::PSS];
        let salts = [
            RsaPssSaltLength::Digest,
            RsaPssSaltLength::Max,
            RsaPssSaltLength::Custom(32),
            RsaPssSaltLength::Custom(0),
        ];
        let mut parameters: Vec<RsaParameters> = vec![
            RSA_PKCS1_1024_8192_SHA1_FOR_LEGACY_USE_ONLY,
            RSA_PKCS1_1024_8192_SHA256_FOR_LEGACY_USE_ONLY,
            RSA_PKCS1_1024_8192_SHA512_FOR_LEGACY_USE_ONLY,
            RSA_PKCS1_2048_8192_SHA1_FOR_LEGACY_USE_ONLY,
            RSA_PKCS1_2048_8192_SHA256,
            RSA_PKCS1_2048_8192_SHA384,
            RSA_PKCS1_2048_8192_SHA512,
            RSA_PKCS1_3072_8192_SHA384,
            RSA_PSS_2048_8192_SHA256,
            RSA_PSS_2048_8192_SHA384,
            RSA_PSS_2048_8192_SHA512,
        ];
        let mut encodings: Vec<RsaSignatureEncoding> = vec![
            RSA_PKCS1_SHA256,
            RSA_PKCS1_SHA384,
            RSA_PKCS1_SHA512,
            RSA_PSS_SHA256,
            RSA_PSS_SHA384,
            RSA_PSS_SHA512,
        ];
        for padding in paddings {
            for digest in digests {
                for salt in salts {
                    let encoding = RsaSignatureEncoding::get(padding, digest).unwrap();
                    encodings.push(encoding.copy_with_pss_salt_length(salt));
                    for size in [
                        KeySize::Rsa2048,
                        KeySize::Rsa3072,
                        KeySize::Rsa4096,
                        KeySize::Rsa8192,
                    ] {
                        let found = RsaParameters::get(padding, digest, size).unwrap();
                        parameters.push(found.copy_with_pss_salt_length(salt));
                    }
                }
            }
        }
        let mut signing: Vec<&EcdsaSigningAlgorithm> = vec![
            &ECDSA_P256_SHA256_ASN1_SIGNING,
            &ECDSA_P384_SHA384_FIXED_SIGNING,
            &ECDSA_P521_SHA512_ASN1_SIGNING,
        ];
        let mut verifying: Vec<&EcdsaVerificationAlgorithm> = vec![
            &ECDSA_P256_SHA256_ASN1,
            &ECDSA_P256_SHA384_ASN1,
            &ECDSA_P384_SHA256_ASN1,
            &ECDSA_P384_SHA384_FIXED,
            &ECDSA_P521_SHA512_ASN1,
        ];
        for curve in [EcdsaCurve::P256, EcdsaCurve::P384, EcdsaCurve::P521] {
            for digest in digests {
                for format in [EcdsaSignatureFormat::ASN1, EcdsaSignatureFormat::Fixed] {
                    signing.push(EcdsaSigningAlgorithm::get(curve, digest, format).unwrap());
                    verifying.push(EcdsaVerificationAlgorithm::get(curve, digest, format).unwrap());
                }
            }
        }
        (
            texts(&parameters, |found| {
                format!(
                    "{found:?} {:?} {:?} {:?} {} {}",
                    found.padding(),
                    found.digest_algorithm(),
                    found.pss_salt_length(),
                    found.min_modulus_len(),
                    found.max_modulus_len()
                )
            }),
            texts(&encodings, |found| {
                format!(
                    "{found:?} {:?} {:?} {:?}",
                    found.padding(),
                    found.digest_algorithm(),
                    found.pss_salt_length()
                )
            }),
            texts(&signing, |found| {
                format!(
                    "{found:?} {:?} {:?} {:?} {:?}",
                    found.curve(),
                    found.digest_algorithm(),
                    found.signature_format(),
                    found.verification_algorithm()
                )
            }),
            texts(&verifying, |found| {
                format!(
                    "{found:?} {:?} {:?} {:?}",
                    found.curve(),
                    found.digest_algorithm(),
                    found.signature_format()
                )
            }),
        )
    }};
}

/// Each value's `text`, and whether it equals each other value.
fn texts<T: PartialEq>(values: &[T], text: impl Fn(&T) -> String) -> Vec<(String, Vec<bool>)> {
    values
        .iter()
        .map(|value| {
            (
                text(value),
                values.iter().map(|other| value == other).collect(),
            )
        })
        .collect()
}

/// The lookups find what aws-lc-rs's do, equal to the same constants, with
/// the same accessors and `Debug`.
#[test]
fn found_algorithms_match_aws_lc_rs() {
    let (ours, theirs) = (algorithms!(ours), algorithms!(theirs));
    assert_eq!(ours.0, theirs.0);
    assert_eq!(ours.1, theirs.1);
    assert_eq!(ours.2, theirs.2);
    assert_eq!(ours.3, theirs.3);
}

/// Whether each of `$c`'s lookups finds an algorithm, for every combination
/// each takes: by digest, `(rsa, nist, secp256k1)`.
macro_rules! found {
    ($c:ident) => {{
        use $c::rsa::{KeySize, RsaParameters, RsaSignaturePadding};
        use $c::signature::*;

        digests!($c).map(|digest| {
            let mut rsa = Vec::new();
            for padding in [RsaSignaturePadding::PKCS1, RsaSignaturePadding::PSS] {
                rsa.push(RsaSignatureEncoding::get(padding, digest).is_some());
                for size in [
                    KeySize::Rsa2048,
                    KeySize::Rsa3072,
                    KeySize::Rsa4096,
                    KeySize::Rsa8192,
                ] {
                    rsa.push(RsaParameters::get(padding, digest, size).is_some());
                }
            }
            let ecdsa = |curves: &[EcdsaCurve]| {
                let mut found = Vec::new();
                for &curve in curves {
                    for format in [EcdsaSignatureFormat::ASN1, EcdsaSignatureFormat::Fixed] {
                        found.push(EcdsaSigningAlgorithm::get(curve, digest, format).is_some());
                        found
                            .push(EcdsaVerificationAlgorithm::get(curve, digest, format).is_some());
                    }
                }
                found
            };
            let nist = ecdsa(&[EcdsaCurve::P256, EcdsaCurve::P384, EcdsaCurve::P521]);
            (rsa, nist, ecdsa(&[EcdsaCurve::P256K1]))
        })
    }};
}

/// The lookups refuse SHA-1 as aws-lc-rs's do, and, as the README records,
/// SHA-512/256, SHA-3, and secp256k1, for which aws-lc-rs finds algorithms.
#[test]
fn lookups_find_what_rind_signs_with() {
    let expected =
        |rind: bool, secp256k1: bool| (vec![rind; 10], vec![rind; 12], vec![secp256k1; 4]);
    for (i, (ours, theirs)) in found!(ours).into_iter().zip(found!(theirs)).enumerate() {
        assert_eq!(ours, expected(i < SUPPORTED_DIGESTS, false), "{i}");
        // SHA-1 is the first digest rind does not sign with.
        let sha1 = i == SUPPORTED_DIGESTS;
        assert_eq!(theirs, expected(!sha1, !sha1), "{i}");
    }
}

/// Signs with salt lengths around the longest a 2048-bit modulus holds: both
/// refuse the same ones, and each verifies the other's signatures. A buffer
/// not of the modulus's length, where aws-lc-rs panics, is refused.
#[test]
fn pss_salt_lengths() {
    let ours_pair = ours::rsa::KeyPair::from_pkcs8(RSA_2048).unwrap();
    let theirs_pair = theirs::rsa::KeyPair::from_pkcs8(RSA_2048).unwrap();
    let public = theirs_pair.public_key().as_ref();
    let ours_rng = ours::rand::SystemRandom::new();
    let theirs_rng = theirs::rand::SystemRandom::new();

    for (i, hash_len) in [32u16, 48, 64].into_iter().enumerate() {
        let max = 256 - hash_len - 2;
        macro_rules! encoding {
            ($c:ident, $salt:ident) => {
                $c::signature::RsaSignatureEncoding::get(
                    $c::rsa::RsaSignaturePadding::PSS,
                    digests!($c)[i],
                )
                .unwrap()
                .copy_with_pss_salt_length($salt)
            };
        }
        macro_rules! parameters {
            ($c:ident, $salt:ident) => {
                &*Box::leak(Box::new(
                    $c::rsa::RsaParameters::get(
                        $c::rsa::RsaSignaturePadding::PSS,
                        digests!($c)[i],
                        $c::rsa::KeySize::Rsa2048,
                    )
                    .unwrap()
                    .copy_with_pss_salt_length($salt),
                ))
            };
        }
        for salt in [
            None,
            Some(0),
            Some(max),
            Some(max + 1),
            Some(256),
            Some(u16::MAX),
        ] {
            use ours::rsa::RsaPssSaltLength as Ours;
            use theirs::rsa::RsaPssSaltLength as Theirs;
            let (ours_salt, theirs_salt) = match salt {
                None => (Ours::Max, Theirs::Max),
                Some(len) => (Ours::Custom(len), Theirs::Custom(len)),
            };
            let ours_encoding = encoding!(ours, ours_salt);
            let theirs_encoding = encoding!(theirs, theirs_salt);
            for len in [0, 255, 257] {
                let signed = ours_pair.sign(&ours_encoding, &ours_rng, MSG, &mut vec![0; len]);
                assert!(signed.is_err(), "{len}");
            }
            let (mut ours_sig, mut theirs_sig) = ([0; 256], [0; 256]);
            let ours = ours_pair.sign(&ours_encoding, &ours_rng, MSG, &mut ours_sig);
            let theirs = theirs_pair.sign(&theirs_encoding, &theirs_rng, MSG, &mut theirs_sig);
            assert_eq!(
                ours.is_ok(),
                salt.is_none_or(|salt| salt <= max),
                "{ours_salt:?}"
            );
            assert_eq!(ours.is_ok(), theirs.is_ok(), "{ours_salt:?}");
            let ours_key =
                ours::signature::UnparsedPublicKey::new(parameters!(ours, ours_salt), public);
            let theirs_key =
                theirs::signature::UnparsedPublicKey::new(parameters!(theirs, theirs_salt), public);
            // A buffer left unsigned verifies as nothing.
            assert_eq!(ours_key.verify(MSG, &theirs_sig).is_ok(), theirs.is_ok());
            assert_eq!(theirs_key.verify(MSG, &ours_sig).is_ok(), ours.is_ok());
        }
    }
}

/// `with_algorithm` signs as the algorithm it is given, for every pair of
/// algorithms on a curve, and refuses one on another curve as aws-lc-rs does.
#[test]
fn ecdsa_with_algorithm() {
    macro_rules! algorithms {
        ($c:ident) => {{
            use $c::signature::*;
            [EcdsaCurve::P256, EcdsaCurve::P384, EcdsaCurve::P521].map(|curve| {
                let mut found = Vec::new();
                for digest in &digests!($c)[..SUPPORTED_DIGESTS] {
                    for format in [EcdsaSignatureFormat::ASN1, EcdsaSignatureFormat::Fixed] {
                        found.push(EcdsaSigningAlgorithm::get(curve, digest, format).unwrap());
                    }
                }
                found
            })
        }};
    }
    let (ours_algs, theirs_algs) = (algorithms!(ours), algorithms!(theirs));
    let rng = ours::rand::SystemRandom::new();
    for (curve, algs) in ours_algs.iter().enumerate() {
        for first in algs {
            let key = ours::signature::EcdsaKeyPair::generate(first).unwrap();
            for (i, second) in algs.iter().enumerate() {
                let key = key.with_algorithm(second).unwrap();
                assert_eq!(key.algorithm(), *second);
                let sig = key.sign(&rng, MSG).unwrap();
                theirs::signature::UnparsedPublicKey::new(
                    theirs_algs[curve][i].verification_algorithm(),
                    key.public_key().as_ref(),
                )
                .verify(MSG, sig.as_ref())
                .unwrap();
            }
        }
        let other = (curve + 1) % 3;
        let ours = ours::signature::EcdsaKeyPair::generate(algs[0]).unwrap();
        let theirs = theirs::signature::EcdsaKeyPair::generate(theirs_algs[curve][0]).unwrap();
        let ours = ours.with_algorithm(ours_algs[other][0]).unwrap_err();
        let theirs = theirs.with_algorithm(theirs_algs[other][0]).unwrap_err();
        same_rejection(&ours, &theirs);
    }
}

#[track_caller]
fn same_rejection(ours: &ours::error::KeyRejected, theirs: &theirs::error::KeyRejected) {
    assert_eq!(ours.description_(), theirs.description_());
    assert_eq!(ours.to_string(), theirs.to_string());
}

#[track_caller]
fn same_debug(ours: &dyn Debug, theirs: &dyn Debug) {
    assert_eq!(format!("{ours:?}"), format!("{theirs:?}"));
}

/// Each ML-DSA parameter set, in both crates: signing algorithm and
/// verification algorithm.
macro_rules! ml_dsa {
    ($c:ident) => {
        [
            (&$c::signature::ML_DSA_44_SIGNING, &$c::signature::ML_DSA_44),
            (&$c::signature::ML_DSA_65_SIGNING, &$c::signature::ML_DSA_65),
            (&$c::signature::ML_DSA_87_SIGNING, &$c::signature::ML_DSA_87),
        ]
    };
}

/// A key gives its seed however it was loaded, but from its expanded form
/// alone, which has none.
#[test]
fn ml_dsa_seeds() {
    use theirs::encoding::AsRawBytes as _;

    for (ours_alg, theirs_alg) in ml_dsa!(ours).into_iter().zip(ml_dsa!(theirs)) {
        let (ours_alg, theirs_alg) = (ours_alg.0, theirs_alg.0);
        let seed = [0x5a; 32];
        let pair = theirs::signature::PqdsaKeyPair::from_seed(theirs_alg, &seed).unwrap();
        let raw = pair.private_key().as_raw_bytes().unwrap();
        let seed_form = pair.to_pkcs8v1().unwrap().as_ref().to_vec();
        // `version` and `privateKeyAlgorithm`, after the outer header.
        let head = &seed_form[2..18];
        let pkcs8 = |key: &[u8]| der(0x30, &[head, &der(0x04, key)].concat());
        let expanded = der(0x04, raw.as_ref());
        let both = der(0x30, &[&der(0x04, &seed)[..], &expanded].concat());

        for (der, has_seed) in [
            (seed_form.clone(), true),
            (pkcs8(&both), true),
            (pkcs8(&expanded), false),
        ] {
            let ours = ours::signature::PqdsaKeyPair::from_pkcs8(ours_alg, &der).unwrap();
            let theirs = theirs::signature::PqdsaKeyPair::from_pkcs8(theirs_alg, &der).unwrap();
            assert_eq!(ours.public_key().as_ref(), theirs.public_key().as_ref());
            let (ours, theirs) = (ours.seed(), theirs.seed());
            assert_eq!(ours.is_ok(), has_seed);
            assert_eq!(theirs.is_ok(), has_seed);
            if let (Ok(ours), Ok(theirs)) = (ours, theirs) {
                assert_eq!(ours.as_ref(), seed);
                assert_eq!(theirs.as_ref(), seed);
                same_debug(&ours, &theirs);
            }
        }
        let ours = ours::signature::PqdsaKeyPair::from_raw_private_key(ours_alg, raw.as_ref());
        assert!(ours.unwrap().seed().is_err());
    }
}

/// A DER element tagged `tag` holding `contents`.
fn der(tag: u8, contents: &[u8]) -> Vec<u8> {
    let len = contents.len();
    let mut out = vec![tag];
    match len {
        0..=0x7f => out.push(len as u8),
        0x80..=0xff => out.extend([0x81, len as u8]),
        _ => out.extend([0x82, (len >> 8) as u8, len as u8]),
    }
    out.extend_from_slice(contents);
    out
}

/// Contexts up to 255 bytes sign and verify across the crates, and longer
/// ones, short buffers, and other contexts are refused alike.
#[test]
fn ml_dsa_contexts() {
    let max = ours::signature::MAX_SIGNATURE_CONTEXT_LEN;
    assert_eq!(max, theirs::signature::MAX_SIGNATURE_CONTEXT_LEN);

    for (ours_alg, theirs_alg) in ml_dsa!(ours).into_iter().zip(ml_dsa!(theirs)) {
        let seed = [0x5a; 32];
        let ours = ours::signature::PqdsaKeyPair::from_seed(ours_alg.0, &seed).unwrap();
        let theirs = theirs::signature::PqdsaKeyPair::from_seed(theirs_alg.0, &seed).unwrap();
        let ours_verifier = ours::signature::PqdsaVerifier::from(&ours);
        let theirs_verifier = theirs::signature::PqdsaVerifier::from(&theirs);
        same_debug(&ours_verifier, &theirs_verifier);
        assert_eq!(ours_verifier.algorithm(), ours_alg.1);
        let sig_len = ours_alg.0.signature_len();

        for context_len in [0, 1, max, max + 1, 1000] {
            let context = vec![7; context_len];
            for len in [0, sig_len - 1, sig_len, sig_len + 1] {
                let (mut ours_sig, mut theirs_sig) = (vec![0; len], vec![0; len]);
                let signed = ours.sign_with_context(MSG, &context, &mut ours_sig);
                let expected = theirs.sign_with_context(MSG, &context, &mut theirs_sig);
                assert_eq!(signed.ok(), expected.ok(), "{context_len}, {len}");
                let ok = context_len <= max && len >= sig_len;
                assert_eq!(signed.ok(), ok.then_some(sig_len), "{context_len}, {len}");
                if !ok {
                    // Neither writes to a buffer it refuses.
                    assert_eq!(ours_sig, theirs_sig);
                    continue;
                }
                for sig in [&ours_sig[..sig_len], &theirs_sig[..sig_len]] {
                    let longer = [&context[..], &[7]].concat();
                    for (context, accepted) in [
                        (&context[..], true),
                        (&longer, false),
                        (b"other", false),
                        (b"", context_len == 0),
                    ] {
                        let ours = ours_verifier.verify_with_context(MSG, context, sig);
                        let theirs = theirs_verifier.verify_with_context(MSG, context, sig);
                        assert_eq!(ours.is_ok(), accepted);
                        assert_eq!(theirs.is_ok(), accepted);
                    }
                    assert_eq!(ours_verifier.verify(MSG, sig).is_ok(), context_len == 0);
                }
            }
        }
    }
}

/// `PqdsaVerifier` takes an ML-DSA key of any set, and refuses another
/// algorithm's for aws-lc-rs's reason.
#[test]
fn ml_dsa_verifier_refuses_other_algorithms() {
    let ours_key = ours::signature::Ed25519KeyPair::from_seed_unchecked(&[7; 32]).unwrap();
    let public = ours_key.public_key().as_ref();
    let ours = ours::signature::ParsedPublicKey::new(&ours::signature::ED25519, public).unwrap();
    let theirs =
        theirs::signature::ParsedPublicKey::new(&theirs::signature::ED25519, public).unwrap();
    same_rejection(
        &ours::signature::PqdsaVerifier::new(&ours).unwrap_err(),
        &theirs::signature::PqdsaVerifier::new(&theirs).unwrap_err(),
    );
    same_rejection(
        &ours::signature::PqdsaVerifier::try_from(&ours).unwrap_err(),
        &theirs::signature::PqdsaVerifier::try_from(&theirs).unwrap_err(),
    );
}

/// `LessSafeKey::seal_out_of_place_append` appends what aws-lc-rs's does.
#[cfg(feature = "alloc")]
#[test]
fn seal_append() {
    macro_rules! seal {
        ($c:ident, $algorithm:ident, $len:expr, $extra:expr) => {{
            use $c::aead::{Aad, LessSafeKey, Nonce, UnboundKey, $algorithm};
            let key = UnboundKey::new(&$algorithm, &[7; 32][..$algorithm.key_len()]).unwrap();
            let mut out = b"header".to_vec();
            LessSafeKey::new(key)
                .seal_out_of_place_append(
                    Nonce::assume_unique_for_key([1; 12]),
                    Aad::from(b"aad"),
                    &vec![0x42; $len],
                    $extra,
                    &mut out,
                )
                .unwrap();
            out
        }};
    }
    for len in [0, 1, 16, 1000] {
        for extra in [&[][..], &[23], &[9; 20]] {
            assert_eq!(
                seal!(ours, AES_128_GCM, len, extra),
                seal!(theirs, AES_128_GCM, len, extra)
            );
            assert_eq!(
                seal!(ours, AES_192_GCM, len, extra),
                seal!(theirs, AES_192_GCM, len, extra)
            );
            assert_eq!(
                seal!(ours, AES_256_GCM, len, extra),
                seal!(theirs, AES_256_GCM, len, extra)
            );
            assert_eq!(
                seal!(ours, CHACHA20_POLY1305, len, extra),
                seal!(theirs, CHACHA20_POLY1305, len, extra)
            );
        }
    }
}
