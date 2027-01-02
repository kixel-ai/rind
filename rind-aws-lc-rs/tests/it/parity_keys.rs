// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Differential API-parity tests comparing `rind-aws-lc-rs` directly against
//! `aws-lc-rs` across asymmetric primitives: agreement, ECDSA, Ed25519, RSA,
//! PQDSA (ML-DSA), KEM (ML-KEM), generic signature types, and encodings.

#![cfg(not(miri))]

use core::fmt::Debug;

use aws_lc_rs as theirs;
use rind_aws_lc_rs as ours;
use rind_test_support::vectors::der;

macro_rules! both {
    (|$c:ident| $body:expr) => {{
        let ours = {
            use rind_aws_lc_rs as $c;
            $body
        };
        let theirs = {
            use aws_lc_rs as $c;
            $body
        };
        (ours, theirs)
    }};
}

fn assert_send_sync<T: Send + Sync>() {}
fn assert_copy_clone<T: Copy + Clone>() {}
fn assert_eq_clone<T: Eq + PartialEq + Clone>() {}

#[track_caller]
fn same_debug(ours: &dyn Debug, theirs: &dyn Debug) {
    assert_eq!(format!("{ours:?}"), format!("{theirs:?}"));
}

#[test]
fn agreement_api_parity() {
    assert_send_sync::<ours::agreement::PrivateKey>();
    assert_send_sync::<ours::agreement::EphemeralPrivateKey>();
    assert_send_sync::<ours::agreement::PublicKey>();
    assert_send_sync::<ours::agreement::ParsedPublicKey>();
    assert_send_sync::<ours::agreement::UnparsedPublicKey<&[u8]>>();
    assert_copy_clone::<ours::agreement::UnparsedPublicKey<&[u8]>>();
    assert_send_sync::<ours::agreement::UnparsedPublicKey<Vec<u8>>>();

    let (o, t) = both!(|c| {
        use c::encoding::EcPublicKeyUncompressedBin;

        let rng = c::rand::SystemRandom::new();
        let mut out = Vec::new();
        for alg in [
            &c::agreement::X25519,
            &c::agreement::ECDH_P256,
            &c::agreement::ECDH_P384,
            &c::agreement::ECDH_P521,
        ] {
            // EphemeralPrivateKey + agree_ephemeral + bad peer never calls KDF.
            let eph_a = c::agreement::EphemeralPrivateKey::generate(alg, &rng).unwrap();
            let eph_b = c::agreement::EphemeralPrivateKey::generate(alg, &rng).unwrap();
            let dbg_eph = format!("{eph_a:?}");
            let pub_a = eph_a.compute_public_key().unwrap();
            let pub_b = eph_b.compute_public_key().unwrap();
            assert_eq!(pub_a.algorithm(), alg);
            let s_a = c::agreement::agree_ephemeral(
                eph_a,
                c::agreement::UnparsedPublicKey::new(alg, pub_b.as_ref()),
                (),
                |s| Ok(s.to_vec()),
            )
            .unwrap();
            let s_b = c::agreement::agree_ephemeral(
                eph_b,
                c::agreement::UnparsedPublicKey::new(alg, pub_a.as_ref()),
                (),
                |s| Ok(s.to_vec()),
            )
            .unwrap();
            assert_eq!(s_a, s_b);

            let eph_bad = c::agreement::EphemeralPrivateKey::generate(alg, &rng).unwrap();
            let mut kdf_called = false;
            let bad_res = c::agreement::agree_ephemeral(
                eph_bad,
                c::agreement::UnparsedPublicKey::new(alg, &[1, 2, 3]),
                "custom-err",
                |_| {
                    kdf_called = true;
                    Ok(())
                },
            );

            // PrivateKey accessors, repeated agree, PublicKey outliving PrivateKey,
            // EcPublicKeyUncompressedBin, ParsedPublicKey::try_from(&UnparsedPublicKey).
            let priv_k = c::agreement::PrivateKey::generate(alg).unwrap();
            let dbg_priv = format!("{priv_k:?}");
            assert_eq!(priv_k.algorithm(), alg);
            let pk = priv_k.compute_public_key().unwrap();
            let pk_clone = pk.clone();
            let uncomp_ok = <c::agreement::PublicKey as c::encoding::AsBigEndian<
                EcPublicKeyUncompressedBin<'_>,
            >>::as_be_bytes(&pk)
            .is_ok();

            let unparsed = c::agreement::UnparsedPublicKey::new(alg, pk_clone.as_ref());
            assert_eq!(unparsed.algorithm(), alg);
            let parsed = c::agreement::ParsedPublicKey::try_from(&unparsed).unwrap();
            assert_eq!(parsed.alg(), alg);
            assert_eq!(parsed.as_ref(), pk_clone.as_ref());
            let parsed_clone = parsed.clone();

            let r1 = c::agreement::agree(&priv_k, parsed.clone(), (), |s| Ok(s.to_vec())).unwrap();
            let r2 = c::agreement::agree(&priv_k, parsed_clone, (), |s| Ok(s.to_vec())).unwrap();
            assert_eq!(r1, r2);
            drop(priv_k);
            let pk_alive = pk.as_ref().len();

            out.push((
                dbg_eph,
                dbg_priv,
                bad_res,
                kdf_called,
                uncomp_ok,
                pk_alive,
                format!("{:?}", parsed.format()),
            ));
        }

        // Algorithm mismatch returns caller's error_value.
        let p256 = c::agreement::PrivateKey::generate(&c::agreement::ECDH_P256).unwrap();
        let x_pub = c::agreement::PrivateKey::generate(&c::agreement::X25519)
            .unwrap()
            .compute_public_key()
            .unwrap();
        let x_parsed = c::agreement::ParsedPublicKey::try_from(
            c::agreement::UnparsedPublicKey::new(&c::agreement::X25519, x_pub.as_ref()),
        )
        .unwrap();
        let mismatch = c::agreement::agree(&p256, x_parsed, "alg-mismatch", |_| Ok(()));

        // Deterministic Debug on UnparsedPublicKey & ParsedPublicKey with fixed bytes.
        let fixed_upk =
            c::agreement::UnparsedPublicKey::new(&c::agreement::X25519, &[1u8, 2, 3][..]);
        let dbg_upk = format!("{fixed_upk:?}");
        let fixed_pk = c::agreement::PrivateKey::from_private_key(&c::agreement::X25519, &[7; 32])
            .unwrap()
            .compute_public_key()
            .unwrap();
        let dbg_pk = format!("{fixed_pk:?}");
        let fixed_parsed = c::agreement::ParsedPublicKey::try_from(
            c::agreement::UnparsedPublicKey::new(&c::agreement::X25519, fixed_pk.as_ref()),
        )
        .unwrap();
        // `aws-lc-rs`'s `#[derive(Debug)]` prints an internal C pointer address,
        // so check structure rather than raw string equality.
        let dbg_parsed = format!("{fixed_parsed:?}");
        assert!(dbg_parsed.starts_with("ParsedPublicKey {"));
        assert!(dbg_parsed.contains("format: Raw"));

        (out, mismatch, dbg_upk, dbg_pk)
    });
    assert_eq!(o, t);
}

#[test]
fn ecdsa_api_parity() {
    use ours::encoding::AsBigEndian as _;
    use ours::signature::KeyPair as _;
    use theirs::encoding::AsBigEndian as _;
    use theirs::signature::KeyPair as _;

    // Compile-time traits and const-context algorithm selection/accessors.
    assert_send_sync::<ours::signature::EcdsaKeyPair>();
    assert_send_sync::<ours::signature::Signature>();
    assert_eq_clone::<ours::signature::EcdsaCurve>();
    assert_copy_clone::<ours::signature::EcdsaCurve>();
    assert_eq_clone::<ours::signature::EcdsaSignatureFormat>();
    assert_copy_clone::<ours::signature::EcdsaSignatureFormat>();

    const CONST_SIGN: &ours::signature::EcdsaSigningAlgorithm =
        match ours::signature::EcdsaSigningAlgorithm::get(
            ours::signature::EcdsaCurve::P256,
            &ours::digest::SHA256,
            ours::signature::EcdsaSignatureFormat::ASN1,
        ) {
            Some(alg) => alg,
            None => panic!("missing P-256 SHA-256 ASN.1"),
        };
    const CONST_VER: &ours::signature::EcdsaVerificationAlgorithm =
        CONST_SIGN.verification_algorithm();
    const CONST_SHA1_NONE: bool = ours::signature::EcdsaSigningAlgorithm::get(
        ours::signature::EcdsaCurve::P256,
        &ours::digest::SHA1_FOR_LEGACY_USE_ONLY,
        ours::signature::EcdsaSignatureFormat::ASN1,
    )
    .is_none();
    const {
        assert!(CONST_SHA1_NONE);
    }
    assert_eq!(CONST_VER, &ours::signature::ECDSA_P256_SHA256_ASN1);

    // Clone-then-drop, with_algorithm leaving original intact, to_pkcs8v1 == generate_pkcs8,
    // EcPublicKeyUncompressedBin, Debug, wrong-digest refusal, ParsedPublicKey::as_der().
    let o_rng = ours::rand::SystemRandom::new();
    let doc = ours::signature::EcdsaKeyPair::generate_pkcs8(
        &ours::signature::ECDSA_P256_SHA256_ASN1_SIGNING,
        &o_rng,
    )
    .unwrap();
    let o_kp = ours::signature::EcdsaKeyPair::from_pkcs8(
        &ours::signature::ECDSA_P256_SHA256_ASN1_SIGNING,
        doc.as_ref(),
    )
    .unwrap();
    let t_kp = theirs::signature::EcdsaKeyPair::from_pkcs8(
        &theirs::signature::ECDSA_P256_SHA256_ASN1_SIGNING,
        doc.as_ref(),
    )
    .unwrap();
    assert_eq!(o_kp.to_pkcs8v1().unwrap().as_ref(), doc.as_ref());
    assert_eq!(t_kp.to_pkcs8v1().unwrap().as_ref(), doc.as_ref());

    same_debug(&o_kp, &t_kp);
    same_debug(o_kp.public_key(), t_kp.public_key());
    same_debug(&o_kp.private_key(), &t_kp.private_key());
    let o_sec1: ours::encoding::EcPrivateKeyRfc5915Der<'_> =
        ours::encoding::AsDer::as_der(&o_kp.private_key()).unwrap();
    let t_sec1: theirs::encoding::EcPrivateKeyRfc5915Der<'_> =
        theirs::encoding::AsDer::as_der(&t_kp.private_key()).unwrap();
    same_debug(&o_sec1, &t_sec1);

    let o_uncomp: ours::encoding::EcPublicKeyUncompressedBin<'_> =
        o_kp.public_key().as_be_bytes().unwrap();
    let t_uncomp: theirs::encoding::EcPublicKeyUncompressedBin<'_> =
        t_kp.public_key().as_be_bytes().unwrap();
    assert_eq!(o_uncomp.as_ref(), t_uncomp.as_ref());
    let pk_copy = o_kp.public_key().clone();
    assert_eq!(pk_copy.as_ref(), o_kp.public_key().as_ref());

    // with_algorithm leaves original intact, clone survives drop.
    let o_fixed = o_kp
        .with_algorithm(&ours::signature::ECDSA_P256_SHA256_FIXED_SIGNING)
        .unwrap();
    assert_eq!(
        o_kp.algorithm(),
        &ours::signature::ECDSA_P256_SHA256_ASN1_SIGNING
    );
    assert_eq!(
        o_fixed.to_pkcs8v1().unwrap().as_ref(),
        o_kp.to_pkcs8v1().unwrap().as_ref()
    );
    let o_cloned = o_kp.clone();
    drop(o_kp);
    let sig = o_cloned.sign(&o_rng, b"after drop").unwrap();

    // ParsedPublicKey::algorithm(), clone(), Debug, as_der(), direct VerificationAlgorithm,
    // and mismatched digest rejection.
    let o_parsed = ours::signature::ParsedPublicKey::new(
        &ours::signature::ECDSA_P256_SHA256_ASN1,
        o_cloned.public_key().as_ref(),
    )
    .unwrap();
    let t_parsed = theirs::signature::ParsedPublicKey::new(
        &theirs::signature::ECDSA_P256_SHA256_ASN1,
        t_kp.public_key().as_ref(),
    )
    .unwrap();
    same_debug(&o_parsed, &t_parsed);
    let o_upk = ours::signature::UnparsedPublicKey::new(
        &ours::signature::ECDSA_P256_SHA256_ASN1,
        o_cloned.public_key().as_ref(),
    );
    let t_upk = theirs::signature::UnparsedPublicKey::new(
        &theirs::signature::ECDSA_P256_SHA256_ASN1,
        t_kp.public_key().as_ref(),
    );
    same_debug(&o_upk, &t_upk);
    assert_copy_clone::<ours::signature::UnparsedPublicKey<&[u8]>>();
    assert_eq!(o_upk.as_ref(), t_upk.as_ref());
    let _ = o_parsed.clone();
    assert_eq!(
        format!("{:?}", o_parsed.algorithm()),
        format!("{:?}", t_parsed.algorithm())
    );
    let o_spki: ours::encoding::PublicKeyX509Der<'_> =
        ours::encoding::AsDer::as_der(&o_parsed).unwrap();
    let t_spki: theirs::encoding::PublicKeyX509Der<'_> =
        theirs::encoding::AsDer::as_der(&t_parsed).unwrap();
    assert_eq!(o_spki.as_ref(), t_spki.as_ref());

    // Wrong digest rejected by sign_digest & verify_digest.
    let o_sha384 = ours::digest::digest(&ours::digest::SHA384, b"after drop");
    let t_sha384 = theirs::digest::digest(&theirs::digest::SHA384, b"after drop");
    assert_eq!(
        o_cloned.sign_digest(&o_sha384).is_ok(),
        t_kp.sign_digest(&t_sha384).is_ok()
    );
    assert!(o_cloned.sign_digest(&o_sha384).is_err());
    assert_eq!(
        o_upk.verify_digest(&o_sha384, sig.as_ref()).is_ok(),
        t_upk.verify_digest(&t_sha384, sig.as_ref()).is_ok()
    );
    assert!(o_upk.verify_digest(&o_sha384, sig.as_ref()).is_err());

    // Direct VerificationAlgorithm::verify_sig & verify_digest_sig.
    let o_sha256 = ours::digest::digest(&ours::digest::SHA256, b"after drop");
    ours::signature::VerificationAlgorithm::verify_sig(
        &ours::signature::ECDSA_P256_SHA256_ASN1,
        o_cloned.public_key().as_ref(),
        b"after drop",
        sig.as_ref(),
    )
    .unwrap();
    ours::signature::VerificationAlgorithm::verify_digest_sig(
        &ours::signature::ECDSA_P256_SHA256_ASN1,
        o_cloned.public_key().as_ref(),
        &o_sha256,
        sig.as_ref(),
    )
    .unwrap();

    // Structural PKCS#8 edge cases: inner [0] matching OID, mismatched OID, missing [1] publicKey.
    let scalar: theirs::encoding::EcPrivateKeyBin<'_> = t_kp.private_key().as_be_bytes().unwrap();
    let ec_oid = der(0x06, &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01]);
    let p256_oid = der(0x06, &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07]);
    let p384_oid = der(0x06, &[0x2b, 0x81, 0x04, 0x00, 0x22]);
    let pub_field = der(
        0xa1,
        &der(0x03, &[&[0u8][..], t_kp.public_key().as_ref()].concat()),
    );
    let make_p8 = |inner_params: &[u8], pub_bytes: &[u8]| {
        let sec1 = der(
            0x30,
            &[
                &[0x02, 0x01, 0x01][..],
                &der(0x04, scalar.as_ref()),
                inner_params,
                pub_bytes,
            ]
            .concat(),
        );
        der(
            0x30,
            &[
                &[0x02, 0x01, 0x00][..],
                &der(0x30, &[&ec_oid[..], &p256_oid].concat()),
                &der(0x04, &sec1),
            ]
            .concat(),
        )
    };
    for (label, p8) in [
        (
            "matching inner OID",
            make_p8(&der(0xa0, &p256_oid), &pub_field),
        ),
        (
            "mismatched inner OID",
            make_p8(&der(0xa0, &p384_oid), &pub_field),
        ),
        ("missing public key", make_p8(&[], &[])),
    ] {
        let o_ok = ours::signature::EcdsaKeyPair::from_pkcs8(
            &ours::signature::ECDSA_P256_SHA256_ASN1_SIGNING,
            &p8,
        )
        .is_ok();
        let t_ok = theirs::signature::EcdsaKeyPair::from_pkcs8(
            &theirs::signature::ECDSA_P256_SHA256_ASN1_SIGNING,
            &p8,
        )
        .is_ok();
        assert_eq!(o_ok, t_ok, "{label}");
    }
}

#[test]
fn ed25519_api_parity() {
    use ours::encoding::AsDer as _;
    use ours::signature::KeyPair as _;
    use theirs::encoding::AsDer as _;
    use theirs::signature::KeyPair as _;

    assert_send_sync::<ours::signature::Ed25519KeyPair>();
    assert_eq!(&ours::signature::ED25519, &ours::signature::ED25519);

    // generate, generate_pkcs8, generate_pkcs8v1, AsDer<Pkcs8V1Der/V2Der>, try_sign, clone.
    let generated = ours::signature::Ed25519KeyPair::generate().unwrap();
    let v1: ours::encoding::Pkcs8V1Der<'_> = generated.as_der().unwrap();
    let v2: ours::encoding::Pkcs8V2Der<'_> = generated.as_der().unwrap();
    assert_eq!(v1.as_ref(), generated.to_pkcs8v1().unwrap().as_ref());
    assert_eq!(v2.as_ref(), generated.to_pkcs8().unwrap().as_ref());
    assert!(theirs::signature::Ed25519KeyPair::from_pkcs8(v2.as_ref()).is_ok());
    assert!(theirs::signature::Ed25519KeyPair::from_pkcs8_maybe_unchecked(v1.as_ref()).is_ok());

    let o_rng = ours::rand::SystemRandom::new();
    let p8v2 = ours::signature::Ed25519KeyPair::generate_pkcs8(&o_rng).unwrap();
    let p8v1 = ours::signature::Ed25519KeyPair::generate_pkcs8v1(&o_rng).unwrap();
    assert!(theirs::signature::Ed25519KeyPair::from_pkcs8(p8v2.as_ref()).is_ok());
    assert!(theirs::signature::Ed25519KeyPair::from_pkcs8_maybe_unchecked(p8v1.as_ref()).is_ok());

    let seed = [0x33u8; 32];
    let o_kp = ours::signature::Ed25519KeyPair::from_seed_unchecked(&seed).unwrap();
    let t_kp = theirs::signature::Ed25519KeyPair::from_seed_unchecked(&seed).unwrap();
    same_debug(&o_kp, &t_kp);
    same_debug(o_kp.public_key(), t_kp.public_key());
    same_debug(&o_kp.seed().unwrap(), &t_kp.seed().unwrap());
    let pk_copy = o_kp.public_key().clone();
    assert_eq!(pk_copy.as_ref(), o_kp.public_key().as_ref());

    let o_cloned = o_kp.clone();
    drop(o_kp);
    let sig = o_cloned.try_sign(b"ed msg").unwrap();
    assert_eq!(sig.as_ref(), t_kp.try_sign(b"ed msg").unwrap().as_ref());

    // verify_digest / verify_digest_sig fail; ParsedPublicKey::as_der() & direct verify_sig work.
    let o_digest = ours::digest::digest(&ours::digest::SHA256, b"ed msg");
    let t_digest = theirs::digest::digest(&theirs::digest::SHA256, b"ed msg");
    let o_upk =
        ours::signature::UnparsedPublicKey::new(&ours::signature::ED25519, pk_copy.as_ref());
    let t_upk =
        theirs::signature::UnparsedPublicKey::new(&theirs::signature::ED25519, pk_copy.as_ref());
    assert_eq!(
        o_upk.verify_digest(&o_digest, sig.as_ref()).is_ok(),
        t_upk.verify_digest(&t_digest, sig.as_ref()).is_ok()
    );
    assert!(o_upk.verify_digest(&o_digest, sig.as_ref()).is_err());

    let o_parsed = o_upk.parse().unwrap();
    let t_parsed = t_upk.parse().unwrap();
    assert!(o_parsed.verify_digest_sig(&o_digest, sig.as_ref()).is_err());
    let o_spki: ours::encoding::PublicKeyX509Der<'_> = o_parsed.as_der().unwrap();
    let t_spki: theirs::encoding::PublicKeyX509Der<'_> = t_parsed.as_der().unwrap();
    assert_eq!(o_spki.as_ref(), t_spki.as_ref());
    for key in [pk_copy.as_ref(), o_spki.as_ref()] {
        let verified = both!(|c| {
            use c::signature::VerificationAlgorithm as _;
            c::signature::ED25519
                .verify_sig(key, b"ed msg", sig.as_ref())
                .is_ok()
        });
        assert_eq!(verified, (true, true));
    }

    // PKCS#8 v1/v2 with attributes, v2 without [1] publicKey, v2 with [0]-tagged pubkey.
    let oid = der(0x06, &[0x2b, 0x65, 0x70]);
    let key = der(0x04, &der(0x04, &seed));
    let attrs = der(0xa0, &der(0x05, &[]));
    let pk_bits = [&[0u8][..], pk_copy.as_ref()].concat();
    for (label, doc) in [
        (
            "v1 with attributes",
            der(
                0x30,
                &[&[0x02, 0x01, 0x00][..], &der(0x30, &oid), &key, &attrs].concat(),
            ),
        ),
        (
            "v2 with attributes and pubkey",
            der(
                0x30,
                &[
                    &[0x02, 0x01, 0x01][..],
                    &der(0x30, &oid),
                    &key,
                    &attrs,
                    &der(0x81, &pk_bits),
                ]
                .concat(),
            ),
        ),
        (
            "v2 without pubkey",
            der(
                0x30,
                &[&[0x02, 0x01, 0x01][..], &der(0x30, &oid), &key].concat(),
            ),
        ),
        (
            "v2 with another pubkey",
            der(
                0x30,
                &[
                    &[0x02, 0x01, 0x01][..],
                    &der(0x30, &oid),
                    &key,
                    &der(0x81, &[0; 33]),
                ]
                .concat(),
            ),
        ),
        (
            "v2 pubkey tagged [0]",
            der(
                0x30,
                &[
                    &[0x02, 0x01, 0x01][..],
                    &der(0x30, &oid),
                    &key,
                    &der(0xa0, &der(0x03, &pk_bits)),
                ]
                .concat(),
            ),
        ),
    ] {
        assert_eq!(
            ours::signature::Ed25519KeyPair::from_pkcs8(&doc).is_ok(),
            theirs::signature::Ed25519KeyPair::from_pkcs8(&doc).is_ok(),
            "from_pkcs8 {label}"
        );
        assert_eq!(
            ours::signature::Ed25519KeyPair::from_pkcs8_maybe_unchecked(&doc).is_ok(),
            theirs::signature::Ed25519KeyPair::from_pkcs8_maybe_unchecked(&doc).is_ok(),
            "from_pkcs8_maybe_unchecked {label}"
        );
    }
}

#[test]
fn rsa_api_parity() {
    use ours::encoding::{AsDer as _, Pkcs8V1Der, PublicKeyX509Der};
    use ours::signature::KeyPair as _;
    use theirs::encoding::AsDer as _;
    use theirs::signature::KeyPair as _;

    // Compile-time traits, ownership compatibility, and const-context lookup.
    assert_send_sync::<ours::rsa::KeyPair>();
    assert_send_sync::<ours::rsa::PrivateDecryptingKey>();
    assert_send_sync::<ours::rsa::PublicEncryptingKey>();
    assert_send_sync::<ours::rsa::OaepPrivateDecryptingKey>();
    assert_send_sync::<ours::rsa::OaepPublicEncryptingKey>();
    assert_send_sync::<ours::rsa::PublicKeyComponents<&[u8]>>();
    assert_send_sync::<ours::rsa::PublicKeyComponents<Vec<u8>>>();
    assert_copy_clone::<ours::rsa::KeyPairComponents<&[u8]>>();
    assert_send_sync::<ours::rsa::KeyPairComponents<Vec<u8>>>();
    assert_send_sync::<ours::signature::RsaSubjectPublicKey>();
    assert_eq_clone::<ours::rsa::RsaSignaturePadding>();
    assert_copy_clone::<ours::rsa::RsaSignaturePadding>();

    const CONST_PARAMS: ours::rsa::RsaParameters = match ours::rsa::RsaParameters::get(
        ours::rsa::RsaSignaturePadding::PSS,
        &ours::digest::SHA256,
        ours::rsa::KeySize::Rsa2048,
    ) {
        Some(p) => p.copy_with_pss_salt_length(ours::rsa::RsaPssSaltLength::Digest),
        None => panic!("missing RSA PSS SHA-256"),
    };
    assert_eq!(CONST_PARAMS.min_modulus_len(), 2048);

    // Ownership compatibility: &alg cloned stays &T, moves into closure.
    #[allow(noop_method_call)]
    {
        let alg_ref: &ours::rsa::RsaParameters = &ours::signature::RSA_PKCS1_2048_8192_SHA256;
        let _: &ours::rsa::RsaParameters = alg_ref.clone();
        let enc_ref: &ours::signature::RsaSignatureEncoding = &ours::signature::RSA_PKCS1_SHA256;
        let _: &ours::signature::RsaSignatureEncoding = enc_ref.clone();
    }

    // KeySize::len() matches aws-lc-rs.
    let (o, t) = both!(|c| [
        c::rsa::KeySize::Rsa2048.len(),
        c::rsa::KeySize::Rsa3072.len(),
        c::rsa::KeySize::Rsa4096.len(),
        c::rsa::KeySize::Rsa8192.len(),
    ]);
    assert_eq!(o, t);

    // ours::rsa::KeyPair::generate & PrivateDecryptingKey::generate + as_der roundtrip.
    let gen_kp = ours::rsa::KeyPair::generate(ours::rsa::KeySize::Rsa2048).unwrap();
    let gen_p8: Pkcs8V1Der<'_> = gen_kp.as_der().unwrap();
    let their_loaded = theirs::rsa::KeyPair::from_pkcs8(gen_p8.as_ref()).unwrap();
    assert_eq!(
        gen_kp.public_key().as_ref(),
        their_loaded.public_key().as_ref()
    );

    let gen_dec = ours::rsa::PrivateDecryptingKey::generate(ours::rsa::KeySize::Rsa2048).unwrap();
    let gen_dec_p8: Pkcs8V1Der<'_> = gen_dec.as_der().unwrap();
    let their_dec = theirs::rsa::PrivateDecryptingKey::from_pkcs8(gen_dec_p8.as_ref()).unwrap();
    let o_pub_x509: PublicKeyX509Der<'_> = gen_dec.public_key().as_der().unwrap();
    let t_pub_x509: theirs::encoding::PublicKeyX509Der<'_> =
        their_dec.public_key().as_der().unwrap();
    assert_eq!(o_pub_x509.as_ref(), t_pub_x509.as_ref());

    // Clone-then-drop, Debug, key_size_bytes/bits, OaepAlgorithm::id/Debug,
    // OAEP boundaries (empty label, empty plaintext, max_plaintext_size, +1).
    let pkcs8 = include_bytes!("../data/aws-lc-rs/rsa_test_private_key_2048.p8");
    let o_kp = ours::rsa::KeyPair::from_pkcs8(pkcs8).unwrap();
    let t_kp = theirs::rsa::KeyPair::from_pkcs8(pkcs8).unwrap();
    same_debug(&o_kp, &t_kp);
    same_debug(o_kp.public_key(), t_kp.public_key());
    let o_kp_clone = o_kp.clone();
    drop(o_kp);
    let mut sig = vec![0u8; o_kp_clone.public_modulus_len()];
    o_kp_clone
        .sign(
            &ours::signature::RSA_PKCS1_SHA256,
            &ours::rand::SystemRandom::new(),
            b"msg",
            &mut sig,
        )
        .unwrap();

    // RsaParameters::public_modulus_len success path.
    let pkcs1_8192 = theirs::rsa::KeyPair::from_pkcs8(include_bytes!(
        "../data/aws-lc-rs/rsa_test_private_key_8192.p8"
    ))
    .unwrap();
    for pk in [t_kp.public_key().as_ref(), pkcs1_8192.public_key().as_ref()] {
        assert_eq!(
            ours::rsa::RsaParameters::public_modulus_len(pk).unwrap(),
            theirs::rsa::RsaParameters::public_modulus_len(pk).unwrap()
        );
    }

    // verify_digest / verify_digest_sig always return Err for RSA.
    let o_d = ours::digest::digest(&ours::digest::SHA256, b"msg");
    let o_upk = ours::signature::UnparsedPublicKey::new(
        &ours::signature::RSA_PKCS1_2048_8192_SHA256,
        o_kp_clone.public_key().as_ref(),
    );
    assert!(o_upk.verify_digest(&o_d, &sig).is_err());
    assert!(
        o_upk
            .parse()
            .unwrap()
            .verify_digest_sig(&o_d, &sig)
            .is_err()
    );

    let (o, t) = both!(|c| {
        let dec = c::rsa::PrivateDecryptingKey::from_pkcs8(pkcs8).unwrap();
        let enc = dec.public_key();
        let sizes = (
            dec.key_size_bytes(),
            dec.key_size_bits(),
            enc.key_size_bytes(),
            enc.key_size_bits(),
        );
        let oaep_dec = c::rsa::OaepPrivateDecryptingKey::new(dec.clone()).unwrap();
        let oaep_enc = c::rsa::OaepPublicEncryptingKey::new(enc.clone()).unwrap();
        let oaep_sizes = (
            oaep_dec.key_size_bytes(),
            oaep_dec.key_size_bits(),
            oaep_enc.key_size_bytes(),
            oaep_enc.key_size_bits(),
        );
        let debugs = (
            format!("{dec:?}"),
            format!("{enc:?}"),
            format!("{oaep_dec:?}"),
            format!("{oaep_enc:?}"),
            format!("{:?}", c::rsa::OAEP_SHA256_MGF1SHA256),
            format!("{:?}", c::rsa::OAEP_SHA256_MGF1SHA256.id()),
        );
        let dec_clone = dec.clone();
        let enc_clone = enc.clone();
        drop(dec);
        drop(enc);
        let oaep_dec2 = c::rsa::OaepPrivateDecryptingKey::new(dec_clone).unwrap();
        let oaep_enc2 = c::rsa::OaepPublicEncryptingKey::new(enc_clone).unwrap();

        let max = oaep_enc2.max_plaintext_size(&c::rsa::OAEP_SHA256_MGF1SHA256);
        let mut ct = vec![0u8; oaep_enc2.ciphertext_size()];
        let mut pt = vec![0u8; oaep_dec2.min_output_size()];

        // Empty plaintext with Some(&[]) label.
        let c0 = oaep_enc2
            .encrypt(&c::rsa::OAEP_SHA256_MGF1SHA256, &[], &mut ct, Some(&[]))
            .unwrap();
        let p0 = oaep_dec2
            .decrypt(&c::rsa::OAEP_SHA256_MGF1SHA256, c0, &mut pt, Some(&[]))
            .unwrap()
            .to_vec();

        // Exact max_plaintext_size succeeds; max + 1 fails.
        let max_msg = vec![0x66u8; max];
        let cm = oaep_enc2
            .encrypt(&c::rsa::OAEP_SHA256_MGF1SHA256, &max_msg, &mut ct, None)
            .unwrap();
        let pm = oaep_dec2
            .decrypt(&c::rsa::OAEP_SHA256_MGF1SHA256, cm, &mut pt, None)
            .unwrap()
            .to_vec();
        let over_ok = oaep_enc2
            .encrypt(
                &c::rsa::OAEP_SHA256_MGF1SHA256,
                &vec![0u8; max + 1],
                &mut ct,
                None,
            )
            .is_ok();

        (sizes, oaep_sizes, debugs, p0, pm == max_msg, over_ok)
    });
    assert_eq!(o, t);

    // RsaKeyPair::from_components success, non-Debug AsRef<[u8]>, Debug redaction,
    // leading zeros on private components, and invalid component matrix.
    struct Opaque(Vec<u8>);
    impl AsRef<[u8]> for Opaque {
        fn as_ref(&self) -> &[u8] {
            &self.0
        }
    }
    let der2048 = include_bytes!("../data/aws-lc-rs/rsa_test_private_key_2048.der");
    let [_, n, e, d, p, q, dp, dq, qi] = {
        use p256::pkcs8::der::{Decode, Error, Reader, SliceReader, asn1::UintRef};
        SliceReader::new(der2048)
            .unwrap()
            .sequence(|reader| {
                Ok::<_, Error>(core::array::from_fn(|_| {
                    UintRef::decode(reader).unwrap().as_bytes()
                }))
            })
            .unwrap()
    };
    let ok_comp = ours::rsa::KeyPair::from_components(&ours::rsa::KeyPairComponents {
        public_key: ours::rsa::PublicKeyComponents {
            n: Opaque(n.to_vec()),
            e: Opaque(e.to_vec()),
        },
        d: Opaque(d.to_vec()),
        p: Opaque(p.to_vec()),
        q: Opaque(q.to_vec()),
        dP: Opaque(dp.to_vec()),
        dQ: Opaque(dq.to_vec()),
        qInv: Opaque(qi.to_vec()),
    })
    .unwrap();
    assert_eq!(ok_comp.public_key().as_ref(), t_kp.public_key().as_ref());

    // KeyPairComponents Debug redacts all private fields and matches aws-lc-rs.
    let o_kpc = ours::rsa::KeyPairComponents {
        public_key: ours::rsa::PublicKeyComponents { n: [1u8], e: [3u8] },
        d: [0xeeu8],
        p: [0xeeu8],
        q: [0xeeu8],
        dP: [0xeeu8],
        dQ: [0xeeu8],
        qInv: [0xeeu8],
    };
    let t_kpc = theirs::rsa::KeyPairComponents {
        public_key: theirs::rsa::PublicKeyComponents { n: [1u8], e: [3u8] },
        d: [0xeeu8],
        p: [0xeeu8],
        q: [0xeeu8],
        dP: [0xeeu8],
        dQ: [0xeeu8],
        qInv: [0xeeu8],
    };
    let shown = format!("{o_kpc:?}");
    assert_eq!(shown, format!("{t_kpc:?}"));
    assert!(!shown.contains("238"));

    // Leading zeros on private components accepted; invalid component matrix matches aws-lc-rs.
    let pad = |s: &[u8]| [&[0u8][..], s].concat();
    let flip = |s: &[u8]| {
        let mut v = s.to_vec();
        *v.last_mut().unwrap() ^= 1;
        v
    };
    let (o_pad, t_pad) = both!(
        |c| c::rsa::KeyPair::from_components(&c::rsa::KeyPairComponents {
            public_key: c::rsa::PublicKeyComponents { n, e },
            d: pad(d).as_slice(),
            p: pad(p).as_slice(),
            q: pad(q).as_slice(),
            dP: pad(dp).as_slice(),
            dQ: pad(dq).as_slice(),
            qInv: pad(qi).as_slice(),
        })
        .is_ok()
    );
    assert_eq!((o_pad, t_pad), (true, true));

    let bad_n = flip(n);
    let bad_d = flip(d);
    let bad_dp = flip(dp);
    let bad_dq = flip(dq);
    let e_34bit = [2u8, 0, 0, 0, 1];
    for (label, cn, ce, cd, cp, cq, cdp, cdq, cqi) in [
        ("modified n", bad_n.as_slice(), e, d, p, q, dp, dq, qi),
        ("swapped p/q", n, e, d, q, p, dp, dq, qi),
        ("modified d", n, e, bad_d.as_slice(), p, q, dp, dq, qi),
        ("modified dP", n, e, d, p, q, bad_dp.as_slice(), dq, qi),
        ("modified dQ", n, e, d, p, q, dp, bad_dq.as_slice(), qi),
        ("e=1", n, &[1][..], d, p, q, dp, dq, qi),
        ("even e", n, &[2][..], d, p, q, dp, dq, qi),
        ("e>33 bits", n, &e_34bit[..], d, p, q, dp, dq, qi),
        ("empty n", &[][..], e, d, p, q, dp, dq, qi),
        ("leading-zero n", &[0, 1][..], e, d, p, q, dp, dq, qi),
        ("empty e", n, &[][..], d, p, q, dp, dq, qi),
        ("leading-zero e", n, &[0, 3][..], d, p, q, dp, dq, qi),
    ] {
        let (o_ok, t_ok) = both!(|c| c::rsa::KeyPair::from_components(
            &c::rsa::KeyPairComponents {
                public_key: c::rsa::PublicKeyComponents { n: cn, e: ce },
                d: cd,
                p: cp,
                q: cq,
                dP: cdp,
                dQ: cdq,
                qInv: cqi,
            }
        )
        .is_ok());
        assert_eq!(o_ok, t_ok, "from_components {label}");
        assert!(!o_ok, "expected failure for {label}");
    }

    // RsaPublicKeyComponents validation consistency across to_parsed_public_key,
    // as_der<PublicKeyX509Der>, TryInto<PublicEncryptingKey>.
    let e_33bit = [1u8, 0, 0, 0, 1];
    let mut even_n = n.to_vec();
    *even_n.last_mut().unwrap() &= !1;
    let lead_zero_n = pad(n);
    for (label, cn, ce) in [
        ("valid", n, e),
        ("33-bit e", n, &e_33bit[..]),
        ("34-bit e", n, &e_34bit[..]),
        ("e=1", n, &[1][..]),
        ("even e", n, &[2][..]),
        ("even n", even_n.as_slice(), e),
        ("empty n", &[][..], e),
        ("leading-zero n", lead_zero_n.as_slice(), e),
        ("empty e", n, &[][..]),
        ("leading-zero e", n, &[0, 1, 0, 1][..]),
    ] {
        let (o_res, t_res) = both!(|c| {
            let comp = c::rsa::PublicKeyComponents {
                n: cn.to_vec(),
                e: ce.to_vec(),
            };
            let parsed = comp
                .to_parsed_public_key(&c::signature::RSA_PKCS1_2048_8192_SHA256)
                .is_ok();
            let der_ok =
                c::encoding::AsDer::<c::encoding::PublicKeyX509Der<'static>>::as_der(&comp).is_ok();
            let enc_ok = TryInto::<c::rsa::PublicEncryptingKey>::try_into(comp).is_ok();
            (parsed, der_ok, enc_ok)
        });
        assert_eq!(o_res, t_res, "PublicKeyComponents {label}");
    }

    // Components verify what the key signed, and nothing once they do not parse.
    for (label, cn, ce, expected) in [
        ("valid", n, e, true),
        ("another n", bad_n.as_slice(), e, false),
        ("even n", even_n.as_slice(), e, false),
        ("empty e", n, &[][..], false),
    ] {
        let verified = both!(|c| c::rsa::PublicKeyComponents { n: cn, e: ce }
            .verify(&c::signature::RSA_PKCS1_2048_8192_SHA256, b"msg", &sig)
            .is_ok());
        assert_eq!(verified, (expected, expected), "verify {label}");
    }

    // from_pkcs8 edge cases: p < q accepted, e=33 vs e=34, 1024-bit TooSmall.
    let q_above_p = rind::rsa::KeyPair::from_pkcs1(include_bytes!(
        "../../../rind/src/high/rsa/rsa2048-q-above-p.der"
    ))
    .unwrap()
    .to_pkcs8();
    let e33 = include_bytes!("../../../rind/src/high/rsa/rsa2048-e33.pkcs8.der");
    let e34 = include_bytes!("../../../rind/src/high/rsa/rsa2048-e34.pkcs8.der");
    for (label, doc) in [
        ("q > p", q_above_p.as_ref()),
        ("e=33 bits", e33.as_slice()),
        ("e=34 bits", e34.as_slice()),
    ] {
        assert_eq!(
            ours::rsa::KeyPair::from_pkcs8(doc).is_ok(),
            theirs::rsa::KeyPair::from_pkcs8(doc).is_ok(),
            "from_pkcs8 {label}"
        );
    }
}

#[test]
fn pqdsa_and_kem_api_parity() {
    use ours::encoding::AsDer as _;
    use ours::signature::KeyPair as _;
    use theirs::encoding::AsDer as _;
    use theirs::signature::KeyPair as _;

    assert_send_sync::<ours::signature::PqdsaKeyPair>();
    assert_send_sync::<ours::signature::PqdsaVerifier>();

    const CONST_ML_DSA_VER: &ours::signature::PqdsaVerificationAlgorithm =
        ours::signature::ML_DSA_65_SIGNING.verification_algorithm();
    assert_eq!(CONST_ML_DSA_VER, &ours::signature::ML_DSA_65);

    // PqdsaKeyPair::generate + seed roundtrip + to_pkcs8v1 ends with [0x80, 0x20] || seed,
    // algorithm(), clone-then-drop, as_der(), deprecated to_pkcs8(), zeroed seed, Debug,
    // PqdsaVerifier outliving dropped key/ParsedPublicKey, ParsedPublicKey::as_der().
    for (o_sign, t_sign, o_ver, t_ver) in [
        (
            &ours::signature::ML_DSA_44_SIGNING,
            &theirs::signature::ML_DSA_44_SIGNING,
            &ours::signature::ML_DSA_44,
            &theirs::signature::ML_DSA_44,
        ),
        (
            &ours::signature::ML_DSA_65_SIGNING,
            &theirs::signature::ML_DSA_65_SIGNING,
            &ours::signature::ML_DSA_65,
            &theirs::signature::ML_DSA_65,
        ),
        (
            &ours::signature::ML_DSA_87_SIGNING,
            &theirs::signature::ML_DSA_87_SIGNING,
            &ours::signature::ML_DSA_87,
            &theirs::signature::ML_DSA_87,
        ),
    ] {
        let generated = ours::signature::PqdsaKeyPair::generate(o_sign).unwrap();
        assert_eq!(generated.algorithm(), o_sign);
        let seed = generated.seed().unwrap();
        let p8 = generated.to_pkcs8v1().unwrap();
        assert!(p8.as_ref().ends_with(seed.as_ref()));
        let priv_der: ours::encoding::Pkcs8V1Der<'_> = generated.private_key().as_der().unwrap();
        assert_eq!(priv_der.as_ref(), p8.as_ref());
        #[allow(deprecated)]
        {
            assert_eq!(generated.to_pkcs8().unwrap().as_ref(), p8.as_ref());
        }
        let their_gen = theirs::signature::PqdsaKeyPair::from_pkcs8(t_sign, p8.as_ref()).unwrap();
        assert_eq!(
            generated.public_key().as_ref(),
            their_gen.public_key().as_ref()
        );

        // Zeroed seed works alike in both crates.
        let o_zero = ours::signature::PqdsaKeyPair::from_seed(o_sign, &[0u8; 32]).unwrap();
        let t_zero = theirs::signature::PqdsaKeyPair::from_seed(t_sign, &[0u8; 32]).unwrap();
        assert_eq!(o_zero.public_key().as_ref(), t_zero.public_key().as_ref());
        same_debug(&o_zero, &t_zero);
        same_debug(o_zero.public_key(), t_zero.public_key());
        same_debug(&o_zero.private_key(), &t_zero.private_key());

        // Clone survives drop; PqdsaVerifier survives dropped key & ParsedPublicKey.
        let verifier_from_kp = ours::signature::PqdsaVerifier::from(&o_zero);
        let cloned = o_zero.clone();
        drop(o_zero);
        let mut sig = vec![0u8; o_sign.signature_len()];
        let n = cloned.sign(b"mldsa msg", &mut sig).unwrap();
        verifier_from_kp.verify(b"mldsa msg", &sig[..n]).unwrap();

        let spki: ours::encoding::PublicKeyX509Der<'_> = cloned.public_key().as_der().unwrap();
        let o_parsed = ours::signature::ParsedPublicKey::new(o_ver, spki.as_ref()).unwrap();
        let t_parsed = theirs::signature::ParsedPublicKey::new(t_ver, spki.as_ref()).unwrap();
        let o_reencoded: ours::encoding::PublicKeyX509Der<'_> = o_parsed.as_der().unwrap();
        let t_reencoded: theirs::encoding::PublicKeyX509Der<'_> = t_parsed.as_der().unwrap();
        assert_eq!(o_reencoded.as_ref(), t_reencoded.as_ref());

        let verifier_from_x509 = ours::signature::PqdsaVerifier::new(&o_parsed).unwrap();
        drop(o_parsed);
        verifier_from_x509.verify(b"mldsa msg", &sig[..n]).unwrap();

        // Deprecated VerificationAlgorithm::verify (ring-sig-verify).
        #[cfg(feature = "ring-sig-verify")]
        #[allow(deprecated)]
        {
            ours::signature::VerificationAlgorithm::verify(
                o_ver,
                untrusted::Input::from(cloned.public_key().as_ref()),
                untrusted::Input::from(b"mldsa msg"),
                untrusted::Input::from(&sig[..n]),
            )
            .unwrap();
        }
    }

    // KEM: Debug match, Algorithm/AlgorithmId PartialEq & Debug,
    // DecapsulationKey::new -> encapsulation_key(), EncapsulationKey outlives DecapsulationKey.
    for (o_alg, t_alg) in [
        (&ours::kem::ML_KEM_512, &theirs::kem::ML_KEM_512),
        (&ours::kem::ML_KEM_768, &theirs::kem::ML_KEM_768),
        (&ours::kem::ML_KEM_1024, &theirs::kem::ML_KEM_1024),
    ] {
        assert_eq!(o_alg, o_alg);
        assert_eq!(o_alg.id(), o_alg.id());
        same_debug(&o_alg.id(), &t_alg.id());

        let o_dk = ours::kem::DecapsulationKey::generate(o_alg).unwrap();
        let t_dk = theirs::kem::DecapsulationKey::generate(t_alg).unwrap();
        same_debug(&o_dk, &t_dk);
        let o_ek = o_dk.encapsulation_key().unwrap();
        let t_ek = t_dk.encapsulation_key().unwrap();
        same_debug(&o_ek, &t_ek);

        // Reconstructed DecapsulationKey still provides encapsulation_key() (documented
        // rind-aws-lc-rs capability), and EncapsulationKey outlives DecapsulationKey.
        let saved = o_dk.key_bytes().unwrap();
        let expected_ek = o_ek.key_bytes().unwrap().as_ref().to_vec();
        let loaded = ours::kem::DecapsulationKey::new(o_alg, saved.as_ref()).unwrap();
        let loaded_ek = loaded.encapsulation_key().unwrap();
        assert_eq!(loaded_ek.key_bytes().unwrap().as_ref(), expected_ek);
        // A key of the right length but malformed: refused, as the README
        // records, where aws-lc-rs checks only the length.
        let zeroed = vec![0u8; saved.as_ref().len()];
        assert!(ours::kem::DecapsulationKey::new(o_alg, &zeroed).is_err());
        assert!(theirs::kem::DecapsulationKey::new(t_alg, &zeroed).is_ok());
        drop(loaded);
        let (ct, ss1) = loaded_ek.encapsulate().unwrap();
        let ss2 = o_dk.decapsulate(ct).unwrap();
        assert_eq!(ss1.as_ref(), ss2.as_ref());
    }
}
