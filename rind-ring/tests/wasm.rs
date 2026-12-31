// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Self-contained smoke and vector tests for `rind-ring` on
//! `wasm32-unknown-unknown` (with JavaScript randomness via
//! `wasm32_unknown_unknown_js`), `wasm32-wasip2`, and native targets.

use core::num::NonZeroU32;

use rind_ring::aead::BoundKey as _;
use rind_ring::rand::SecureRandom as _;
use rind_ring::signature::KeyPair as _;
use rind_ring::{aead, agreement, digest, error, hkdf, hmac, pbkdf2, rand, signature};
#[cfg(all(target_arch = "wasm32", target_os = "unknown"))]
use wasm_bindgen_test::wasm_bindgen_test as test;

struct Counter(u64);

impl aead::NonceSequence for Counter {
    fn advance(&mut self) -> Result<aead::Nonce, error::Unspecified> {
        self.0 += 1;
        let mut nonce = [0u8; aead::NONCE_LEN];
        nonce[4..].copy_from_slice(&self.0.to_be_bytes());
        Ok(aead::Nonce::assume_unique_for_key(nonce))
    }
}

struct OutputLen(usize);

impl hkdf::KeyType for OutputLen {
    fn len(&self) -> usize {
        self.0
    }
}

#[test]
fn system_random() {
    let rng = rand::SystemRandom::new();
    let mut a = [0u8; 32];
    let mut b = [0u8; 32];
    rng.fill(&mut a).unwrap();
    rng.fill(&mut b).unwrap();
    assert_ne!(a, [0u8; 32]);
    assert_ne!(b, [0u8; 32]);
    assert_ne!(a, b);

    let c: [u8; 32] = rand::generate(&rng).unwrap().expose();
    assert_ne!(c, [0u8; 32]);
    assert_ne!(c, a);
    rng.fill(&mut []).unwrap();

    // Web Crypto's `getRandomValues` caps one call at 65,536 bytes; check
    // lengths around and above that boundary.
    for len in [65_535, 65_536, 65_537, 131_072] {
        let mut buf = vec![0u8; len];
        rng.fill(&mut buf).unwrap();
        assert!(buf.iter().any(|&byte| byte != 0), "all zeros for len {len}");
    }
}

#[test]
fn aead_and_quic() {
    let rng = rand::SystemRandom::new();

    // NIST SP 800-38D AES-128-GCM empty-input KAT.
    let key =
        aead::LessSafeKey::new(aead::UnboundKey::new(&aead::AES_128_GCM, &[0u8; 16]).unwrap());
    let mut buf = Vec::new();
    key.seal_in_place_append_tag(
        aead::Nonce::assume_unique_for_key([0u8; 12]),
        aead::Aad::empty(),
        &mut buf,
    )
    .unwrap();
    assert_eq!(
        buf,
        hex::decode("58e2fccefa7e3061367f1d57a4e7455a").unwrap()
    );

    for alg in [
        &aead::AES_128_GCM,
        &aead::AES_256_GCM,
        &aead::CHACHA20_POLY1305,
    ] {
        let mut raw_key = vec![0u8; alg.key_len()];
        rng.fill(&mut raw_key).unwrap();

        let mut sealing =
            aead::SealingKey::new(aead::UnboundKey::new(alg, &raw_key).unwrap(), Counter(0));
        let mut opening =
            aead::OpeningKey::new(aead::UnboundKey::new(alg, &raw_key).unwrap(), Counter(0));

        let plaintext = b"browser wasm aead round-trip";
        let aad = aead::Aad::from(b"associated data");
        let mut in_out = plaintext.to_vec();
        sealing.seal_in_place_append_tag(aad, &mut in_out).unwrap();
        assert_eq!(in_out.len(), plaintext.len() + alg.tag_len());

        let opened = opening.open_in_place(aad, &mut in_out).unwrap();
        assert_eq!(opened, plaintext);

        // Separate tag and tampered ciphertext refusal.
        let less_safe = aead::LessSafeKey::new(aead::UnboundKey::new(alg, &raw_key).unwrap());
        let mut ct = plaintext.to_vec();
        let tag = less_safe
            .seal_in_place_separate_tag(aead::Nonce::assume_unique_for_key([9u8; 12]), aad, &mut ct)
            .unwrap();
        let mut combined = [b"prefix".as_slice(), &ct, tag.as_ref()].concat();
        let opened = less_safe
            .open_within(
                aead::Nonce::assume_unique_for_key([9u8; 12]),
                aad,
                &mut combined,
                6..,
            )
            .unwrap();
        assert_eq!(opened, plaintext);

        ct[0] ^= 1;
        let mut tampered = [ct.as_slice(), tag.as_ref()].concat();
        assert!(
            less_safe
                .open_in_place(
                    aead::Nonce::assume_unique_for_key([9u8; 12]),
                    aad,
                    &mut tampered,
                )
                .is_err()
        );
    }

    // RFC 9001, appendices A.2 and A.5.
    for (alg, key, sample, mask) in [
        (
            &aead::quic::AES_128,
            "9f50449e04a0e810283a1e9933adedd2",
            "d1b1c98dd7689fb8ec11d242b123dc9b",
            "437b9aec36",
        ),
        (
            &aead::quic::CHACHA20,
            "25a282b9e82f06f21f488917a4fc8f1b73573685608597d0efcb076b0ab7a7a4",
            "5e5cd55c41f69080575d7999c25a5bfb",
            "aefefe7d03",
        ),
    ] {
        let key = aead::quic::HeaderProtectionKey::new(alg, &hex::decode(key).unwrap()).unwrap();
        let actual = key.new_mask(&hex::decode(sample).unwrap()).unwrap();
        assert_eq!(hex::encode(actual), mask);
    }

    for alg in [
        &aead::quic::AES_128,
        &aead::quic::AES_256,
        &aead::quic::CHACHA20,
    ] {
        let mut raw_key = vec![0u8; alg.key_len()];
        rng.fill(&mut raw_key).unwrap();
        let hp = aead::quic::HeaderProtectionKey::new(alg, &raw_key).unwrap();
        let mask = hp.new_mask(&[0x5a; 16]).unwrap();
        assert_eq!(mask.len(), 5);
        assert!(hp.new_mask(&[0x5a; 15]).is_err());
    }
}

#[test]
fn digests() {
    let cases = [
        (
            &digest::SHA1_FOR_LEGACY_USE_ONLY,
            "a9993e364706816aba3e25717850c26c9cd0d89d",
        ),
        (
            &digest::SHA256,
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
        ),
        (
            &digest::SHA384,
            "cb00753f45a35e8bb5a03d699ac65007272c32ab0eded1631a8b605a43ff5bed8086072ba1e7cc2358baeca134c825a7",
        ),
        (
            &digest::SHA512,
            "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f",
        ),
        (
            &digest::SHA512_256,
            "53048e2681941ef99b2e29b76b4c7dabe4c2d0c634fc6d46e0e2f13107e7af23",
        ),
    ];
    for (alg, expected_hex) in cases {
        let expected = hex::decode(expected_hex).unwrap();
        assert_eq!(digest::digest(alg, b"abc").as_ref(), expected.as_slice());

        let mut ctx = digest::Context::new(alg);
        ctx.update(b"a");
        let mut cloned = ctx.clone();
        ctx.update(b"bc");
        assert_eq!(ctx.finish().as_ref(), expected.as_slice());
        cloned.update(b"b");
        cloned.update(b"c");
        assert_eq!(cloned.finish().as_ref(), expected.as_slice());
    }
}

#[test]
fn hmac_hkdf_and_pbkdf2() {
    let rng = rand::SystemRandom::new();

    // RFC 4231 test case 2 for HMAC-SHA256.
    let key = hmac::Key::new(hmac::HMAC_SHA256, b"Jefe");
    let tag = hmac::sign(&key, b"what do ya want for nothing?");
    assert_eq!(
        tag.as_ref(),
        hex::decode("5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843")
            .unwrap()
            .as_slice()
    );
    hmac::verify(&key, b"what do ya want for nothing?", tag.as_ref()).unwrap();

    for alg in [
        hmac::HMAC_SHA1_FOR_LEGACY_USE_ONLY,
        hmac::HMAC_SHA256,
        hmac::HMAC_SHA384,
        hmac::HMAC_SHA512,
    ] {
        let key = hmac::Key::generate(alg, &rng).unwrap();
        let mut ctx = hmac::Context::with_key(&key);
        ctx.update(b"hello ");
        ctx.update(b"wasm");
        let tag = ctx.sign();
        hmac::verify(&key, b"hello wasm", tag.as_ref()).unwrap();
        assert!(hmac::verify(&key, b"hello other", tag.as_ref()).is_err());
    }

    // RFC 5869 test case 1 for HKDF-SHA256.
    let salt = hkdf::Salt::new(
        hkdf::HKDF_SHA256,
        &hex::decode("000102030405060708090a0b0c").unwrap(),
    );
    let prk = salt.extract(&[0x0b; 22]);
    let info = hex::decode("f0f1f2f3f4f5f6f7f8f9").unwrap();
    let mut okm = [0u8; 42];
    prk.expand(&[&info], OutputLen(42))
        .unwrap()
        .fill(&mut okm)
        .unwrap();
    assert_eq!(
        okm.as_slice(),
        hex::decode(
            "3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf34007208d5b887185865"
        )
        .unwrap()
        .as_slice()
    );
    for alg in [
        hkdf::HKDF_SHA1_FOR_LEGACY_USE_ONLY,
        hkdf::HKDF_SHA256,
        hkdf::HKDF_SHA384,
        hkdf::HKDF_SHA512,
    ] {
        let prk = hkdf::Salt::new(alg, b"salt").extract(b"ikm");
        let key = aead::UnboundKey::from(prk.expand(&[b"info"], &aead::AES_128_GCM).unwrap());
        assert_eq!(key.algorithm(), &aead::AES_128_GCM);
    }

    // RFC 6070 / RFC 7914 PBKDF2 KATs and verification.
    let iterations = NonZeroU32::new(1).unwrap();
    let mut dk1 = [0u8; 20];
    pbkdf2::derive(
        pbkdf2::PBKDF2_HMAC_SHA1,
        iterations,
        b"salt",
        b"password",
        &mut dk1,
    );
    assert_eq!(
        dk1.as_slice(),
        hex::decode("0c60c80f961f0e71f3a9b524af6012062fe037a6")
            .unwrap()
            .as_slice()
    );
    pbkdf2::verify(
        pbkdf2::PBKDF2_HMAC_SHA1,
        iterations,
        b"salt",
        b"password",
        &dk1,
    )
    .unwrap();

    let mut dk256 = [0u8; 32];
    pbkdf2::derive(
        pbkdf2::PBKDF2_HMAC_SHA256,
        iterations,
        b"salt",
        b"password",
        &mut dk256,
    );
    assert_eq!(
        dk256.as_slice(),
        hex::decode("120fb6cffcf8b32c43e7225256c4f837a86548c92ccc35480805987cb70be17b")
            .unwrap()
            .as_slice()
    );
    pbkdf2::verify(
        pbkdf2::PBKDF2_HMAC_SHA256,
        iterations,
        b"salt",
        b"password",
        &dk256,
    )
    .unwrap();
    assert!(
        pbkdf2::verify(
            pbkdf2::PBKDF2_HMAC_SHA256,
            iterations,
            b"salt",
            b"wrong",
            &dk256,
        )
        .is_err()
    );

    for alg in [pbkdf2::PBKDF2_HMAC_SHA384, pbkdf2::PBKDF2_HMAC_SHA512] {
        let mut out = [0u8; 32];
        pbkdf2::derive(alg, iterations, b"salt", b"pw", &mut out);
        pbkdf2::verify(alg, iterations, b"salt", b"pw", &out).unwrap();
    }

    #[allow(deprecated)]
    {
        rind_ring::constant_time::verify_slices_are_equal(b"abc", b"abc").unwrap();
        assert!(rind_ring::constant_time::verify_slices_are_equal(b"abc", b"abd").is_err());
    }
}

#[test]
fn agreement_round_trips() {
    let rng = rand::SystemRandom::new();
    for alg in [
        &agreement::X25519,
        &agreement::ECDH_P256,
        &agreement::ECDH_P384,
    ] {
        let a_priv = agreement::EphemeralPrivateKey::generate(alg, &rng).unwrap();
        let a_pub = a_priv.compute_public_key().unwrap();
        let b_priv = agreement::EphemeralPrivateKey::generate(alg, &rng).unwrap();
        let b_pub = b_priv.compute_public_key().unwrap();

        let secret_a = agreement::agree_ephemeral(
            a_priv,
            &agreement::UnparsedPublicKey::new(alg, b_pub.as_ref()),
            |s| s.to_vec(),
        )
        .unwrap();
        let secret_b = agreement::agree_ephemeral(
            b_priv,
            &agreement::UnparsedPublicKey::new(alg, a_pub.as_ref()),
            |s| s.to_vec(),
        )
        .unwrap();
        assert_eq!(secret_a, secret_b);

        let bad_priv = agreement::EphemeralPrivateKey::generate(alg, &rng).unwrap();
        assert!(
            agreement::agree_ephemeral(
                bad_priv,
                &agreement::UnparsedPublicKey::new(alg, [0u8; 3]),
                |s| s.to_vec(),
            )
            .is_err()
        );
    }
}

#[test]
fn signatures() {
    let rng = rand::SystemRandom::new();
    let msg = b"browser wasm signature message";

    // Ed25519 RFC 8032 test vector 1 (empty message) + fresh keygen.
    let seed =
        hex::decode("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60").unwrap();
    let kp = signature::Ed25519KeyPair::from_seed_unchecked(&seed).unwrap();
    assert_eq!(
        kp.public_key().as_ref(),
        hex::decode("d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a")
            .unwrap()
            .as_slice()
    );
    assert_eq!(
        kp.sign(b"").as_ref(),
        hex::decode(
            "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155\
             5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"
        )
        .unwrap()
        .as_slice()
    );

    let pkcs8 = signature::Ed25519KeyPair::generate_pkcs8(&rng).unwrap();
    let kp = signature::Ed25519KeyPair::from_pkcs8(pkcs8.as_ref()).unwrap();
    let sig = kp.sign(msg);
    let peer = signature::UnparsedPublicKey::new(&signature::ED25519, kp.public_key().as_ref());
    peer.verify(msg, sig.as_ref()).unwrap();
    assert!(peer.verify(b"wrong", sig.as_ref()).is_err());

    // ECDSA P-256 and P-384 (ASN.1 and fixed formats).
    for (sign_alg, verify_alg) in [
        (
            &signature::ECDSA_P256_SHA256_ASN1_SIGNING,
            &signature::ECDSA_P256_SHA256_ASN1,
        ),
        (
            &signature::ECDSA_P256_SHA256_FIXED_SIGNING,
            &signature::ECDSA_P256_SHA256_FIXED,
        ),
        (
            &signature::ECDSA_P384_SHA384_ASN1_SIGNING,
            &signature::ECDSA_P384_SHA384_ASN1,
        ),
        (
            &signature::ECDSA_P384_SHA384_FIXED_SIGNING,
            &signature::ECDSA_P384_SHA384_FIXED,
        ),
    ] {
        let pkcs8 = signature::EcdsaKeyPair::generate_pkcs8(sign_alg, &rng).unwrap();
        let kp = signature::EcdsaKeyPair::from_pkcs8(sign_alg, pkcs8.as_ref(), &rng).unwrap();
        let sig = kp.sign(&rng, msg).unwrap();
        let peer = signature::UnparsedPublicKey::new(verify_alg, kp.public_key().as_ref());
        peer.verify(msg, sig.as_ref()).unwrap();
        assert!(peer.verify(b"wrong", sig.as_ref()).is_err());
    }

    // RSA PKCS#1 v1.5 and PSS signing and verification with compiled-in key.
    #[cfg(feature = "alloc")]
    {
        let pkcs8 = include_bytes!("../../rind/src/high/rsa/rsa2048.pkcs8.der");
        let kp = signature::RsaKeyPair::from_pkcs8(pkcs8).unwrap();
        let mut sig = vec![0u8; kp.public().modulus_len()];
        kp.sign(&signature::RSA_PKCS1_SHA256, &rng, msg, &mut sig)
            .unwrap();
        let peer = signature::UnparsedPublicKey::new(
            &signature::RSA_PKCS1_2048_8192_SHA256,
            kp.public().as_ref(),
        );
        peer.verify(msg, &sig).unwrap();
        assert!(peer.verify(b"wrong", &sig).is_err());

        kp.sign(&signature::RSA_PSS_SHA256, &rng, msg, &mut sig)
            .unwrap();
        let peer = signature::UnparsedPublicKey::new(
            &signature::RSA_PSS_2048_8192_SHA256,
            kp.public().as_ref(),
        );
        peer.verify(msg, &sig).unwrap();
        assert!(peer.verify(b"wrong", &sig).is_err());
    }
}
