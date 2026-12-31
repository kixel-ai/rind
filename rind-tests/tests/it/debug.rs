//! Debug output shows no key, secret, or plaintext, whatever else it shows.

use rind::Error;
use rind_test_support::{assert_hides, assert_redacted};

#[test]
fn aead() {
    use rind::aead::gcm::{self, AesGcmAlgorithm, Iv, TagLength};
    use rind::aead::quic::{HeaderProtectionKey, QuicAlgorithm};
    use rind::aead::*;

    fn bytes<A: Algorithm<KeyBytes: for<'a> TryFrom<&'a [u8]>>>(byte: u8) -> A::KeyBytes {
        let bytes = [byte; 32];
        A::KeyBytes::try_from(&bytes[..A::KEY_LEN]).ok().unwrap()
    }
    fn check<A: Algorithm<KeyBytes: for<'a> TryFrom<&'a [u8]>>>() {
        let key = |byte| Key::<A>::new(&bytes::<A>(byte));
        assert_redacted(key);
        assert_redacted(|byte| {
            let key = key(byte);
            let nonce = Nonce::assume_unique_for_key([byte; 12]);
            let mut sealer = Sealer::new(&key, nonce, &[&[byte]]).unwrap();
            sealer.update(&mut [byte; 3]).unwrap();
            format!("{sealer:?}")
        });
        assert_redacted(|byte| {
            let nonce = Nonce::assume_unique_for_key([byte; 12]);
            let key = key(byte);
            let sealer = Sealer::new(&key, nonce, &[]).unwrap();
            format!("{:?}", sealer.finish())
        });
    }
    check::<Aes128Gcm>();
    check::<Aes192Gcm>();
    check::<Aes256Gcm>();
    check::<ChaCha20Poly1305>();
    assert_redacted(|byte| Nonce::assume_unique_for_key([byte; 12]));
    assert_redacted(|byte| NonceCounter::new(&[byte; 12]));
    assert_redacted(|byte| RandomizedNonceKey::new(&[byte; 32]));

    assert_redacted(|byte| format!("{:?}", Iv::assume_unique_for_key(&[byte; 12]).unwrap()));
    fn check_gcm<A: AesGcmAlgorithm<KeyBytes: for<'a> TryFrom<&'a [u8]>>>() {
        let key = |byte| gcm::Key::<A>::new(&bytes::<A>(byte), TagLength::Full);
        assert_redacted(key);
        assert_redacted(|byte| {
            let iv = [byte; 12];
            let iv = Iv::assume_unique_for_key(&iv).unwrap();
            key(byte)
                .seal_in_place_separate_tag(iv, &[], &mut [])
                .unwrap()
        });
    }
    check_gcm::<Aes128Gcm>();
    check_gcm::<Aes192Gcm>();
    check_gcm::<Aes256Gcm>();

    fn check_quic<A: QuicAlgorithm<KeyBytes: for<'a> TryFrom<&'a [u8]>>>() {
        assert_redacted(|byte| HeaderProtectionKey::<A>::new(&bytes::<A>(byte)));
    }
    check_quic::<Aes128Gcm>();
    check_quic::<Aes256Gcm>();
    check_quic::<ChaCha20Poly1305>();
}

#[test]
fn cipher() {
    use rind::cipher::{Aes, Aes128, Aes256, AesCtr, ChaCha20};
    use rind::key_wrap::{AesKek, Kw};

    assert_redacted(|byte| Aes::<Aes128>::new(&[byte; 16]));
    assert_redacted(|byte| AesCtr::<Aes128, 128>::new(&[byte; 16]));
    assert_redacted(|byte| AesKek::<Aes128, Kw>::new(&[byte; 16]));
    assert_redacted(|byte| Aes::<Aes256>::new(&[byte; 32]));
    assert_redacted(|byte| AesCtr::<Aes256, 128>::new(&[byte; 32]));
    assert_redacted(|byte| AesKek::<Aes256, Kw>::new(&[byte; 32]));
    assert_redacted(|byte| ChaCha20::new(&[byte; 32]));
}

#[test]
fn hmac() {
    use rind::{digest, hkdf, hmac, pbkdf2};

    let key = |byte| hmac::Key::new(&hmac::HMAC_SHA384, &[byte; 32]);
    let context = |byte| {
        let mut context = hmac::Context::with_key(&key(byte));
        context.update(&[byte; 3]);
        context
    };
    assert_redacted(key);
    assert_redacted(context);
    assert_redacted(|byte| context(byte).sign());

    // The message a digest context holds may be secret.
    assert_redacted(|byte| {
        let mut context = digest::Context::new(&digest::SHA512_256);
        context.update(&[byte; 3]);
        context
    });

    let salt = |byte| hkdf::Salt::new(&hkdf::HKDF_SHA256, &[byte; 32]);
    assert_redacted(salt);
    assert_redacted(|byte| salt(byte).extract(&[byte; 32]));
    assert_redacted(|byte| pbkdf2::Secret::new(&pbkdf2::PBKDF2_HMAC_SHA512, &[byte; 8]));
}

#[test]
fn kem() {
    use rind::kem::{Algorithm, DecapsulationKey, MlKem512, MlKem768, MlKem1024, XWing};

    fn check<A: Algorithm>() {
        assert_redacted(|_| {
            let key = DecapsulationKey::<A>::generate().unwrap();
            let (_, secret) = key.public_key().encapsulate().unwrap();
            format!("{key:?} {:?} {secret:?}", key.to_seed().unwrap())
        });
    }
    check::<MlKem512>();
    check::<MlKem768>();
    check::<MlKem1024>();
    check::<XWing>();
    assert_redacted(|byte| {
        DecapsulationKey::<MlKem768>::from_seed(&[byte; 64])
            .unwrap()
            .to_bytes()
    });
}

#[test]
fn rsa() {
    use rind::rsa::{DecryptingKey, KeyPair, KeyPairComponents, OAEP_SHA256, PublicKeyComponents};

    let der = include_bytes!("../../../rind/src/high/rsa/rsa2048.der");
    // The PKCS#1 encoding is private from d, past the modulus and exponent.
    let secret = &der[277..];
    let key = DecryptingKey::from_pkcs1(&OAEP_SHA256, der).unwrap();
    assert_hides(&key, secret);
    assert_hides(&KeyPair::from_pkcs1(der).unwrap(), secret);
    let message = b"a message to hide";
    let ciphertext = key
        .public_key()
        .encrypt(message, rind::rsa::OaepLabel::EMPTY)
        .unwrap();
    assert_hides(
        &key.decrypt(ciphertext.as_ref(), rind::rsa::OaepLabel::EMPTY)
            .unwrap(),
        message,
    );
    assert_redacted(|byte| {
        let private = [byte; 1];
        let public_key = PublicKeyComponents {
            n: &[1u8][..],
            e: &[3],
        };
        format!(
            "{:?}",
            KeyPairComponents {
                public_key,
                d: &private,
                p: &private,
                q: &private,
                dp: &private,
                dq: &private,
                qi: &private,
            }
        )
    });
}

#[test]
fn signature() {
    use rind::{digest, ecdsa, ed25519, ml_dsa};

    assert_redacted(|_| {
        let pair = ecdsa::KeyPair::generate(&ecdsa::sign::P256_SHA256_ASN1).unwrap();
        assert_hides(&pair, pair.to_scalar().as_ref());
        let (pkcs8, sec1) = (pair.to_pkcs8(), pair.to_sec1());
        // Miri's 32-bit run signs and verifies with ECDSA only here.
        let signature = pair.sign(b"").unwrap();
        pair.public_key().verify(b"", signature.as_ref()).unwrap();
        format!("{pkcs8:?} {sec1:?} {:?}", pair.to_scalar())
    });

    let seed: [u8; 32] = core::array::from_fn(|i| i as u8 + 0x80);
    let pair = ed25519::KeyPair::from_seed(&seed).unwrap();
    assert_hides(&pair, &seed);
    // The scalar and prefix the seed expands to.
    assert_hides(&pair, digest::digest(&digest::SHA512, &seed).as_ref());
    assert_redacted(|_| ed25519::KeyPair::generate().unwrap().to_seed());

    assert_redacted(|_| {
        let pair = ml_dsa::KeyPair::<ml_dsa::MlDsa65>::generate().unwrap();
        let (seed, pkcs8) = (pair.to_seed().unwrap(), pair.to_pkcs8());
        format!("{pair:?} {seed:?} {pkcs8:?}")
    });
}

#[test]
fn agreement() {
    use rind::agreement::{ECDH_P256, PrivateKey};

    assert_redacted(|_| {
        let key = PrivateKey::generate(&ECDH_P256).unwrap();
        let secret = key.agree(key.public_key().as_ref()).unwrap();
        format!("{key:?} {:?} {secret:?}", key.to_scalar())
    });
}

#[test]
fn agreement_algorithms_differ() {
    use rind::agreement::{ECDH_P256, ECDH_P384, ECDH_P521, X25519};
    let algorithms = [&X25519, &ECDH_P256, &ECDH_P384, &ECDH_P521];
    for (i, a) in algorithms.iter().enumerate() {
        for (j, b) in algorithms.iter().enumerate() {
            assert_eq!(a == b, i == j, "{a:?} {b:?}");
        }
    }
}

#[test]
fn refuses_keys_unfit_for_their_use() {
    use rind::agreement::{ECDH_P256, PrivateKey, PublicKey, X25519};
    use rind::hpke::{self, DHKEM_P256_HKDF_SHA256};
    use rind_test_support::vectors::der;

    // ECPrivateKey version 1 with a correctly sized, zero scalar.
    let sec1 = der(0x30, &[&[2, 1, 1][..], &der(4, &[0; 32])].concat());
    assert!(matches!(
        PrivateKey::from_sec1(&ECDH_P256, &sec1),
        Err(Error::KeyRejected(_))
    ));

    // A valid hybrid point for ECDH is not an RFC 9180 public key.
    let key = PrivateKey::generate(&ECDH_P256).unwrap();
    let mut hybrid = key.public_key().as_ref().to_vec();
    hybrid[0] = 0x06 | (hybrid[64] & 1);
    PublicKey::new(&ECDH_P256, &hybrid).unwrap();
    assert!(matches!(
        hpke::PublicKey::new(&DHKEM_P256_HKDF_SHA256, &hybrid),
        Err(Error::KeyRejected(_))
    ));

    // An X25519 key cannot sign.
    let key = PrivateKey::generate(&X25519).unwrap();
    assert!(matches!(
        rind::KeyPair::from_pkcs8(key.to_pkcs8().as_ref()),
        Err(Error::KeyRejected(_))
    ));
}
