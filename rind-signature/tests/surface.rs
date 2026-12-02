//! The impls upstream offers that the differential tests do not reach: the
//! key conversions, comparisons, and `Debug`, which prints no private key,
//! and DER signatures.

use signature::{Signer, Verifier};

/// Runs `body` on the curves whose `ecdsa` module offers DER signatures through
/// `Signer` and `Verifier` and `to_sec1_bytes`, which P-521's does not.
macro_rules! full_only {
    (full, $body:block) => {
        $body
    };
    (bare, $body:block) => {};
}

/// Runs `body` on P-521 only, whose `SigningKey::verifying_key` returns the key
/// by value where the other curves' returns a reference.
macro_rules! bare_only {
    (full, $body:block) => {};
    (bare, $body:block) => {
        $body
    };
}

macro_rules! ecdsa {
    ($test:ident, $module:ident, $len:expr, $der:ident) => {
        #[test]
        fn $test() {
            use rind_signature::$module::ecdsa::{SigningKey, VerifyingKey};
            let mut scalar = [0x21u8; $len];
            scalar[0] = 0;
            let key = SigningKey::try_from(scalar.as_slice()).unwrap();
            let again = SigningKey::from_bytes(&key.to_bytes()).unwrap();
            assert!(again == key);
            assert!(key.clone() == key);
            let public: &VerifyingKey = key.as_ref();
            assert_eq!(public, &VerifyingKey::from(&key));
            let encoded = public.to_encoded_point(false);
            assert_eq!(&VerifyingKey::try_from(encoded.as_bytes()).unwrap(), public);
            assert_eq!(&VerifyingKey::from_encoded_point(&encoded).unwrap(), public);
            // Compressed, the point loads as the same key.
            let compressed = public.to_encoded_point(true);
            assert_eq!(compressed.len(), 1 + $len);
            assert_eq!(
                &VerifyingKey::from_encoded_point(&compressed).unwrap(),
                public
            );
            full_only!($der, {
                assert_eq!(public, key.verifying_key());
                assert_eq!(public.to_sec1_bytes().as_ref(), encoded.as_bytes());
            });
            bare_only!($der, {
                assert_eq!(*public, key.verifying_key());
            });
            assert!(format!("{public:?}").starts_with("VerifyingKey("));
            let debug = format!("{key:?}");
            assert!(debug.starts_with("SigningKey { verifying_key: VerifyingKey("));
            assert!(debug.ends_with(".. }"));

            full_only!($der, {
                use rind_signature::$module::ecdsa::DerSignature;
                let der: DerSignature = key.try_sign(b"message").unwrap();
                public.verify(b"message", &der).unwrap();
                assert!(public.verify(b"messages", &der).is_err());
            });
        }
    };
}

ecdsa!(ecdsa_p256, p256, 32, full);
ecdsa!(ecdsa_p384, p384, 48, full);
ecdsa!(ecdsa_p521, p521, 66, bare);

#[test]
fn ed25519() {
    use rand_core::OsRng;
    use rind_signature::ed25519::{SigningKey, VerifyingKey};

    let seed = [0x44u8; 32];
    let key = SigningKey::from(seed);
    assert!(SigningKey::from(&seed) == key);
    let generated = SigningKey::generate(&mut OsRng);
    assert!(generated != key);

    let public = key.verifying_key();
    assert_eq!(
        VerifyingKey::try_from(AsRef::<[u8]>::as_ref(&public)).unwrap(),
        public
    );
    assert!(public != generated.verifying_key());
    // A point that is not on the curve is refused.
    assert!(VerifyingKey::try_from([0xffu8; 32].as_slice()).is_err());
    assert!(format!("{public:?}").starts_with("VerifyingKey("));
    let debug = format!("{key:?}");
    assert!(debug.starts_with("SigningKey { verifying_key: VerifyingKey("));
    assert!(debug.ends_with(".. }"));
}

#[test]
fn rsa() {
    use rind_signature::rsa::{pkcs1v15, pss};
    use rsa::pkcs8::DecodePrivateKey;
    type Hash = rind_digest::sha2::Sha256;

    let key = rsa::RsaPrivateKey::from_pkcs8_der(include_bytes!("data/rsa2048.pkcs8.der")).unwrap();
    let public = rsa::RsaPublicKey::from(&key);
    let verifier = pkcs1v15::VerifyingKey::<Hash>::try_new(public.clone()).unwrap();
    assert_eq!(format!("{verifier:?}"), "VerifyingKey { .. }");
    assert_eq!(format!("{:?}", verifier.clone()), "VerifyingKey { .. }");
    let verifier = pss::VerifyingKey::<Hash>::try_new(public).unwrap();
    assert_eq!(format!("{verifier:?}"), "VerifyingKey { .. }");
}
