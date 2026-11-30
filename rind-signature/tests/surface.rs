//! The impls upstream offers that the differential tests do not reach: the
//! key conversions, comparisons, and `Debug`, which prints no private key,
//! and DER signatures.

use signature::{Signer, Verifier};

macro_rules! ecdsa {
    ($test:ident, $module:ident, $len:expr) => {
        #[test]
        fn $test() {
            use rind_signature::$module::ecdsa::{DerSignature, SigningKey, VerifyingKey};
            let mut scalar = [0x21u8; $len];
            scalar[0] = 0;
            let key = SigningKey::try_from(scalar.as_slice()).unwrap();
            let again = SigningKey::from_bytes(&key.to_bytes()).unwrap();
            assert!(again == key);
            assert!(key.clone() == key);
            let public: &VerifyingKey = key.as_ref();
            assert_eq!(public, key.verifying_key());
            let encoded = public.to_sec1_bytes();
            assert_eq!(&VerifyingKey::try_from(&encoded[..]).unwrap(), public);
            assert!(format!("{public:?}").starts_with("VerifyingKey("));
            let debug = format!("{key:?}");
            assert!(debug.starts_with("SigningKey { verifying_key: VerifyingKey("));
            assert!(debug.ends_with(".. }"));

            let der: DerSignature = key.try_sign(b"message").unwrap();
            public.verify(b"message", &der).unwrap();
            assert!(public.verify(b"messages", &der).is_err());
        }
    };
}

ecdsa!(ecdsa_p256, p256, 32);
ecdsa!(ecdsa_p384, p384, 48);
ecdsa!(ecdsa_p521, p521, 66);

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
    let signer = pkcs1v15::SigningKey::<Hash>::try_new(key.clone()).unwrap();
    let verifier = signer.verifying_key().clone();
    verifier.verify(b"clone", &signer.sign(b"clone")).unwrap();
    assert_eq!(format!("{verifier:?}"), "VerifyingKey { .. }");
    assert_eq!(format!("{signer:?}"), "SigningKey { .. }");

    let signer = pss::SigningKey::<Hash>::try_new(key).unwrap();
    let verifier = signer.verifying_key().clone();
    verifier.verify(b"clone", &signer.sign(b"clone")).unwrap();
    assert_eq!(format!("{verifier:?}"), "VerifyingKey { .. }");
    assert_eq!(format!("{signer:?}"), "SigningKey { .. }");
}
