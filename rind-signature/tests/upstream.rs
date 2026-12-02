//! RustCrypto's documented examples for `p256` and `ed25519_dalek`,
//! with only the crate in each path swapped for its rind-signature module, so
//! code written against those crates builds here unchanged; each signature is
//! checked by the crate's own verifier too.

use rand_core::OsRng;

#[test]
fn p256_example() -> Result<(), Box<dyn core::error::Error>> {
    use rind_signature::p256::ecdsa::{
        Signature, SigningKey, VerifyingKey,
        signature::{Signer, Verifier},
    };

    // `p256` 0.13's own example, with only the crate in each path swapped.
    let signing_key = SigningKey::random(&mut OsRng);
    let message = b"ECDSA proves knowledge of a secret number in the context of a single message";
    let signature: Signature = signing_key.sign(message);
    let verifying_key = VerifyingKey::from(&signing_key);
    verifying_key.verify(message, &signature)?;

    // RustCrypto's key from the same scalar verifies it too.
    let theirs = p256::ecdsa::SigningKey::from_slice(&signing_key.to_bytes())?;
    assert_eq!(
        verifying_key.to_encoded_point(false).as_bytes(),
        p256::ecdsa::VerifyingKey::from(&theirs)
            .to_encoded_point(false)
            .as_bytes()
    );
    p256::ecdsa::VerifyingKey::from(&theirs).verify(message, &signature)?;

    // The crate's own error, re-exported as `p256::ecdsa::Error`.
    let _: rind_signature::p256::ecdsa::Error = signature::Error::new();
    Ok(())
}

#[test]
fn ed25519_dalek_example() -> Result<(), Box<dyn core::error::Error>> {
    use rind_signature::ed25519::{Signature, Signer, SigningKey, Verifier};

    let mut csprng = OsRng;
    let signing_key: SigningKey = SigningKey::generate(&mut csprng);
    let message: &[u8] = b"This is a test of the tsunami alert system.";
    let signature: Signature = signing_key.sign(message);
    assert!(signing_key.verify(message, &signature).is_ok());

    // The same key in RustCrypto's crate, through its byte forms.
    let theirs = ed25519_dalek::SigningKey::from_keypair_bytes(&signing_key.to_keypair_bytes())?;
    assert_eq!(theirs.to_bytes(), signing_key.to_bytes());
    assert_eq!(theirs.sign(message), signature);
    let back = SigningKey::from_keypair_bytes(&theirs.to_keypair_bytes())?;
    assert!(back == signing_key);

    // A public key that is not the seed's is refused, as RustCrypto refuses it.
    let mut mismatched = signing_key.to_keypair_bytes();
    mismatched[63] ^= 1;
    assert!(SigningKey::from_keypair_bytes(&mismatched).is_err());
    assert!(ed25519_dalek::SigningKey::from_keypair_bytes(&mismatched).is_err());
    Ok(())
}

/// `rsa`'s own keys take rind-digest's hashes, which carry the OIDs it needs.
#[test]
fn rsa_signs_with_rind_digest() {
    use rsa::pkcs8::DecodePrivateKey;
    use rsa::signature::{SignatureEncoding, Signer};

    let key = rsa::RsaPrivateKey::from_pkcs8_der(include_bytes!("data/rsa2048.pkcs8.der")).unwrap();
    let ours = rsa::pkcs1v15::SigningKey::<rind_digest::sha2::Sha256>::new(key.clone());
    let theirs = rsa::pkcs1v15::SigningKey::<sha2::Sha256>::new(key);
    assert_eq!(
        ours.sign(b"message").to_bytes(),
        theirs.sign(b"message").to_bytes()
    );
}
