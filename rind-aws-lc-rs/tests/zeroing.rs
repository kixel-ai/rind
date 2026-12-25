//! Checks that the secret copies rind-aws-lc-rs keeps on the heap, beyond
//! the rind keys it wraps, are wiped before they are freed.
//!
//! rind's own `tests/zeroing.rs` checks that its keys wipe themselves. This
//! one records the blocks freed while the values that held a secret are
//! dropped, and checks none still holds it. Inline values are boxed so they
//! live on the heap too.

#[path = "../../rind-tests/tests/freed/mod.rs"]
mod freed;

use rind_aws_lc_rs::encoding::{
    AsBigEndian, AsDer, Curve25519SeedBin, EcPrivateKeyBin, EcPrivateKeyRfc5915Der, Pkcs8V1Der,
    Pkcs8V2Der,
};
use rind_aws_lc_rs::signature::KeyPair as _;
use rind_aws_lc_rs::{agreement, cipher, kem, rsa, signature, tls_prf};

#[global_allocator]
static ALLOCATOR: freed::Record = freed::Record;

/// How many bytes of a secret are looked for.
const NEEDLE_LEN: usize = 16;

/// Counts the blocks freed while `drop` runs that still hold the first
/// bytes of `secret`.
fn leaks(secret: &[u8], drop: impl FnOnce()) -> usize {
    freed::leaks(&[&secret[..NEEDLE_LEN]], drop)
}

/// Bytes unlikely to appear anywhere else.
fn distinct<const N: usize>(start: u8) -> [u8; N] {
    core::array::from_fn(|i| start.wrapping_add((i as u8).wrapping_mul(29)))
}

/// The check sees a secret left on the heap, so a clean result means something.
#[test]
fn detects_a_leak() {
    let secret: [u8; 32] = distinct(1);
    let copy = secret.to_vec();
    assert_eq!(leaks(&secret, || drop(copy)), 1);
}

#[test]
fn tls_prf() {
    let premaster: [u8; 32] = distinct(11);
    let secret = tls_prf::Secret::new(&tls_prf::P_SHA256, &premaster).unwrap();
    let (derived, freed) = freed::freed(|| {
        secret
            .derive(b"extended master secret", &[7; 32], 48)
            .unwrap()
    });
    assert!(freed.iter().any(|block| block.as_slice() == [0; 32]));
    let ((), freed) = freed::freed(|| drop(derived));
    assert!(freed.iter().any(|block| block.as_slice() == [0; 48]));
}

/// A decrypting key's PKCS#8 copy, with every algorithm's key cached and the
/// last clone dropped.
#[test]
fn rsa_oaep() {
    let pkcs8 = include_bytes!("../../rind/src/high/rsa/rsa2048.pkcs8.der");
    // The last bytes are the CRT coefficient, which only the private key holds.
    let secret = &pkcs8[pkcs8.len() - NEEDLE_LEN..];
    let leaked = leaks(secret, || {
        let key = rsa::PrivateDecryptingKey::from_pkcs8(pkcs8).unwrap();
        let public = rsa::OaepPublicEncryptingKey::new(key.public_key()).unwrap();
        let decrypting = rsa::OaepPrivateDecryptingKey::new(key.clone()).unwrap();
        for algorithm in [
            &rsa::OAEP_SHA1_MGF1SHA1,
            &rsa::OAEP_SHA256_MGF1SHA256,
            &rsa::OAEP_SHA384_MGF1SHA384,
            &rsa::OAEP_SHA512_MGF1SHA512,
        ] {
            let mut ciphertext = [0; 256];
            let ciphertext = public
                .encrypt(algorithm, b"message", &mut ciphertext, None)
                .unwrap();
            let mut plaintext = [0; 256];
            let plaintext = decrypting
                .decrypt(algorithm, ciphertext, &mut plaintext, None)
                .unwrap();
            assert_eq!(plaintext, b"message");
        }
        let der: Pkcs8V1Der<'static> = key.as_der().unwrap();
        assert_eq!(der.as_ref(), pkcs8);
    });
    assert_eq!(leaked, 0);
}

/// An Ed25519 seed, and the PKCS#8 documents and encodings holding it.
#[test]
fn ed25519() {
    let seed: [u8; 32] = distinct(3);
    let leaked = leaks(&seed, || {
        let key = Box::new(signature::Ed25519KeyPair::from_seed_unchecked(&seed).unwrap());
        let exported = Box::new(key.seed().unwrap());
        let bin: Curve25519SeedBin<'static> = exported.as_be_bytes().unwrap();
        assert_eq!(bin.as_ref(), seed);
        let _v1 = key.to_pkcs8v1().unwrap();
        let _v2 = key.to_pkcs8().unwrap();
        let _der_v1: Pkcs8V1Der<'static> = key.as_der().unwrap();
        let _der_v2: Pkcs8V2Der<'static> = key.as_der().unwrap();
    });
    assert_eq!(leaked, 0);
}

/// Key agreement private keys and their encodings.
#[test]
fn agreement() {
    let scalar: [u8; 32] = distinct(5);
    let leaked = leaks(&scalar, || {
        let key = agreement::PrivateKey::from_private_key(&agreement::ECDH_P256, &scalar);
        let key = Box::new(key.unwrap());
        let bin: EcPrivateKeyBin<'static> = key.as_be_bytes().unwrap();
        assert_eq!(bin.as_ref(), scalar);
        let _sec1: EcPrivateKeyRfc5915Der<'static> = key.as_der().unwrap();
        let _pkcs8: Pkcs8V1Der<'static> = key.as_der().unwrap();
    });
    assert_eq!(leaked, 0);

    let seed: [u8; 32] = distinct(7);
    let leaked = leaks(&seed, || {
        let key = agreement::PrivateKey::from_private_key(&agreement::X25519, &seed);
        let key = Box::new(key.unwrap());
        let bin: Curve25519SeedBin<'static> = key.as_be_bytes().unwrap();
        assert_eq!(bin.as_ref(), seed);
    });
    assert_eq!(leaked, 0);
}

/// Raw cipher key bytes, held until a mode expands them.
#[test]
fn cipher() {
    let key_bytes: [u8; 32] = distinct(9);
    let leaked = leaks(&key_bytes, || {
        let key = cipher::UnboundCipherKey::new(&cipher::AES_256, &key_bytes).unwrap();
        drop(Box::new(key));
        let key = cipher::UnboundCipherKey::new(&cipher::AES_256, &key_bytes).unwrap();
        drop(Box::new(cipher::EncryptingKey::ctr(key).unwrap()));
    });
    assert_eq!(leaked, 0);
}

/// An ML-KEM shared secret, on both sides.
#[test]
fn kem() {
    let decapsulation = kem::DecapsulationKey::generate(&kem::ML_KEM_768).unwrap();
    let (ciphertext, sent) = decapsulation
        .encapsulation_key()
        .unwrap()
        .encapsulate()
        .unwrap();
    let received = decapsulation.decapsulate(ciphertext).unwrap();
    let mut secret = [0; 32];
    secret.copy_from_slice(sent.as_ref());
    assert_eq!(received.as_ref(), secret);
    assert_eq!(leaks(&secret, || drop((sent, received))), 0);
}

/// A decapsulation key's saved bytes, and the key loaded from them.
#[test]
fn kem_key_bytes() {
    let bytes = kem::DecapsulationKey::generate(&kem::ML_KEM_768)
        .unwrap()
        .key_bytes()
        .unwrap();
    let secret: [u8; NEEDLE_LEN] = bytes.as_ref()[..NEEDLE_LEN].try_into().unwrap();
    let leaked = leaks(&secret, || {
        let key = kem::DecapsulationKey::new(&kem::ML_KEM_768, bytes.as_ref()).unwrap();
        let saved = key.key_bytes().unwrap();
        assert_eq!(saved.as_ref(), bytes.as_ref());
        drop((key, saved, bytes));
    });
    assert_eq!(leaked, 0);
}

/// A smaller set's decapsulation key leaves no stale stack bytes on the heap:
/// held inline in space sized for ML-KEM-1024, its slack would carry what the
/// stack last held, such as another key's seed, past the key's own wipe.
#[test]
fn kem_slack() {
    let stale: [u8; NEEDLE_LEN] = distinct(7);
    for alg in [&kem::ML_KEM_512, &kem::ML_KEM_768] {
        let leaked = leaks(&stale, || {
            paint_stack(&stale);
            drop(boxed_decapsulation_key(alg));
        });
        assert_eq!(leaked, 0, "{alg:?}");
    }
}

/// Fills the stack the next call will use with `stale`, as a secret a
/// returned function left behind.
#[inline(never)]
fn paint_stack(stale: &[u8; NEEDLE_LEN]) {
    let mut stack = [0u8; 64 * 1024];
    for chunk in stack.as_chunks_mut::<NEEDLE_LEN>().0 {
        chunk.copy_from_slice(stale);
    }
    core::hint::black_box(&mut stack);
}

/// A decapsulation key for `alg`, moved to the heap through the stack.
#[inline(never)]
fn boxed_decapsulation_key(alg: &'static kem::Algorithm) -> Box<kem::DecapsulationKey> {
    Box::new(kem::DecapsulationKey::generate(alg).unwrap())
}

/// An ML-DSA seed and public key, and the PKCS#8 documents holding the seed.
#[test]
fn ml_dsa() {
    let seed: [u8; 32] = distinct(5);
    let public_key = signature::PqdsaKeyPair::from_seed(&signature::ML_DSA_65_SIGNING, &seed)
        .unwrap()
        .public_key()
        .as_ref()
        .to_vec();
    // The public key's bytes past its public seed `rho`.
    let public_needle = &public_key[32..];
    for needle in [&seed[..], public_needle] {
        let leaked = leaks(needle, || {
            let key =
                signature::PqdsaKeyPair::from_seed(&signature::ML_DSA_65_SIGNING, &seed).unwrap();
            let _clone = key.clone();
            let _public = key.public_key().clone();
            let _v1 = key.to_pkcs8v1().unwrap();
            let _der: Pkcs8V1Der<'static> = key.private_key().as_der().unwrap();
        });
        assert_eq!(leaked, 0);
    }
}

/// An RSA signing key pair wipes its copied `PublicKey` (`der`, `n`, `e`) on
/// drop, including when cloned.
#[test]
fn rsa_key_pair() {
    let pkcs8 = include_bytes!("../../rind/src/high/rsa/rsa2048.pkcs8.der");
    let key = rsa::KeyPair::from_pkcs8(pkcs8).unwrap();
    let public_der = key.public_key().as_ref().to_vec();
    // Skip the ASN.1 sequence/integer header at the start of RSAPublicKey DER.
    let public_needle = public_der[16..16 + NEEDLE_LEN].to_vec();
    let secret_needle = pkcs8[pkcs8.len() - NEEDLE_LEN..].to_vec();
    drop(key);

    let leaked = freed::leaks(&[&secret_needle, &public_needle], || {
        let key = rsa::KeyPair::from_pkcs8(pkcs8).unwrap();
        let clone = key.clone();
        drop((key, clone));
    });
    assert_eq!(leaked, 0);
}

/// An ECDSA key pair wipes its copied `EcdsaPublicKey` (`point`, `spki`) on
/// drop, including when cloned.
#[test]
fn ecdsa_key_pair() {
    use rind_aws_lc_rs::encoding::PublicKeyX509Der;

    let key =
        signature::EcdsaKeyPair::generate(&signature::ECDSA_P256_SHA256_ASN1_SIGNING).unwrap();
    let pkcs8 = key.to_pkcs8v1().unwrap();
    // Past the 0x04 uncompressed-point tag.
    let point_needle = key.public_key().as_ref()[1..1 + NEEDLE_LEN].to_vec();
    let spki: PublicKeyX509Der<'static> = key.public_key().as_der().unwrap();
    let spki_needle = spki.as_ref()[spki.as_ref().len() - NEEDLE_LEN..].to_vec();
    drop((key, spki));

    // Construct before recording so `rind::Spki`'s unwiped temporary from
    // `to_spki()` is separated from `EcdsaKeyPair::drop` wiping `point` and
    // `spki`.
    let key = signature::EcdsaKeyPair::from_pkcs8(
        &signature::ECDSA_P256_SHA256_ASN1_SIGNING,
        pkcs8.as_ref(),
    )
    .unwrap();
    let clone = key.clone();
    let leaked = freed::leaks(&[&point_needle, &spki_needle], || {
        drop((key, clone));
    });
    assert_eq!(leaked, 0);
}

/// An Ed25519 key pair wipes its inline copied `Ed25519PublicKey` on drop,
/// including when cloned.
#[test]
fn ed25519_key_pair() {
    let seed: [u8; 32] = distinct(13);
    let key = signature::Ed25519KeyPair::from_seed_unchecked(&seed).unwrap();
    let public_needle = key.public_key().as_ref()[..NEEDLE_LEN].to_vec();
    drop(key);

    let leaked = freed::leaks(&[&seed[..NEEDLE_LEN], &public_needle], || {
        let key = Box::new(signature::Ed25519KeyPair::from_seed_unchecked(&seed).unwrap());
        let clone = key.clone();
        drop((key, clone));
    });
    assert_eq!(leaked, 0);
}
