//! Checks that the secret copies rind-aws-lc-rs keeps on the heap, beyond
//! the rind keys it wraps, are wiped before they are freed.
//!
//! rind's own `tests/zeroing.rs` checks that its keys wipe themselves. This
//! one records the blocks freed while the values that held a secret are
//! dropped, and checks none still holds it. Inline values are boxed so they
//! live on the heap too. The same allocator checks TLS append recovery from
//! allocation failure.

// The recording allocator and its threaded cache test require native threads.
#![cfg(not(target_family = "wasm"))]

use std::sync::Barrier;
use std::thread;

use rind_aws_lc_rs::encoding::{
    AsBigEndian, AsDer, Curve25519SeedBin, EcPrivateKeyBin, EcPrivateKeyRfc5915Der, Pkcs8V1Der,
    Pkcs8V2Der,
};
use rind_aws_lc_rs::signature::KeyPair as _;
use rind_aws_lc_rs::{agreement, cipher, kem, rsa, signature, tls_prf};
use rind_test_support::freed;

#[global_allocator]
static ALLOCATOR: freed::Record = freed::Record;

#[cfg(feature = "alloc")]
#[test]
fn tls_append_retries_after_allocation_failure() {
    use aws_lc_rs::aead as upstream;
    use rind_aws_lc_rs::aead as adapter;

    fn retry(mut seal: impl FnMut(&mut Vec<u8>) -> bool) -> Vec<u8> {
        let mut out = b"prefix".to_vec();
        out.resize(out.capacity(), 0);
        let prefix = out.clone();
        assert!(!freed::fail_next_allocation(|| seal(&mut out)));
        assert_eq!(out, prefix);
        assert!(
            seal(&mut out),
            "allocation failure must leave the nonce available"
        );
        assert!(out.starts_with(&prefix));
        out
    }

    for (algorithm, their_algorithm, key_bytes) in [
        (&adapter::AES_128_GCM, &upstream::AES_128_GCM, &[7; 16][..]),
        (&adapter::AES_256_GCM, &upstream::AES_256_GCM, &[7; 32]),
    ] {
        for (protocol, their_protocol) in [
            (
                adapter::TlsProtocolId::TLS12,
                upstream::TlsProtocolId::TLS12,
            ),
            (
                adapter::TlsProtocolId::TLS13,
                upstream::TlsProtocolId::TLS13,
            ),
        ] {
            let mut ours =
                adapter::TlsRecordSealingKey::new(algorithm, protocol, key_bytes).unwrap();
            let mut theirs =
                upstream::TlsRecordSealingKey::new(their_algorithm, their_protocol, key_bytes)
                    .unwrap();
            let ours = retry(|out| {
                ours.seal_out_of_place_append(
                    adapter::Nonce::assume_unique_for_key([0; 12]),
                    adapter::Aad::empty(),
                    b"record",
                    b"tail",
                    out,
                )
                .is_ok()
            });
            let theirs = retry(|out| {
                theirs
                    .seal_out_of_place_append(
                        upstream::Nonce::assume_unique_for_key([0; 12]),
                        upstream::Aad::empty(),
                        b"record",
                        b"tail",
                        out,
                    )
                    .is_ok()
            });
            assert_eq!(ours, theirs);
        }
    }
}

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
    let copy = std::hint::black_box(secret.to_vec());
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

/// The keys a decrypting key caches for each algorithm, with those that racing
/// threads load and lose, are wiped whole.
#[test]
fn rsa_oaep_cache() {
    let pkcs8 = include_bytes!("../../rind/src/high/rsa/rsa2048.pkcs8.der");
    // The cache keeps each key in a block of its own.
    let is_key = |block: &Vec<u8>| block.len() == size_of::<rind::rsa::DecryptingKey>();
    let algorithms = [
        &rsa::OAEP_SHA1_MGF1SHA1,
        &rsa::OAEP_SHA384_MGF1SHA384,
        &rsa::OAEP_SHA512_MGF1SHA512,
    ];
    let key = rsa::PrivateDecryptingKey::from_pkcs8(pkcs8).unwrap();
    let start = Barrier::new(4);
    let lost: Vec<_> = thread::scope(|scope| {
        let threads: Vec<_> = (0..4)
            .map(|_| {
                scope.spawn(|| {
                    let decrypting = rsa::OaepPrivateDecryptingKey::new(key.clone()).unwrap();
                    let ((), freed) = freed::freed(|| {
                        for algorithm in algorithms {
                            start.wait();
                            // Loads the key, then refuses the ciphertext.
                            decrypting
                                .decrypt(algorithm, &[0; 256], &mut [0; 256], None)
                                .unwrap_err();
                        }
                    });
                    freed
                })
            })
            .collect();
        threads
            .into_iter()
            .flat_map(|t| t.join().unwrap())
            .collect()
    });
    // How many lose is up to the scheduler.
    assert!(
        lost.iter()
            .filter(|b| is_key(b))
            .all(|b| b.iter().all(|byte| *byte == 0))
    );

    let ((), freed) = freed::freed(|| drop(key));
    let cached: Vec<_> = freed.iter().filter(|b| is_key(b)).collect();
    // SHA-256's, which loading fills, and the three above.
    assert_eq!(cached.len(), 4);
    assert!(cached.iter().all(|b| b.iter().all(|byte| *byte == 0)));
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

    /// Loads a key and leaves its private half on the stack only.
    #[inline(never)]
    fn public(seed: &[u8]) -> Box<agreement::PublicKey> {
        let key = agreement::PrivateKey::from_private_key(&agreement::X25519, seed);
        Box::new(key.unwrap().compute_public_key().unwrap())
    }

    // Nor does a public key carry a piece of the private one from the stack.
    let pieces: Vec<_> = seed.windows(8).collect();
    let public = public(&seed);
    let leaked = freed::leaks(&pieces, || drop(std::hint::black_box(public)));
    assert_eq!(leaked, 0);
}

/// The PKCS#8 document an expanded ML-DSA private key is loaded through,
/// whether rind takes the key or refuses it.
#[test]
fn pqdsa_from_raw_private_key() {
    use aws_lc_rs::encoding::AsRawBytes as _;
    use aws_lc_rs::signature as theirs;

    for (algorithm, theirs) in [
        (&signature::ML_DSA_44_SIGNING, &theirs::ML_DSA_44_SIGNING),
        (&signature::ML_DSA_65_SIGNING, &theirs::ML_DSA_65_SIGNING),
        (&signature::ML_DSA_87_SIGNING, &theirs::ML_DSA_87_SIGNING),
    ] {
        // rind-aws-lc-rs exports only the seed.
        let raw = theirs::PqdsaKeyPair::from_seed(theirs, &distinct::<32>(13)).unwrap();
        let raw = raw.private_key().as_raw_bytes().unwrap();
        let raw = raw.as_ref();
        // The bytes past the public seed `rho` are the signing seed `K`.
        let secret = &raw[32..];
        let leaked = leaks(secret, || {
            signature::PqdsaKeyPair::from_raw_private_key(algorithm, raw).unwrap();
        });
        assert_eq!(leaked, 0, "{algorithm:?}");

        let mut corrupted = raw.to_vec();
        *corrupted.last_mut().unwrap() ^= 1;
        let leaked = leaks(secret, || {
            signature::PqdsaKeyPair::from_raw_private_key(algorithm, &corrupted).unwrap_err();
        });
        assert_eq!(leaked, 0, "{algorithm:?}, refused");
    }
}

/// An ECDSA scalar given in more or fewer bytes than its curve's, which is
/// copied to that width.
#[test]
fn ecdsa_scalar_of_another_width() {
    let mut scalar: [u8; 32] = distinct(13);
    scalar[0] = 0;
    let key = agreement::PrivateKey::from_private_key(&agreement::ECDH_P256, &scalar).unwrap();
    let public_key = key.compute_public_key().unwrap();
    let longer = [&[0; 8][..], &scalar].concat();
    for given in [&scalar[1..], &longer] {
        for (public_key, loads) in [(public_key.as_ref(), true), (&[4; 65], false)] {
            let leaked = leaks(&scalar[1..], || {
                let key = signature::EcdsaKeyPair::from_private_key_and_public_key(
                    &signature::ECDSA_P256_SHA256_ASN1_SIGNING,
                    given,
                    public_key,
                );
                assert_eq!(key.is_ok(), loads);
            });
            assert_eq!(leaked, 0, "{} bytes, loads: {loads}", given.len());
        }
    }
}

/// An ECDSA key pair loaded again for another algorithm on its curve.
#[test]
fn ecdsa_with_algorithm() {
    let scalar: [u8; 32] = distinct(13);
    let key = agreement::PrivateKey::from_private_key(&agreement::ECDH_P256, &scalar).unwrap();
    let public_key = key.compute_public_key().unwrap();
    let leaked = leaks(&scalar, || {
        let key = signature::EcdsaKeyPair::from_private_key_and_public_key(
            &signature::ECDSA_P256_SHA256_ASN1_SIGNING,
            &scalar,
            public_key.as_ref(),
        );
        let key = Box::new(key.unwrap());
        let fixed = key.with_algorithm(&signature::ECDSA_P256_SHA256_FIXED_SIGNING);
        let fixed = Box::new(fixed.unwrap());
        let bin: EcPrivateKeyBin<'static> = fixed.private_key().as_be_bytes().unwrap();
        assert_eq!(bin.as_ref(), scalar);
    });
    assert_eq!(leaked, 0);
}

/// A refused append leaves no plaintext past the end of the output, which
/// the caller frees or fills later.
#[cfg(feature = "alloc")]
#[test]
fn refused_append() {
    use rind_aws_lc_rs::aead::{self, Aad, Nonce};

    let plaintext: [u8; 48] = distinct(17);
    for protocol in [aead::TlsProtocolId::TLS12, aead::TlsProtocolId::TLS13] {
        let mut key =
            aead::TlsRecordSealingKey::new(&aead::AES_128_GCM, protocol, &[7; 16]).unwrap();
        let mut seal = |out: &mut Vec<u8>| {
            let nonce = Nonce::assume_unique_for_key([1; 12]);
            key.seal_out_of_place_append(nonce, Aad::empty(), &plaintext, &plaintext, out)
        };
        seal(&mut Vec::new()).unwrap();
        for capacity in [0, 200] {
            let leaked = leaks(&plaintext, || {
                let mut out = Vec::with_capacity(capacity);
                out.push(1);
                seal(&mut out).unwrap_err();
                assert_eq!(out, [1]);
            });
            assert_eq!(leaked, 0, "{protocol:?}, {capacity}");
        }
    }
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
            let exported = key.seed().unwrap();
            assert_eq!(exported.as_ref(), seed);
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

/// The last owner of the encryption key wipes its PKCS#1 DER, including after
/// an encryption operation has parsed a temporary rind key.
#[test]
fn rsa_decrypting_key() {
    let pkcs8 = include_bytes!("../../rind/src/high/rsa/rsa2048.pkcs8.der");
    let signing = rsa::KeyPair::from_pkcs8(pkcs8).unwrap();
    let der = signing.public_key().as_ref();
    let key = rsa::PrivateDecryptingKey::from_pkcs8(pkcs8).unwrap();
    assert_eq!(freed::leaks(&[der], || drop(key)), 0);

    let key = rsa::PrivateDecryptingKey::from_pkcs8(pkcs8).unwrap();
    let public = rsa::OaepPublicEncryptingKey::new(key.public_key()).unwrap();
    drop(key);
    let leaked = freed::leaks(&[der], || {
        public
            .encrypt(
                &rsa::OAEP_SHA256_MGF1SHA256,
                b"message",
                &mut [0; 256],
                None,
            )
            .unwrap();
        drop(public);
    });
    assert_eq!(leaked, 0);
}

/// Check the clone's entire DER, modulus and short exponent independently
/// of the key pair that supplied it.
#[test]
fn rsa_public_key() {
    let pkcs8 = include_bytes!("../../rind/src/high/rsa/rsa2048.pkcs8.der");
    let key = rsa::KeyPair::from_pkcs8(pkcs8).unwrap();
    let public = std::hint::black_box(key.public_key().clone());
    let ((), blocks) = freed::freed(|| drop(public));
    assert_eq!(blocks.len(), 3);
    assert!(blocks.iter().flatten().all(|&byte| byte == 0));

    let parsed = rsa::PublicKey::from_der(key.public_key().as_ref()).unwrap();
    let ((), blocks) = freed::freed(|| drop(parsed));
    assert_eq!(blocks.len(), 3);
    assert!(blocks.iter().flatten().all(|&byte| byte == 0));
}

/// rind loads this key, so the adapter rejects it after copying its public key.
#[test]
fn rsa_rejected_key_pair() {
    let pkcs8 = include_bytes!("../../rind/src/high/rsa/rsa2047.pkcs8.der");
    let key = rind::rsa::KeyPair::from_pkcs8(pkcs8).unwrap();
    let modulus = &key.public_key().as_ref()[16..16 + NEEDLE_LEN];
    let leaked = freed::leaks(&[modulus], || {
        rsa::KeyPair::from_pkcs8(pkcs8).unwrap_err();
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

    // Construct before recording to exclude the temporary from `to_spki()`.
    let key = signature::EcdsaKeyPair::from_pkcs8(
        &signature::ECDSA_P256_SHA256_ASN1_SIGNING,
        pkcs8.as_ref(),
    )
    .unwrap();
    let clone = key.clone();
    let public = std::hint::black_box(key.public_key().clone());
    let leaked = freed::leaks(&[&point_needle, &spki_needle], || {
        drop((key, clone, public));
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
        let public = std::hint::black_box(Box::new(key.public_key().clone()));
        drop((key, clone, public));
    });
    assert_eq!(leaked, 0);
}
