//! Checks that the copied key material rind-ring keeps beyond the rind keys
//! it wraps is wiped before it is freed.
//!
//! It records the blocks freed while each key pair is dropped, as
//! rind-aws-lc-rs's `tests/zeroing.rs` does, and checks none still holds its
//! secret or public bytes. Inline values are boxed so they live on the heap
//! too.

// The recording allocator reads freed blocks, which wasm's tests have no
// reason to exercise.
#![cfg(not(target_family = "wasm"))]

#[cfg(feature = "alloc")]
use rind_ring::rsa;
use rind_ring::signature::{self, KeyPair as _};
use rind_test_support::freed;

#[global_allocator]
static ALLOCATOR: freed::Record = freed::Record;

/// How many bytes of a key are looked for.
const NEEDLE_LEN: usize = 16;

/// Bytes unlikely to appear anywhere else.
fn distinct<const N: usize>(start: u8) -> [u8; N] {
    core::array::from_fn(|i| start.wrapping_add((i as u8).wrapping_mul(29)))
}

/// The check sees bytes left on the heap, so a clean result means something.
#[test]
fn detects_a_leak() {
    let secret: [u8; 32] = distinct(1);
    let copy = std::hint::black_box(secret.to_vec());
    assert_eq!(freed::leaks(&[&secret[..NEEDLE_LEN]], || drop(copy)), 1);
}

/// An RSA key pair wipes both its rind private key and its copied `PublicKey`
/// (`der`, `n`, `e`) on drop.
#[cfg(feature = "alloc")]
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
        drop(key);
    });
    assert_eq!(leaked, 0);
}

/// Check the clone's entire DER, modulus and short exponent independently
/// of the key pair that supplied it.
#[cfg(feature = "alloc")]
#[test]
fn rsa_public_key() {
    let pkcs8 = include_bytes!("../../rind/src/high/rsa/rsa2048.pkcs8.der");
    let key = rsa::KeyPair::from_pkcs8(pkcs8).unwrap();
    let public = std::hint::black_box(key.public_key().clone());
    let ((), blocks) = freed::freed(|| drop(public));
    assert_eq!(blocks.len(), 3);
    assert!(blocks.iter().flatten().all(|&byte| byte == 0));
}

/// rind loads this key, so the adapter rejects it after copying its public key.
#[cfg(feature = "alloc")]
#[test]
fn rsa_rejected_key_pair() {
    let pkcs8 = include_bytes!("../../rind/src/high/rsa/rsa2560.pkcs8.der");
    let key = rind::rsa::KeyPair::from_pkcs8(pkcs8).unwrap();
    let modulus = &key.public_key().as_ref()[16..16 + NEEDLE_LEN];
    let leaked = freed::leaks(&[modulus], || {
        rsa::KeyPair::from_pkcs8(pkcs8).unwrap_err();
    });
    assert_eq!(leaked, 0);
}

/// A generated PKCS#8 document wipes the private key it holds inline.
#[test]
fn pkcs8_document() {
    let rng = rind_ring::rand::SystemRandom::new();
    let document = Box::new(signature::Ed25519KeyPair::generate_pkcs8(&rng).unwrap());
    // Past the template's 16 bytes.
    let seed_needle = (*document).as_ref()[16..16 + NEEDLE_LEN].to_vec();
    let leaked = freed::leaks(&[&seed_needle], || {
        drop(std::hint::black_box(document));
    });
    assert_eq!(leaked, 0);
}

/// An ECDSA key pair wipes its inline copied `PublicKey` on drop.
#[test]
fn ecdsa_key_pair() {
    let rng = rind_ring::rand::SystemRandom::new();
    let doc =
        signature::EcdsaKeyPair::generate_pkcs8(&signature::ECDSA_P256_SHA256_ASN1_SIGNING, &rng)
            .unwrap();
    let key = signature::EcdsaKeyPair::from_pkcs8(
        &signature::ECDSA_P256_SHA256_ASN1_SIGNING,
        doc.as_ref(),
        &rng,
    )
    .unwrap();
    // Past the 0x04 uncompressed-point tag.
    let public_needle = key.public_key().as_ref()[1..1 + NEEDLE_LEN].to_vec();
    drop(key);

    let leaked = freed::leaks(&[&public_needle], || {
        let key = Box::new(
            signature::EcdsaKeyPair::from_pkcs8(
                &signature::ECDSA_P256_SHA256_ASN1_SIGNING,
                doc.as_ref(),
                &rng,
            )
            .unwrap(),
        );
        drop(key);
    });
    assert_eq!(leaked, 0);
}

/// An Ed25519 key pair wipes its seed and its inline copied `Ed25519PublicKey`
/// on drop.
#[test]
fn ed25519_key_pair() {
    let seed: [u8; 32] = distinct(3);
    let key = signature::Ed25519KeyPair::from_seed_unchecked(&seed).unwrap();
    let public_needle = key.public_key().as_ref()[..NEEDLE_LEN].to_vec();
    drop(key);

    let leaked = freed::leaks(&[&seed[..NEEDLE_LEN], &public_needle], || {
        let key = Box::new(signature::Ed25519KeyPair::from_seed_unchecked(&seed).unwrap());
        drop(key);
    });
    assert_eq!(leaked, 0);
}

/// An agreement key leaves on the heap no private key, and no bytes from the
/// stack that moving a shorter curve's key could carry along.
#[test]
fn agreement_key() {
    use rind::agreement::{EcdhP256, EcdhP384, PrivateKey, PublicKey, X25519};
    use rind_ring::agreement::{self, EphemeralPrivateKey};

    #[inline(never)]
    fn private(algorithm: &'static agreement::Algorithm) -> Box<EphemeralPrivateKey> {
        let rng = rind_ring::rand::SystemRandom::new();
        Box::new(EphemeralPrivateKey::generate(algorithm, &rng).unwrap())
    }

    #[inline(never)]
    fn public(algorithm: &'static agreement::Algorithm) -> Box<agreement::PublicKey> {
        Box::new(private(algorithm).compute_public_key().unwrap())
    }

    /// Fills the stack the next call uses.
    #[inline(never)]
    fn dirty_stack() {
        std::hint::black_box([0xa5u8; 16 << 10]);
    }

    /// How many bytes that are not zero are left of `value`, one block, past
    /// the reference to the algorithm, the curve's tag and padding, which are
    /// all it holds beside a key as long as the `longest`.
    fn left<T>(value: Box<T>, longest: usize) -> usize {
        let ((), blocks) = freed::freed(|| drop(std::hint::black_box(value)));
        let [block] = blocks.as_slice() else {
            panic!("expected one block, got {}", blocks.len());
        };
        let left = block.iter().filter(|&&byte| byte != 0).count();
        left.saturating_sub(block.len() - longest)
    }

    for (algorithm, public_len) in [
        (&agreement::X25519, size_of::<PublicKey<X25519>>()),
        (&agreement::ECDH_P256, size_of::<PublicKey<EcdhP256>>()),
        (&agreement::ECDH_P384, size_of::<PublicKey<EcdhP384>>()),
    ] {
        dirty_stack();
        let left_private = left(private(algorithm), size_of::<PrivateKey<EcdhP384>>());
        assert_eq!(left_private, 0, "{algorithm:?}");

        dirty_stack();
        // A public key is not wiped, so its own bytes are left.
        let left_public = left(public(algorithm), size_of::<PublicKey<EcdhP384>>());
        assert!(left_public <= public_len, "{algorithm:?}: {left_public}");
    }
}
