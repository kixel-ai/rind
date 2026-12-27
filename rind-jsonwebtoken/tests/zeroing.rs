//! Checks that a signer drops the rind key it owns without leaving its key
//! material in a freed heap block.

#[path = "../../rind-tests/tests/freed/mod.rs"]
mod freed;

use jsonwebtoken::{Algorithm, EncodingKey};

#[global_allocator]
static ALLOCATOR: freed::Record = freed::Record;

const NEEDLE_LEN: usize = 16;

/// The check sees a secret left on the heap, so a clean result means something.
#[test]
fn detects_a_leak() {
    let copy = std::hint::black_box(vec![7u8; 64]);
    assert_eq!(freed::leaks(&[&[7; NEEDLE_LEN]], || drop(copy)), 1);
}

/// `Keyed` must not retain an unwiped DER copy alongside the parsed rind key.
#[test]
fn rsa_signer() {
    let pkcs1 = include_bytes!("../../rind/src/high/rsa/rsa2048.der");
    // The CRT coefficient is private to the key and cannot be in a public key.
    let secret = pkcs1[pkcs1.len() - NEEDLE_LEN..].to_vec();
    let limbs = secret.iter().rev().copied().collect::<Vec<_>>();
    let encoding = EncodingKey::from_rsa_der(pkcs1);
    let leaked = freed::leaks(&[&secret, &limbs], || {
        let signer =
            (rind_jsonwebtoken::DEFAULT_PROVIDER.signer_factory)(&Algorithm::RS256, &encoding)
                .unwrap();
        drop(signer);
    });
    assert_eq!(leaked, 0);
}
