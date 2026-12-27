//! Checks that `load_private_key` wipes the owned DER it is handed before
//! freeing it, whether the key loads or not, as rustls's aws-lc-rs provider
//! does.
//!
//! It records the blocks freed while the call runs, as rind-aws-lc-rs's
//! `tests/zeroing.rs` does, and looks in them for the key's bytes.

// The recording allocator reads freed blocks, which wasm's tests have no
// reason to exercise; the rest of this crate's wasm tests run in Node.
#![cfg(not(target_family = "wasm"))]

#[path = "../../rind-tests/tests/freed/mod.rs"]
mod freed;

use rustls::pki_types::pem::PemObject;
use rustls::pki_types::{PrivateKeyDer, PrivatePkcs8KeyDer};

#[global_allocator]
static ALLOCATOR: freed::Record = freed::Record;

/// How many bytes of a secret are looked for.
const NEEDLE_LEN: usize = 16;

/// The last bytes of a PKCS#8 key, which hold its secret scalar or the
/// public key derived from it, never the shared algorithm prefix.
fn needle(der: &[u8]) -> &[u8] {
    &der[der.len() - NEEDLE_LEN..]
}

/// The check sees a secret left on the heap, so a clean result means something.
#[test]
fn detects_a_leak() {
    let copy = std::hint::black_box(vec![7u8; 64]);
    assert_eq!(freed::leaks(&[&[7; NEEDLE_LEN]], || drop(copy)), 1);
    assert!(holds_a_key(&[&[0; 64][..], &[7; 32]].concat()));
}

/// Whether any 16 bytes in a row of `block` are all nonzero, as the lengths
/// and pointers a wiped exchange leaves never are, and as a random 32-byte
/// key's are 19 times in 20.
fn holds_a_key(block: &[u8]) -> bool {
    block
        .windows(NEEDLE_LEN)
        .any(|bytes| bytes.iter().all(|&byte| byte != 0))
}

/// A client's hybrid exchange holds both parts' private keys in its own box,
/// the largest it frees, and leaves neither there however it ends.
#[test]
fn hybrid_exchange() {
    use rind_rustls::kx_group::{SECP256R1MLKEM768, SECP384R1MLKEM1024, X25519MLKEM768};
    use rustls::crypto::ActiveKeyExchange;

    let check =
        |end: &str, active: Box<dyn ActiveKeyExchange>, op: &dyn Fn(Box<dyn ActiveKeyExchange>)| {
            let len = size_of_val(&*active);
            let ((), blocks) = freed::freed(|| op(active));
            let block = blocks.iter().find(|block| block.len() == len);
            assert!(!holds_a_key(block.expect("the exchange's box")), "{end}");
        };
    for group in [X25519MLKEM768, SECP256R1MLKEM768, SECP384R1MLKEM1024] {
        for _ in 0..8 {
            check("dropped", group.start().unwrap(), &|active| drop(active));

            let active = group.start().unwrap();
            let server = group.start_and_complete(active.pub_key()).unwrap();
            check("completed", active, &|active| {
                active.complete(&server.pub_key).unwrap();
            });

            let active = group.start().unwrap();
            let share = active.hybrid_component().unwrap().1.to_vec();
            check("classical part completed", active, &|active| {
                active.complete_hybrid_component(&share).unwrap();
            });
            check("refused", group.start().unwrap(), &|active| {
                assert!(active.complete(&[]).is_err());
            });
        }
    }
}

#[test]
fn load_private_key() {
    let provider = rind_rustls::default_provider();
    let key = PrivateKeyDer::from_pem_slice(include_bytes!("keys/ecdsa-p256/end.key")).unwrap();
    let PrivateKeyDer::Pkcs8(pkcs8) = key else {
        panic!("not PKCS#8");
    };
    let der = pkcs8.secret_pkcs8_der().to_vec();

    let valid = PrivateKeyDer::Pkcs8(der.clone().into());
    let leaked = freed::leaks(&[needle(&der)], || {
        provider.key_provider.load_private_key(valid).unwrap();
    });
    assert_eq!(leaked, 0, "valid key");

    // A truncated key fails to parse; its owned bytes still need wiping.
    let truncated = der[..der.len() - 1].to_vec();
    let needle = truncated[truncated.len() - NEEDLE_LEN..].to_vec();
    let invalid = PrivateKeyDer::Pkcs8(PrivatePkcs8KeyDer::from(truncated));
    let leaked = freed::leaks(&[&needle], || {
        provider.key_provider.load_private_key(invalid).unwrap_err();
    });
    assert_eq!(leaked, 0, "invalid key");
}
