//! Checks that SRTP ciphers wipe the copied master keys before freeing them.

// The recording allocator reads freed blocks, which wasm's tests have no
// reason to exercise.
#![cfg(not(target_family = "wasm"))]

#[path = "../../rind-tests/tests/freed/mod.rs"]
mod freed;

#[global_allocator]
static ALLOCATOR: freed::Record = freed::Record;

const NEEDLE_LEN: usize = 16;

/// The check sees a secret left on the heap, so a clean result means something.
#[test]
fn detects_a_leak() {
    let copy = std::hint::black_box(vec![7u8; 64]);
    assert_eq!(freed::leaks(&[&[7; NEEDLE_LEN]], || drop(copy)), 1);
}

/// Each SRTP cipher owns a rind key made from the profile's master key.
#[test]
fn srtp_ciphers() {
    let provider = rind_str0m::default_provider();

    let key128 = core::array::from_fn(|i| 11u8.wrapping_add((i as u8).wrapping_mul(29)));
    let leaked = freed::leaks(&[&key128[..NEEDLE_LEN]], || {
        drop(
            provider
                .srtp_provider
                .aes_128_cm_sha1_80()
                .create_cipher(key128, true),
        );
    });
    assert_eq!(leaked, 0, "AES-CM");

    let key128 = core::array::from_fn(|i| 17u8.wrapping_add((i as u8).wrapping_mul(29)));
    let leaked = freed::leaks(&[&key128[..NEEDLE_LEN]], || {
        drop(
            provider
                .srtp_provider
                .aead_aes_128_gcm()
                .create_cipher(key128, true),
        );
    });
    assert_eq!(leaked, 0, "AES-GCM-128");

    let key256 = core::array::from_fn(|i| 23u8.wrapping_add((i as u8).wrapping_mul(29)));
    let leaked = freed::leaks(&[&key256[..NEEDLE_LEN]], || {
        drop(
            provider
                .srtp_provider
                .aead_aes_256_gcm()
                .create_cipher(key256, true),
        );
    });
    assert_eq!(leaked, 0, "AES-GCM-256");
}
