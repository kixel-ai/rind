// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use rind::{Error, aead::*};
const TAG_LEN: usize = 16;
mod gcm;
mod quic;

const ALGORITHMS: [&Algorithm; 4] = [&AES_128_GCM, &AES_192_GCM, &AES_256_GCM, &CHACHA20_POLY1305];

#[test]
fn key_length_must_match_algorithm() {
    let key = [0u8; 33];
    for algorithm in ALGORITHMS {
        for len in 0..=key.len() {
            assert_eq!(
                Key::new(algorithm, &key[..len]).is_ok(),
                len == algorithm.key_len(),
                "{algorithm:?} len {len}"
            );
        }
    }
}

#[test]
fn seal_and_open() {
    for algorithm in ALGORITHMS {
        let key = Key::new(algorithm, &[7u8; 32][..algorithm.key_len()]).unwrap();
        assert_eq!(algorithm.nonce_len(), 12);
        let nonce = || Nonce::assume_unique_for_key([9; 12]);

        let mut sealed = b"hello".to_vec();
        key.seal_in_place_append_tag(nonce(), b"aad", &mut sealed)
            .unwrap();
        assert_eq!(sealed.len(), 5 + algorithm.tag_len());

        let mut separate = b"hello".to_vec();
        let tag = key
            .seal_in_place_separate_tag(nonce(), b"aad", &mut separate)
            .unwrap();
        assert_eq!([&separate[..], tag.as_ref()].concat(), sealed);

        // A clone opens what the key sealed.
        let mut opened = sealed.clone();
        assert_eq!(
            key.clone()
                .open_in_place(nonce(), b"aad", &mut opened)
                .unwrap(),
            b"hello"
        );
        assert_eq!(
            key.open_in_place_separate_tag(nonce(), b"aad", tag, &mut separate)
                .unwrap(),
            b"hello"
        );

        // A wrong AAD fails and clears the ciphertext, leaving the tag.
        let mut wrong = sealed.clone();
        assert_eq!(
            key.open_in_place(nonce(), &[], &mut wrong),
            Err(Error::DecryptFailed)
        );
        assert_eq!(wrong[..5], [0; 5]);
        assert_eq!(wrong[5..], sealed[5..]);
    }
}

#[test]
fn open_refuses_input_shorter_than_tag() {
    for algorithm in ALGORITHMS {
        let key = Key::new(algorithm, &[7u8; 32][..algorithm.key_len()]).unwrap();
        let mut short = [0xaau8; TAG_LEN - 1];
        assert_eq!(
            key.open_in_place(Nonce::assume_unique_for_key([0; 12]), &[], &mut short),
            Err(Error::DecryptFailed)
        );
        assert_eq!(short, [0xaa; TAG_LEN - 1]);
    }
}

#[test]
fn tag_must_be_whole() {
    let bytes = [0u8; TAG_LEN + 1];
    for len in 0..=bytes.len() {
        assert_eq!(
            Tag::try_from(&bytes[..len]).is_ok(),
            len == TAG_LEN,
            "len {len}"
        );
    }
}

#[test]
fn randomized_nonce_key() {
    let key = RandomizedNonceKey::new(&[3u8; 32]);

    let mut first = b"ticket".to_vec();
    let nonce = key.seal_in_place_append_tag(b"name", &mut first).unwrap();
    let mut second = b"ticket".to_vec();
    let other = key.seal_in_place_append_tag(b"name", &mut second).unwrap();
    assert_ne!(nonce.as_ref(), other.as_ref());
    assert_ne!(first, second);

    let received = RandomNonce::from(<[u8; 24]>::try_from(nonce.as_ref()).unwrap());
    assert_eq!(
        key.open_in_place(received, b"name", &mut first).unwrap(),
        b"ticket"
    );
    assert_eq!(
        key.open_in_place(nonce, b"name", &mut second),
        Err(Error::DecryptFailed)
    );
    assert_eq!(
        key.open_in_place(nonce, &[], &mut [0u8; TAG_LEN - 1]),
        Err(Error::DecryptFailed)
    );
}

#[test]
fn algorithms_are_distinct() {
    crate::unit::assert_distinct(&ALGORITHMS);
}

#[test]
fn key_algorithm() {
    for algorithm in ALGORITHMS {
        let key = Key::new(algorithm, &[7u8; 32][..algorithm.key_len()]).unwrap();
        assert!(core::ptr::eq(key.algorithm(), algorithm), "{algorithm:?}");
        assert!(core::ptr::eq(key.clone().algorithm(), algorithm));
    }
}
