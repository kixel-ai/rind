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
        key.seal_in_place_append_tag(nonce(), &[b"aad"], &mut sealed)
            .unwrap();
        assert_eq!(sealed.len(), 5 + algorithm.tag_len());

        let mut separate = b"hello".to_vec();
        let tag = key
            .seal_in_place_separate_tag(nonce(), &[b"aad"], &mut separate)
            .unwrap();
        assert_eq!([&separate[..], tag.as_ref()].concat(), sealed);

        // A clone opens what the key sealed.
        let mut opened = sealed.clone();
        assert_eq!(
            key.clone()
                .open_in_place(&[9; 12], &[b"aad"], &mut opened)
                .unwrap(),
            b"hello"
        );
        assert_eq!(
            key.open_in_place_separate_tag(&[9; 12], &[b"aad"], tag, &mut separate)
                .unwrap(),
            b"hello"
        );

        // A wrong AAD fails and clears the ciphertext, leaving the tag.
        let mut wrong = sealed.clone();
        assert_eq!(
            key.open_in_place(&[9; 12], &[], &mut wrong),
            Err(Error::DecryptFailed)
        );
        assert_eq!(wrong[..5], [0; 5]);
        assert_eq!(wrong[5..], sealed[5..]);
    }
}

// The AAD's pieces are authenticated joined, however they are cut: none is
// one empty piece, and each cut, to either side of a 16-byte block's end,
// gives the whole's tag, which the whole and the pieces both open.
#[test]
fn aad_in_pieces() {
    let aad = b"forty bytes, which cross two MAC blocks.";
    for algorithm in ALGORITHMS {
        let key = Key::new(algorithm, &[7u8; 32][..algorithm.key_len()]).unwrap();
        let nonce = || Nonce::assume_unique_for_key([9; 12]);
        let seal = |aad: &[&[u8]]| {
            let mut sealed = b"hello".to_vec();
            key.seal_in_place_append_tag(nonce(), aad, &mut sealed)
                .unwrap();

            let mut pieces = b"hello".to_vec();
            let mut sealer = Sealer::new(&key, nonce(), aad).unwrap();
            sealer.update(&mut pieces).unwrap();
            pieces.extend(sealer.finish().as_ref());
            assert_eq!(pieces, sealed, "{algorithm:?}");
            sealed
        };
        let open = |aad: &[&[u8]], mut sealed: Vec<u8>| {
            key.open_in_place(&[9; 12], aad, &mut sealed)
                .map(|plain| plain.to_vec())
        };

        let empty = seal(&[]);
        assert_eq!(seal(&[b""]), empty);
        assert_eq!(seal(&[b"", b""]), empty);

        let whole = seal(&[aad]);
        assert_ne!(whole, empty);
        for cut in 0..=aad.len() {
            let (head, tail) = aad.split_at(cut);
            let pieces = [head, b"", tail];
            assert_eq!(seal(&pieces), whole, "{algorithm:?} {cut}");
            assert_eq!(open(&pieces, whole.clone()).unwrap(), b"hello");
            assert_eq!(
                open(&[head, tail, b"!"], whole.clone()),
                Err(Error::DecryptFailed)
            );
        }
        let bytes: Vec<&[u8]> = aad.chunks(1).collect();
        assert_eq!(seal(&bytes), whole, "{algorithm:?}");
    }
}

// A nonce built from a sequence number opens what it sealed.
#[test]
fn nonce_as_bytes() {
    let key = Key::new(&AES_128_GCM, &[7; 16]).unwrap();
    let nonce = || Nonce::from_sequence(&[1; 12], 3);
    let mut sealed = b"hello".to_vec();
    key.seal_in_place_append_tag(nonce(), &[], &mut sealed)
        .unwrap();
    assert_eq!(
        key.open_in_place(nonce().as_bytes(), &[], &mut sealed)
            .unwrap(),
        b"hello"
    );
}

#[test]
fn open_refuses_input_shorter_than_tag() {
    for algorithm in ALGORITHMS {
        let key = Key::new(algorithm, &[7u8; 32][..algorithm.key_len()]).unwrap();
        let mut short = [0xaau8; TAG_LEN - 1];
        assert_eq!(
            key.open_in_place(&[0; 12], &[], &mut short),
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
fn randomized_nonce_algorithm_equality() {
    fn check<T: Eq + core::fmt::Debug>(left: &T, right: &T) {
        assert_eq!(left, right);
    }
    check(&XCHACHA20_POLY1305, &XCHACHA20_POLY1305);
}

#[test]
fn randomized_nonce_key() {
    let key = RandomizedNonceKey::new(&[3u8; 32]);

    let mut first = b"ticket".to_vec();
    let nonce = key
        .seal_in_place_append_tag(&[b"name"], &mut first)
        .unwrap();
    let mut second = b"ticket".to_vec();
    let other = key
        .seal_in_place_append_tag(&[b"name"], &mut second)
        .unwrap();
    assert_ne!(nonce.as_ref(), other.as_ref());
    assert_ne!(first, second);

    let received = RandomNonce::try_from(nonce.as_ref()).unwrap();
    assert_eq!(
        key.open_in_place(received.as_bytes(), &[b"name"], &mut first)
            .unwrap(),
        b"ticket"
    );
    assert_eq!(
        key.open_in_place(nonce.as_bytes(), &[b"name"], &mut second),
        Err(Error::DecryptFailed)
    );
    assert_eq!(
        key.open_in_place(nonce.as_bytes(), &[], &mut [0u8; TAG_LEN - 1]),
        Err(Error::DecryptFailed)
    );
}

// A separate tag is the appended one, with AAD whole and in pieces, and a
// clone opens what the key sealed. Under `admin/ctgrind`, it also checks
// that sealing, opening, and cloning are constant time in the key and
// message.
#[test]
fn randomized_nonce_key_separate_tag() {
    let mut raw = [3u8; 32];
    crate::unit::ct::secret_slice(&mut raw);
    let key = RandomizedNonceKey::new(&raw);
    let clone = key.clone();
    let name = b"a name longer than a MAC block";
    let (head, tail) = name.split_at(17);
    for (seal_aad, open_aad) in [
        (&[&name[..]][..], &[head, tail][..]),
        (&[head, tail][..], &[&name[..]][..]),
    ] {
        let mut sealed = [5u8; 100];
        crate::unit::ct::secret_slice(&mut sealed);
        let (nonce, tag) = key
            .seal_in_place_separate_tag(seal_aad, &mut sealed)
            .unwrap();

        let mut appended = [&sealed[..], tag.as_ref()].concat();
        assert_eq!(
            clone
                .open_in_place(nonce.as_bytes(), open_aad, &mut appended)
                .unwrap(),
            [5; 100]
        );

        let mut wrong = sealed;
        assert_eq!(
            key.open_in_place_separate_tag(nonce.as_bytes(), &[head], tag, &mut wrong),
            Err(Error::DecryptFailed)
        );
        assert_eq!(wrong, [0; 100]);

        assert_eq!(
            clone
                .open_in_place_separate_tag(nonce.as_bytes(), open_aad, tag, &mut sealed)
                .unwrap(),
            [5; 100]
        );
    }

    drop((key, clone));

    // A clone lives on without the key it copied.
    let (opener, nonce, tag, mut sealed) = {
        let original = RandomizedNonceKey::new(&raw);
        let mut sealed = [5u8; 100];
        crate::unit::ct::secret_slice(&mut sealed);
        let (nonce, tag) = original
            .seal_in_place_separate_tag(&[head, tail], &mut sealed)
            .unwrap();
        let opener = original.clone();
        (opener, nonce, tag, sealed)
    };
    assert_eq!(
        opener
            .open_in_place_separate_tag(nonce.as_bytes(), &[name], tag, &mut sealed)
            .unwrap(),
        [5; 100]
    );
}

#[test]
fn random_nonce_must_be_whole() {
    let bytes: [u8; 25] = core::array::from_fn(|i| i as u8);
    for len in 0..=bytes.len() {
        let nonce = RandomNonce::try_from(&bytes[..len]);
        match len {
            24 => assert_eq!(nonce.unwrap().as_bytes()[..], bytes[..24]),
            _ => assert_eq!(nonce.err(), Some(Error::WrongLength), "len {len}"),
        }
    }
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
