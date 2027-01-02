// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::panic::{RefUnwindSafe, UnwindSafe};

use rind::{Error, aead::*};
const TAG_LEN: usize = 16;
mod gcm;
mod quic;

/// Runs a test's body, generic over its algorithm, for each one.
macro_rules! for_each_algorithm {
    ($test:ident) => {
        $test::<Aes128Gcm>();
        $test::<Aes192Gcm>();
        $test::<Aes256Gcm>();
        $test::<ChaCha20Poly1305>();
    };
}

/// A key of `A` whose every byte is `byte`.
fn key<A: Algorithm<KeyBytes: for<'a> TryFrom<&'a [u8]>>>(byte: u8) -> Key<A> {
    let bytes = [byte; 32];
    Key::new(&bytes[..A::KEY_LEN].try_into().ok().unwrap())
}

const NONCE: [u8; 12] = [9; 12];

fn nonce() -> Nonce {
    Nonce::assume_unique_for_key(NONCE)
}

/// `aad` cut into parts in many ways: at every point, into even pieces around
/// AES's and Poly1305's 16-byte blocks, and with empty parts anywhere.
fn cuts(aad: &[u8]) -> Vec<Vec<&[u8]>> {
    let mut all = vec![vec![aad], vec![&[], aad], vec![aad, &[]]];
    if aad.is_empty() {
        all.push(vec![]);
    }
    for at in 0..=aad.len() {
        let (a, b) = aad.split_at(at);
        all.push(vec![a, b]);
        all.push(vec![a, &[], &[], b]);
    }
    for piece in [1, 7, 15, 16, 17, 32, 33] {
        all.push(aad.chunks(piece).collect());
    }
    all
}

/// The lengths of associated data to cut, around each block boundary up to
/// one past the eight blocks some kernels hash at once.
const AAD_LENS: [usize; 11] = [0, 1, 15, 16, 17, 31, 32, 33, 48, 128, 129];

#[test]
fn key_length_matches_algorithm() {
    fn check<A: Algorithm>(len: usize) {
        assert_eq!(A::KEY_LEN, len);
        assert_eq!(size_of::<A::KeyBytes>(), len);
    }
    check::<Aes128Gcm>(16);
    check::<Aes192Gcm>(24);
    check::<Aes256Gcm>(32);
    check::<ChaCha20Poly1305>(32);
}

/// A ChaCha20-Poly1305 key is its 32 bytes, with no room for another cipher's.
#[test]
fn chacha20_poly1305_key_is_its_bytes() {
    assert_eq!(size_of::<Key<ChaCha20Poly1305>>(), 32);
}

/// A generic caller may hold each type across `catch_unwind` and threads,
/// though the sealed traits cannot promise the former.
#[test]
fn generic_callers_rely_on_auto_traits() {
    fn every<T: Send + Sync + Unpin + UnwindSafe + RefUnwindSafe>() {}
    fn aead<A: Algorithm>() {
        every::<Key<A>>();
        every::<Sealer<'static, A>>();
    }
    fn aes_gcm<A: rind::aead::gcm::AesGcmAlgorithm>() {
        every::<rind::aead::gcm::Key<A>>();
    }
    fn quic<A: rind::aead::quic::QuicAlgorithm>() {
        every::<rind::aead::quic::HeaderProtectionKey<A>>();
    }
    for_each_algorithm!(aead);
    aes_gcm::<Aes128Gcm>();
    aes_gcm::<Aes192Gcm>();
    aes_gcm::<Aes256Gcm>();
    quic::<Aes128Gcm>();
    quic::<Aes256Gcm>();
    quic::<ChaCha20Poly1305>();
    every::<RandomizedNonceKey>();
    every::<NonceCounter>();
}

#[test]
fn seal_and_open() {
    fn check<A: Algorithm<KeyBytes: for<'a> TryFrom<&'a [u8]>>>() {
        let key = key::<A>(7);
        let aad: &[&[u8]] = &[b"aad"];

        let mut sealed = b"hello".to_vec();
        key.seal_in_place_append_tag(nonce(), aad, &mut sealed)
            .unwrap();
        assert_eq!(sealed.len(), 5 + TAG_LEN);

        let mut separate = b"hello".to_vec();
        let tag = key
            .seal_in_place_separate_tag(nonce(), aad, &mut separate)
            .unwrap();
        assert_eq!([&separate[..], tag.as_ref()].concat(), sealed);

        // A clone opens what the key sealed.
        let mut opened = sealed.clone();
        assert_eq!(
            key.clone().open_in_place(&NONCE, aad, &mut opened).unwrap(),
            b"hello"
        );
        assert_eq!(
            key.open_in_place_separate_tag(&NONCE, aad, tag, &mut separate)
                .unwrap(),
            b"hello"
        );

        // A wrong AAD fails and clears the ciphertext, leaving the tag.
        for wrong_aad in [&[][..], &[&b"aa"[..]], &[b"aa", b"b"]] {
            let mut wrong = sealed.clone();
            assert_eq!(
                key.open_in_place(&NONCE, wrong_aad, &mut wrong),
                Err(Error::DecryptFailed)
            );
            assert_eq!(wrong[..5], [0; 5]);
            assert_eq!(wrong[5..], sealed[5..]);
        }
    }
    for_each_algorithm!(check);
}

/// However it is cut, associated data authenticates as its concatenation,
/// which one part gives the fused kernels.
#[test]
fn aad_parts_are_concatenated() {
    fn check<A: Algorithm<KeyBytes: for<'a> TryFrom<&'a [u8]>>>() {
        let key = key::<A>(7);
        let bytes: Vec<u8> = (0..1100u32).map(|i| (i * 7 + 3) as u8).collect();
        for aad_len in AAD_LENS {
            let aad = &bytes[..aad_len];
            for len in [0, 1, 40, 1100] {
                let message = &bytes[..len];
                let mut whole = message.to_vec();
                let whole_tag = key
                    .seal_in_place_separate_tag(nonce(), &[aad], &mut whole)
                    .unwrap();
                for parts in cuts(aad) {
                    let mut sealed = message.to_vec();
                    let tag = key
                        .seal_in_place_separate_tag(nonce(), &parts, &mut sealed)
                        .unwrap();
                    assert_eq!(sealed, whole, "{aad_len} {len} {parts:?}");
                    assert_eq!(tag.as_ref(), whole_tag.as_ref(), "{aad_len} {len}");

                    let mut pieces = message.to_vec();
                    let mut sealer = Sealer::new(&key, nonce(), &parts).unwrap();
                    sealer.update(&mut pieces).unwrap();
                    assert_eq!(sealer.finish().as_ref(), tag.as_ref());
                    assert_eq!(pieces, whole);

                    let opened =
                        key.open_in_place_separate_tag(&NONCE, &parts, whole_tag, &mut sealed);
                    assert_eq!(opened.unwrap(), message);

                    let mut forged = tag.as_ref().to_vec();
                    forged[15] ^= 1;
                    let forged = Tag::try_from(&forged[..]).unwrap();
                    let refused =
                        key.open_in_place_separate_tag(&NONCE, &parts, forged, &mut pieces);
                    assert_eq!(refused, Err(Error::DecryptFailed));
                    assert_eq!(pieces, vec![0; len]);
                }
            }
        }
    }
    for_each_algorithm!(check);
}

/// The same for the nonces and tag lengths only `gcm::Key` takes, and for
/// XChaCha20-Poly1305.
#[test]
fn aad_parts_are_concatenated_for_other_keys() {
    use rind::aead::gcm::{Iv, Key, TagLength};
    let bytes: Vec<u8> = (0..200u32).map(|i| (i * 7 + 3) as u8).collect();
    let gcm = Key::<Aes256Gcm>::new(&[7; 32], TagLength::Truncated96);
    let xchacha = RandomizedNonceKey::new(&[7; 32]);
    for aad_len in AAD_LENS {
        let aad = &bytes[..aad_len];
        for iv in [&bytes[..12], &bytes[..20]] {
            let sealed = |parts: &[&[u8]]| {
                let mut sealed = bytes.clone();
                let iv = Iv::assume_unique_for_key(iv).unwrap();
                gcm.seal_in_place_append_tag(iv, parts, &mut sealed)
                    .unwrap();
                sealed
            };
            let whole = sealed(&[aad]);
            for parts in cuts(aad) {
                assert_eq!(sealed(&parts), whole, "{aad_len} {parts:?}");
                let mut in_out = whole.clone();
                assert_eq!(gcm.open_in_place(iv, &parts, &mut in_out).unwrap(), bytes);
                let mut in_out = whole.clone();
                in_out[205] ^= 1;
                let refused = gcm.open_in_place(iv, &parts, &mut in_out);
                assert_eq!(refused, Err(Error::DecryptFailed));
                assert_eq!(in_out[..200], [0; 200]);
            }
        }
        for parts in cuts(aad) {
            // Each side takes the parts once, the other the whole.
            for [seal, open] in [[&parts[..], &[aad]], [&[aad], &parts[..]]] {
                let mut in_out = bytes.clone();
                let nonce = xchacha.seal_in_place_append_tag(seal, &mut in_out).unwrap();
                let opened = xchacha.open_in_place(nonce.as_bytes(), open, &mut in_out);
                assert_eq!(opened.unwrap(), bytes, "{aad_len} {parts:?}");
            }
        }
    }
}

/// A buffer whose `extend` makes it `grow` bytes longer, whatever it is given.
struct Growing {
    bytes: Vec<u8>,
    grow: usize,
}

impl AsMut<[u8]> for Growing {
    fn as_mut(&mut self) -> &mut [u8] {
        &mut self.bytes
    }
}

impl<'a> Extend<&'a u8> for Growing {
    fn extend<I: IntoIterator<Item = &'a u8>>(&mut self, bytes: I) {
        let padded = bytes.into_iter().copied().chain(core::iter::repeat(0));
        self.bytes.extend(padded.take(self.grow));
    }
}

/// A buffer that does not grow by exactly a tag is never sealed, so its
/// plaintext is unharmed and the nonce unspent.
#[test]
fn append_needs_room_for_the_tag() {
    /// Runs `seal`, which appends a tag of `tag_len` bytes.
    fn check(tag_len: usize, seal: impl Fn(&mut Growing) -> Result<(), Error>) {
        for grow in [0, 1, tag_len - 1, tag_len, tag_len + 1, 2 * tag_len] {
            let mut in_out = Growing {
                bytes: b"plaintext".to_vec(),
                grow,
            };
            let sealed = seal(&mut in_out);
            if grow == tag_len {
                sealed.unwrap();
                assert_ne!(in_out.bytes[..9], b"plaintext"[..]);
                assert_ne!(in_out.bytes[9..], vec![0; tag_len]);
            } else {
                assert_eq!(sealed, Err(Error::WrongLength), "grew by {grow}");
                assert_eq!(in_out.bytes[..9], b"plaintext"[..]);
                assert_eq!(in_out.bytes[9..], vec![0; grow]);
            }
        }
    }
    fn aead<A: Algorithm<KeyBytes: for<'a> TryFrom<&'a [u8]>>>() {
        let key = key::<A>(7);
        check(TAG_LEN, |in_out| {
            key.seal_in_place_append_tag(nonce(), &[b"aad"], in_out)
        });
    }
    for_each_algorithm!(aead);

    use rind::aead::gcm::{Iv, TagLength};
    for tag_len in [TagLength::Full, TagLength::Truncated32] {
        let key = rind::aead::gcm::Key::<Aes128Gcm>::new(&[7; 16], tag_len);
        check(key.tag_len(), |in_out| {
            let iv = Iv::assume_unique_for_key(&NONCE).unwrap();
            key.seal_in_place_append_tag(iv, &[b"aad"], in_out)
        });
    }

    let key = RandomizedNonceKey::new(&[7; 32]);
    check(TAG_LEN, |in_out| {
        key.seal_in_place_append_tag(&[b"aad"], in_out).map(|_| ())
    });
}

#[test]
fn open_refuses_input_shorter_than_tag() {
    fn check<A: Algorithm<KeyBytes: for<'a> TryFrom<&'a [u8]>>>() {
        let mut short = [0xaau8; TAG_LEN - 1];
        assert_eq!(
            key::<A>(7).open_in_place(&NONCE, &[], &mut short),
            Err(Error::DecryptFailed)
        );
        assert_eq!(short, [0xaa; TAG_LEN - 1]);
    }
    for_each_algorithm!(check);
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
fn nonce_counter_counts_from_the_iv() {
    let iv = [0x5a; 12];
    let mut nonces = NonceCounter::new(&iv);
    for seq in 0..300 {
        let nonce = nonces.next().unwrap();
        assert_eq!(nonce.as_ref(), Nonce::from_sequence(&iv, seq).as_ref());
        let mut expected = iv;
        for (byte, seq) in expected[4..].iter_mut().zip(u64::to_be_bytes(seq)) {
            *byte ^= seq;
        }
        assert_eq!(nonce.as_ref(), &expected);
    }
}

#[test]
fn randomized_nonce_key() {
    let key = RandomizedNonceKey::new(&[3u8; 32]);
    let aad: &[&[u8]] = &[b"name"];

    let mut first = b"ticket".to_vec();
    let nonce = key.seal_in_place_append_tag(aad, &mut first).unwrap();
    let mut second = b"ticket".to_vec();
    let other = key.seal_in_place_append_tag(aad, &mut second).unwrap();
    assert_ne!(nonce.as_ref(), other.as_ref());
    assert_ne!(first, second);

    assert_eq!(
        key.open_in_place(nonce.as_bytes(), aad, &mut second),
        Err(Error::DecryptFailed)
    );
    assert_eq!(
        key.open_in_place(nonce.as_bytes(), &[], &mut [0u8; TAG_LEN - 1]),
        Err(Error::DecryptFailed)
    );

    // A separate tag is the one the ciphertext carries, and a clone opens it.
    let (ciphertext, tag) = first.split_at_mut(6);
    let tag = Tag::try_from(&*tag).unwrap();
    assert_eq!(
        key.clone()
            .open_in_place_separate_tag(nonce.as_bytes(), aad, tag, ciphertext)
            .unwrap(),
        b"ticket"
    );

    let mut separate = b"ticket".to_vec();
    let (nonce, tag) = key
        .clone()
        .seal_in_place_separate_tag(aad, &mut separate)
        .unwrap();
    let mut sealed = [&separate[..], tag.as_ref()].concat();
    assert_eq!(
        key.open_in_place(nonce.as_bytes(), aad, &mut sealed)
            .unwrap(),
        b"ticket"
    );
    let wrong = Tag::try_from(&[0; TAG_LEN][..]).unwrap();
    assert_eq!(
        key.open_in_place_separate_tag(nonce.as_bytes(), aad, wrong, &mut separate),
        Err(Error::DecryptFailed)
    );
    assert_eq!(separate, [0; 6]);
}

#[test]
fn random_nonce_from_received_bytes() {
    let bytes: [u8; 25] = core::array::from_fn(|i| i as u8);
    for len in 0..=bytes.len() {
        match RandomNonce::try_from(&bytes[..len]) {
            Ok(nonce) => {
                assert_eq!(len, 24);
                assert_eq!(nonce.as_bytes()[..], bytes[..24]);
                assert_eq!(nonce.as_ref(), &bytes[..24]);
            }
            Err(e) => {
                assert_ne!(len, 24);
                assert_eq!(e, Error::WrongLength);
            }
        }
    }
}

/// Under `admin/ctgrind`, nothing may branch on or index by a key, a plaintext,
/// or anything derived from them, however the associated data is cut, and
/// cloning a key included. A tag check's verdict is public.
#[test]
fn keys_and_plaintexts_stay_secret() {
    use super::ct;

    let parts: [&[&[u8]]; 3] = [&[], &[b"associated data"], &[b"associated", b" ", b"data"]];

    fn check<A: Algorithm<KeyBytes: for<'a> TryFrom<&'a [u8]>>>(aad: &[&[u8]]) {
        let mut bytes = [0x5a; 32];
        ct::secret_slice(&mut bytes);
        let bytes = A::KeyBytes::try_from(&bytes[..A::KEY_LEN]);
        let key = Key::<A>::new(&bytes.ok().unwrap()).clone();
        let mut message = [0x33u8; 300];
        ct::secret_slice(&mut message);
        let tag = key
            .seal_in_place_separate_tag(nonce(), aad, &mut message)
            .unwrap();
        let opened = key.open_in_place_separate_tag(&NONCE, aad, tag, &mut message);
        ct::public_slice(opened.unwrap());
        assert_eq!(message, [0x33; 300]);
    }

    for aad in parts {
        check::<Aes128Gcm>(aad);
        check::<Aes192Gcm>(aad);
        check::<Aes256Gcm>(aad);
        check::<ChaCha20Poly1305>(aad);

        let mut bytes = [0x5a; 32];
        ct::secret_slice(&mut bytes);
        let key = RandomizedNonceKey::new(&bytes).clone();
        let mut message = [0x33u8; 300];
        ct::secret_slice(&mut message);
        let (nonce, tag) = key.seal_in_place_separate_tag(aad, &mut message).unwrap();
        let opened = key.open_in_place_separate_tag(nonce.as_bytes(), aad, tag, &mut message);
        ct::public_slice(opened.unwrap());
        assert_eq!(message, [0x33; 300]);

        // A refused message is cleared, whatever it held.
        let wrong = Tag::try_from(&[0; TAG_LEN][..]).unwrap();
        let refused = key.open_in_place_separate_tag(nonce.as_bytes(), aad, wrong, &mut message);
        assert_eq!(refused, Err(Error::DecryptFailed));
        assert_eq!(message, [0; 300]);
    }
}
