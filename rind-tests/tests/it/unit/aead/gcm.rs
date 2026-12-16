// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use rind::{
    Error,
    aead::{AES_128_GCM, Nonce, gcm::*},
    cipher::AES_128,
};

use crate::aws_lc::aes_algorithm;
use crate::vectors::*;

fn iv(iv: &[u8]) -> Iv<'_> {
    Iv::assume_unique_for_key(iv).unwrap()
}

#[test]
fn acvp() {
    for name in ["ACVP-AES-GCM-1.0", "ACVP-AES-GMAC-1.0"] {
        for group in crate::vectors::acvp(name) {
            assert_eq!(group.str("ivGen"), "external");
            let tag_len = match group.int("tagLen") {
                128 => TagLength::Full,
                32 => TagLength::Truncated32,
                other => panic!("unexpected tag length {other}"),
            };
            for test in group.tests() {
                let key = test.hex("key");
                let key = Key::new(aes_algorithm(&key), &key, tag_len).unwrap();
                let (iv_bytes, aad) = (test.hex("iv"), test.hex("aad"));
                let (pt, ct, tag) = (test.hex("pt"), test.hex("ct"), test.hex("tag"));
                match group.str("direction") {
                    "encrypt" => {
                        let mut text = pt;
                        let sealed = key
                            .seal_in_place_separate_tag(iv(&iv_bytes), &[&aad], &mut text)
                            .unwrap();
                        assert_eq!((text, sealed.as_ref()), (ct, &tag[..]));
                    }
                    "decrypt" => {
                        let mut text = ct;
                        let opened = key
                            .open_in_place_separate_tag(&iv_bytes, &[&aad], &tag, &mut text)
                            .map(|pt| pt.to_vec());
                        match test.flag("testPassed") {
                            true => assert_eq!(opened.unwrap(), pt),
                            false => assert_eq!(opened, Err(Error::DecryptFailed)),
                        }
                    }
                    other => panic!("unexpected direction {other}"),
                }
            }
        }
    }
}

const TAG_LENGTHS: [(usize, TagLength); 7] = [
    (16, TagLength::Full),
    (15, TagLength::Truncated120),
    (14, TagLength::Truncated112),
    (13, TagLength::Truncated104),
    (12, TagLength::Truncated96),
    (8, TagLength::Truncated64),
    (4, TagLength::Truncated32),
];

fn tag_length(bytes: usize) -> TagLength {
    TAG_LENGTHS
        .into_iter()
        .find(|&(len, _)| len == bytes)
        .unwrap()
        .1
}

fn key(key: &[u8], tag_len: TagLength) -> Key {
    Key::new(aes_algorithm(key), key, tag_len).unwrap()
}

// NIST's vectors: IVs of 1, 12, and 128 bytes, each tag length, and
// forgeries under each.
#[test]
fn cavp() {
    #[derive(Default)]
    struct State {
        encrypt: bool,
        key: Vec<u8>,
        iv: Vec<u8>,
        ct: Vec<u8>,
        aad: Vec<u8>,
        pt: Vec<u8>,
        tag: Vec<u8>,
    }

    impl CavpSink for State {
        fn on_meta(&mut self, _meta: &str) {}

        fn on_value(&mut self, name: &str, value: Value<'_>) {
            match name {
                "Count" => {}
                "Key" => self.key = value.bytes(),
                "IV" => self.iv = value.bytes(),
                "CT" => self.ct = value.bytes(),
                "AAD" => self.aad = value.bytes(),
                "PT" if self.encrypt => self.pt = value.bytes(),
                "Tag" if !self.encrypt => self.tag = value.bytes(),
                "Tag" => {
                    let want = value.bytes();
                    let key = key(&self.key, tag_length(want.len()));
                    let tag = key
                        .seal_in_place_separate_tag(iv(&self.iv), &[&self.aad], &mut self.pt)
                        .unwrap();
                    assert_eq!(self.pt, self.ct);
                    assert_eq!(tag.as_ref(), want);
                }
                "FAIL" | "PT" => {
                    let key = key(&self.key, tag_length(self.tag.len()));
                    let result = key.open_in_place_separate_tag(
                        &self.iv,
                        &[&self.aad],
                        &self.tag,
                        &mut self.ct,
                    );
                    match name {
                        "PT" => assert_eq!(result.unwrap(), value.bytes()),
                        _ => assert_eq!(result.unwrap_err(), Error::DecryptFailed),
                    }
                }
                _ => todo!("unhandled value {name} = {value:?}"),
            }
        }
    }

    for file in ["gcmDecrypt128", "gcmDecrypt192", "gcmDecrypt256"] {
        process_cavp(
            format!("../thirdparty/vectors/cavp/gcm/{file}.rsp"),
            &mut State::default(),
        );
    }
    for file in [
        "gcmEncryptExtIV128",
        "gcmEncryptExtIV192",
        "gcmEncryptExtIV256",
    ] {
        let mut state = State {
            encrypt: true,
            ..Default::default()
        };
        process_cavp(
            format!("../thirdparty/vectors/cavp/gcm/{file}.rsp"),
            &mut state,
        );
    }
}

// A 96-bit IV and full tag are `aead::Key`'s, and each shorter tag is
// their prefix, appended or separate.
#[test]
fn tags_are_prefixes() {
    let raw = [9u8; 16];
    let mut want = b"message".to_vec();
    rind::aead::Key::new(&AES_128_GCM, &raw)
        .unwrap()
        .seal_in_place_append_tag(Nonce::assume_unique_for_key([3; 12]), &[b"aad"], &mut want)
        .unwrap();

    for (_, tag_len) in TAG_LENGTHS {
        let key = key(&raw, tag_len);
        let mut sealed = b"message".to_vec();
        key.seal_in_place_append_tag(iv(&[3; 12]), &[b"aad"], &mut sealed)
            .unwrap();
        assert_eq!(sealed, want[..7 + key.tag_len()], "{tag_len:?}");

        let mut separate = b"message".to_vec();
        let tag = key
            .seal_in_place_separate_tag(iv(&[3; 12]), &[b"aad"], &mut separate)
            .unwrap();
        assert_eq!([&separate[..], tag.as_ref()].concat(), sealed);

        let mut opened = sealed.clone();
        assert_eq!(
            key.open_in_place(&[3; 12], &[b"aad"], &mut opened)
                .unwrap(),
            b"message"
        );
    }
}

// The AAD's pieces are authenticated joined, however they are cut, under an
// IV and tag that take `aead::Key`'s path and ones that do not.
#[test]
fn aad_in_pieces() {
    let aad = b"forty bytes, which cross two AES blocks.";
    for (iv_bytes, tag_len) in [
        (&[3; 12][..], TagLength::Full),
        (&[3; 12][..], TagLength::Truncated96),
        (&[3; 20][..], TagLength::Full),
    ] {
        let key = key(&[9; 16], tag_len);
        for aad in [&aad[..], b""] {
            let mut want = b"message".to_vec();
            key.seal_in_place_append_tag(iv(iv_bytes), &[aad], &mut want)
                .unwrap();
            for cut in 0..=aad.len() {
                let (head, tail) = aad.split_at(cut);
                let pieces = [head, b"", tail];
                let mut sealed = b"message".to_vec();
                key.seal_in_place_append_tag(iv(iv_bytes), &pieces, &mut sealed)
                    .unwrap();
                assert_eq!(sealed, want, "{tag_len:?} {cut}");
                assert_eq!(
                    key.open_in_place(iv_bytes, &pieces, &mut sealed).unwrap(),
                    b"message"
                );
            }
            if aad.is_empty() {
                let mut sealed = b"message".to_vec();
                key.seal_in_place_append_tag(iv(iv_bytes), &[], &mut sealed)
                    .unwrap();
                assert_eq!(sealed, want, "{tag_len:?}");
            }
        }
    }
}

#[test]
fn refuses_malformed_input() {
    assert_eq!(
        Key::new(&AES_128, &[0; 32], TagLength::Full).err(),
        Some(Error::WrongLength)
    );
    // An empty IV, for which GCM is undefined.
    assert_eq!(
        Iv::assume_unique_for_key(&[]).err(),
        Some(Error::WrongLength)
    );

    for (_, tag_len) in TAG_LENGTHS {
        let key = key(&[1; 32], tag_len);
        let len = key.tag_len();

        let mut msg = [5u8; 20];

        // A tag of another length than the key's, so a forger cannot
        // pick a shorter one.
        let tag = key
            .seal_in_place_separate_tag(iv(&[2; 7]), &[], &mut msg)
            .unwrap();
        for other in [len - 1, len + 1] {
            let mut copy = msg;
            assert_eq!(
                key.open_in_place_separate_tag(&[2; 7], &[], &[0; 17][..other], &mut copy)
                    .err(),
                Some(Error::WrongLength)
            );
            assert_eq!(copy, msg);
        }

        // An empty IV, which opening takes unwrapped.
        let mut copy = msg;
        assert_eq!(
            key.open_in_place_separate_tag(&[], &[], tag.as_ref(), &mut copy)
                .err(),
            Some(Error::WrongLength)
        );
        assert_eq!(
            key.open_in_place(&[], &[], &mut copy).err(),
            Some(Error::WrongLength)
        );
        assert_eq!(copy, msg);

        // An empty IV is refused as such even over input shorter than a tag.
        for short in 0..len {
            assert_eq!(
                key.open_in_place(&[], &[], &mut vec![0xaa; short]).err(),
                Some(Error::WrongLength)
            );
        }

        // Input shorter than a tag, and a tag wrong in its last byte.
        let mut short = vec![0xaa; len - 1];
        assert_eq!(
            key.open_in_place(&[2; 7], &[], &mut short).err(),
            Some(Error::DecryptFailed)
        );
        assert_eq!(short, vec![0xaa; len - 1]);
        let mut wrong = tag.as_ref().to_vec();
        wrong[len - 1] ^= 1;
        assert_eq!(
            key.open_in_place_separate_tag(&[2; 7], &[], &wrong, &mut msg)
                .err(),
            Some(Error::DecryptFailed)
        );
        assert_eq!(msg, [0; 20]);
    }
}
