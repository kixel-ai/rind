// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use rind::{
    Error,
    aead::{Aes128Gcm, Aes192Gcm, Aes256Gcm, Nonce, gcm::*},
};
use rind_test_support::vectors::*;

fn iv(iv: &[u8]) -> Iv<'_> {
    Iv::assume_unique_for_key(iv).unwrap()
}

#[test]
fn acvp() {
    for name in ["ACVP-AES-GCM-1.0", "ACVP-AES-GMAC-1.0"] {
        for group in rind_test_support::vectors::acvp(name) {
            assert_eq!(group.str("ivGen"), "external");
            let tag_len = match group.int("tagLen") {
                128 => TagLength::Full,
                32 => TagLength::Truncated32,
                other => panic!("unexpected tag length {other}"),
            };
            for test in group.tests() {
                let key = test.hex("key");
                let (iv_bytes, aad) = (test.hex("iv"), test.hex("aad"));
                let (pt, ct, tag) = (test.hex("pt"), test.hex("ct"), test.hex("tag"));
                match group.str("direction") {
                    "encrypt" => {
                        let mut text = pt;
                        let sealed = seal(&key, tag_len, &iv_bytes, &aad, &mut text);
                        assert_eq!((text, sealed), (ct, tag));
                    }
                    "decrypt" => {
                        let mut text = ct;
                        let opened = open(&key, &iv_bytes, &aad, &tag, &mut text);
                        match test.flag("testPassed") {
                            true => {
                                opened.unwrap();
                                assert_eq!(text, pt);
                            }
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

/// Runs `$body` with `$key` the AES-GCM key of `$bytes`' length.
macro_rules! with_key {
    ($bytes:expr, $tag_len:expr, $key:ident => $body:expr) => {
        match $bytes.len() {
            16 => {
                let $key = Key::<Aes128Gcm>::new($bytes.try_into().unwrap(), $tag_len);
                $body
            }
            24 => {
                let $key = Key::<Aes192Gcm>::new($bytes.try_into().unwrap(), $tag_len);
                $body
            }
            32 => {
                let $key = Key::<Aes256Gcm>::new($bytes.try_into().unwrap(), $tag_len);
                $body
            }
            len => panic!("unexpected AES key length {len}"),
        }
    };
}

fn seal(key: &[u8], tag_len: TagLength, iv_: &[u8], aad: &[u8], text: &mut [u8]) -> Vec<u8> {
    with_key!(key, tag_len, key => {
        let tag = key.seal_in_place_separate_tag(iv(iv_), &[aad], text).unwrap();
        tag.as_ref().to_vec()
    })
}

fn open(key: &[u8], iv: &[u8], aad: &[u8], tag: &[u8], text: &mut [u8]) -> Result<(), Error> {
    with_key!(key, tag_length(tag.len()), key => {
        key.open_in_place_separate_tag(iv, &[aad], tag, text).map(|_| ())
    })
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
                    let tag_len = tag_length(want.len());
                    let tag = seal(&self.key, tag_len, &self.iv, &self.aad, &mut self.pt);
                    assert_eq!(self.pt, self.ct);
                    assert_eq!(tag, want);
                }
                "FAIL" | "PT" => {
                    let result = open(&self.key, &self.iv, &self.aad, &self.tag, &mut self.ct);
                    match name {
                        "PT" => {
                            result.unwrap();
                            assert_eq!(self.ct, value.bytes());
                        }
                        _ => assert_eq!(result, Err(Error::DecryptFailed)),
                    }
                }
                _ => todo!("unhandled value {name} = {value:?}"),
            }
        }
    }

    for file in ["gcmDecrypt128", "gcmDecrypt192", "gcmDecrypt256"] {
        process_cavp(
            &format!("vectors/cavp/gcm/{file}.rsp"),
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
        process_cavp(&format!("vectors/cavp/gcm/{file}.rsp"), &mut state);
    }
}

// A 96-bit IV and full tag are `aead::Key`'s, and each shorter tag is
// their prefix, appended or separate.
#[test]
fn tags_are_prefixes() {
    let raw = [9u8; 16];
    let mut want = b"message".to_vec();
    rind::aead::Key::<Aes128Gcm>::new(&raw)
        .seal_in_place_append_tag(Nonce::assume_unique_for_key([3; 12]), &[b"aad"], &mut want)
        .unwrap();

    for (_, tag_len) in TAG_LENGTHS {
        let key = Key::<Aes128Gcm>::new(&raw, tag_len);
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
            key.open_in_place(&[3; 12], &[b"aad"], &mut opened).unwrap(),
            b"message"
        );
    }
}

#[test]
fn refuses_malformed_input() {
    // An empty IV, for which GCM is undefined, sealing or opening.
    assert_eq!(
        Iv::assume_unique_for_key(&[]).err(),
        Some(Error::WrongLength)
    );

    for (_, tag_len) in TAG_LENGTHS {
        let key = Key::<Aes256Gcm>::new(&[1; 32], tag_len);
        let len = key.tag_len();

        let mut msg = [5u8; 20];

        let empty_iv = key.open_in_place(&[], &[], &mut msg).err();
        assert_eq!(empty_iv, Some(Error::WrongLength));
        for aad in [&[][..], &[&b"one"[..]], &[b"two", b"parts"]] {
            let empty_iv = key.open_in_place_separate_tag(&[], aad, &[0; 16][..len], &mut msg);
            assert_eq!(empty_iv.err(), Some(Error::WrongLength));
        }
        assert_eq!(msg, [5; 20]);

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
