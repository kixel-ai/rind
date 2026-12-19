// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use rind::{
    Error,
    hmac::{legacy::*, *},
};

use crate::vectors::*;

#[test]
fn acvp() {
    for (name, algorithm) in [
        ("HMAC-SHA-1-2.0", &HMAC_SHA1),
        ("HMAC-SHA2-256-2.0", &HMAC_SHA256),
        ("HMAC-SHA2-384-2.0", &HMAC_SHA384),
        ("HMAC-SHA2-512-2.0", &HMAC_SHA512),
    ] {
        for group in crate::vectors::acvp(name) {
            assert_eq!(group.str("testType"), "AFT");
            for test in group.tests() {
                let key = Key::new(algorithm, &test.hex("key"));
                let tag = sign(&key, &test.hex("msg"));
                assert_eq!(&tag.as_ref()[..test.int("macLen") / 8], test.hex("mac"));
            }
        }
    }
}

#[test]
fn sign_matches_one_shot() {
    let finish: fn(Context) -> Tag = Context::sign;
    for algorithm in ALGORITHMS {
        let key = Key::new(algorithm, b"key");
        let mut ctx = Context::with_key(&key);
        assert_eq!(finish(ctx.clone()).as_ref(), sign(&key, &[]).as_ref());
        assert_eq!(ctx.sign_reset().as_ref(), sign(&key, &[]).as_ref());
        for message in [&[0x61u8; 3][..], &[0x62; 300], &[], &[0x63; 128]] {
            ctx.update(message);
            let expected = sign(&key, message);
            assert_eq!(ctx.clone().sign().as_ref(), expected.as_ref());
            assert_eq!(
                ctx.sign_reset().as_ref(),
                expected.as_ref(),
                "{algorithm:?}, {} bytes",
                message.len()
            );
        }
    }
}

#[test]
fn verify_whole_tags_only() {
    for algorithm in ALGORITHMS {
        let key = Key::new(algorithm, b"key");
        let tag = sign(&key, b"message");
        assert_eq!(tag.as_ref().len(), algorithm.tag_len());
        assert_eq!(verify(&key, b"message", tag.as_ref()), Ok(()));

        let short = &tag.as_ref()[..algorithm.tag_len() - 1];
        assert_eq!(verify(&key, b"message", short), Err(Error::BadSignature));
        assert_eq!(verify(&key, b"message", &[]), Err(Error::BadSignature));
        let mut long = tag.as_ref().to_vec();
        long.push(0);
        assert_eq!(verify(&key, b"message", &long), Err(Error::BadSignature));
    }
}

#[test]
fn cavp() {
    #[derive(Debug, Default)]
    struct Cavp {
        algorithm: Option<&'static Algorithm>,
        key: Vec<u8>,
        message: Vec<u8>,
    }

    impl CavpSink for Cavp {
        fn on_meta(&mut self, meta: &str) {
            self.algorithm = match meta {
                "L=20" => Some(&HMAC_SHA1),
                // SHA-224, which rind does not offer.
                "L=28" => None,
                "L=32" => Some(&HMAC_SHA256),
                "L=48" => Some(&HMAC_SHA384),
                "L=64" => Some(&HMAC_SHA512),
                _ => panic!("unhandled {meta:?}"),
            };
        }

        fn on_value(&mut self, name: &str, value: Value<'_>) {
            match name {
                "Klen" | "Tlen" => {}
                "Count" => println!("  test {}", value.int()),
                "Key" => self.key = value.bytes(),
                "Msg" => self.message = value.bytes(),
                "Mac" => {
                    let Some(algorithm) = self.algorithm else {
                        return;
                    };
                    let tag = sign(&Key::new(algorithm, &self.key), &self.message);
                    // Most vectors truncate the tag.
                    let wanted = value.bytes();
                    assert_eq!(&tag.as_ref()[..wanted.len()], wanted);
                }
                _ => {
                    todo!("{self:?} value {name} = {value:?}");
                }
            }
        }
    }

    process_cavp(
        "../thirdparty/vectors/cavp/hmac/HMAC.rsp",
        &mut Cavp::default(),
    );
}

static ALGORITHMS: [&Algorithm; 4] = [&HMAC_SHA1, &HMAC_SHA256, &HMAC_SHA384, &HMAC_SHA512];
