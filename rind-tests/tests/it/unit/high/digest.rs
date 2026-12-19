// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use rind::digest::{legacy::*, *};

use crate::unit::ct;
use crate::vectors::*;

#[test]
fn acvp_sha256() {
    acvp_hash("SHA2-256-1.0", &SHA256);
}

#[test]
fn acvp_sha384() {
    acvp_hash("SHA2-384-1.0", &SHA384);
}

#[test]
fn acvp_sha512() {
    acvp_hash("SHA2-512-1.0", &SHA512);
}

#[test]
fn acvp_sha512_256() {
    acvp_hash("SHA2-512-256-1.0", &SHA512_256);
}

#[test]
fn acvp_sha3_256() {
    acvp_hash("SHA3-256-2.0", &SHA3_256);
}

#[test]
fn acvp_sha3_384() {
    acvp_hash("SHA3-384-2.0", &SHA3_384);
}

#[test]
fn acvp_sha3_512() {
    acvp_hash("SHA3-512-2.0", &SHA3_512);
}

/// Runs an ACVP hash set: its messages, its Monte Carlo test, and, under
/// SLOW_TESTS, its messages of 1 to 8 GiB.
fn acvp_hash(name: &str, algorithm: &'static Algorithm) {
    for group in acvp(name) {
        for test in group.tests() {
            let len = test.int("len") / 8;
            match group.str("testType") {
                "AFT" => {
                    let msg = test.hex("msg");
                    assert_eq!(digest(algorithm, &msg[..len]).as_ref(), test.hex("md"));
                }
                "MCT" => acvp_hash_mct(algorithm, name.starts_with("SHA3"), &group, test),
                "LDT" if std::env::var_os("SLOW_TESTS").is_some() => {
                    let large = &test["largeMsg"];
                    assert_eq!(large.str("expansionTechnique"), "repeating");
                    let content = large.hex("content");
                    let chunk = content.repeat((1 << 20) / content.len());
                    // Up to 8 GiB, more than a 32-bit `usize` holds.
                    let full_len = large["fullLength"].as_u64().unwrap() / 8;
                    let chunk_len = chunk.len() as u64;
                    assert_eq!(full_len % chunk_len, 0);
                    let mut ctx = Context::new(algorithm);
                    for _ in 0..full_len / chunk_len {
                        ctx.update(&chunk);
                    }
                    assert_eq!(ctx.finish().as_ref(), test.hex("md"));
                }
                "LDT" => {}
                other => panic!("unexpected test type {other}"),
            }
        }
    }
}

/// The ACVP SHA specification's Monte Carlo tests: SHA-2 hashes the last
/// three digests together, in the alternate version cut or zero-padded to
/// the seed's length, and SHA-3 hashes the last digest alone.
fn acvp_hash_mct(
    algorithm: &'static Algorithm,
    sha3: bool,
    group: &serde_json::Value,
    test: &serde_json::Value,
) {
    let seed_len = test.int("len") / 8;
    let alternate = match group.str("mctVersion") {
        "standard" => false,
        "alternate" if !sha3 => true,
        other => panic!("unexpected Monte Carlo version {other}"),
    };
    let mut seed = test.hex("msg");
    for result in test["resultsArray"].as_array().unwrap() {
        if sha3 {
            for _ in 0..1000 {
                seed = digest(algorithm, &seed).as_ref().to_vec();
            }
        } else {
            let mut last = [seed.clone(), seed.clone(), seed];
            for _ in 0..1000 {
                let mut msg = last.concat();
                if alternate {
                    msg.resize(seed_len, 0);
                }
                last = [
                    last[1].clone(),
                    last[2].clone(),
                    digest(algorithm, &msg).as_ref().to_vec(),
                ];
            }
            let [_, _, md] = last;
            seed = md;
        }
        assert_eq!(seed, result.hex("md"));
    }
}

#[test]
fn secret_message() {
    // Under `admin/ctgrind`, nothing may branch on or index by the
    // message, which ends in a partial block of each hash. 31-byte
    // updates copy into the buffer in every lane size, from offsets 0
    // and 31, as well as filling blocks.
    for algorithm in [
        &MD5,
        &SHA1,
        &SHA256,
        &SHA384,
        &SHA512,
        &SHA512_256,
        &SHA3_256,
        &SHA3_384,
        &SHA3_512,
    ] {
        let mut message = [0xa5; 300];
        let wanted = digest(algorithm, &message);

        ct::secret_slice(&mut message);
        let mut ctx = Context::new(algorithm);
        ctx.update(&message[..100]);
        ctx.update(&message[100..]);
        let got = ct::into_public(ctx.finish_reset());
        assert_eq!(got.as_ref(), wanted.as_ref());
        for chunk in message.chunks(31) {
            ctx.update(chunk);
        }
        let got = ct::into_public(ctx.finish());
        assert_eq!(got.as_ref(), wanted.as_ref());
        let got = ct::into_public(digest(algorithm, &message));
        assert_eq!(got.as_ref(), wanted.as_ref());
    }
}

fn is_sha3(algorithm: &Algorithm) -> bool {
    [&SHA3_256, &SHA3_384, &SHA3_512]
        .iter()
        .any(|&a| core::ptr::eq(a, algorithm))
}

// CAVP's `[L = n]` header gives only the output length, which SHA-256
// and SHA-512/256 share, so each file names its algorithm. SHA-3's files
// give it in bits, the others in bytes.
fn check_meta(algorithm: &Algorithm, meta: &str) {
    let len = match is_sha3(algorithm) {
        true => algorithm.output_len() * 8,
        false => algorithm.output_len(),
    };
    assert_eq!(meta, format!("L = {len}"));
}

#[test]
fn cavp() {
    #[derive(Debug)]
    struct Cavp {
        algorithm: &'static Algorithm,
        message: Vec<u8>,
        message_bytes: usize,
    }

    impl CavpSink for Cavp {
        fn on_meta(&mut self, meta: &str) {
            check_meta(self.algorithm, meta);
        }

        fn on_value(&mut self, name: &str, value: Value<'_>) {
            match name {
                "Len" => self.message_bytes = (value.int() / 8) as usize,
                "Msg" => {
                    self.message = value.bytes();
                    self.message.truncate(self.message_bytes);
                }
                "MD" => {
                    let digest = digest(self.algorithm, &self.message);
                    assert_eq!(digest.as_ref(), value.bytes());
                }
                _ => todo!("{self:?} value {name} = {value:?}"),
            }
        }
    }

    for (file, algorithm) in [
        ("../thirdparty/cavp-sha1/SHA1ShortMsg.rsp", &SHA1),
        ("../thirdparty/cavp-sha1/SHA1LongMsg.rsp", &SHA1),
        (
            "../thirdparty/vectors/cavp/sha2/SHA256ShortMsg.rsp",
            &SHA256,
        ),
        ("../thirdparty/vectors/cavp/sha2/SHA256LongMsg.rsp", &SHA256),
        (
            "../thirdparty/vectors/cavp/sha2/SHA384ShortMsg.rsp",
            &SHA384,
        ),
        ("../thirdparty/vectors/cavp/sha2/SHA384LongMsg.rsp", &SHA384),
        (
            "../thirdparty/vectors/cavp/sha2/SHA512ShortMsg.rsp",
            &SHA512,
        ),
        ("../thirdparty/vectors/cavp/sha2/SHA512LongMsg.rsp", &SHA512),
        (
            "../thirdparty/vectors/cavp/sha2/SHA512_256ShortMsg.rsp",
            &SHA512_256,
        ),
        (
            "../thirdparty/vectors/cavp/sha2/SHA512_256LongMsg.rsp",
            &SHA512_256,
        ),
        (
            "../thirdparty/vectors/cavp/sha3/SHA3_256ShortMsg.rsp",
            &SHA3_256,
        ),
        (
            "../thirdparty/vectors/cavp/sha3/SHA3_256LongMsg.rsp",
            &SHA3_256,
        ),
        (
            "../thirdparty/vectors/cavp/sha3/SHA3_384ShortMsg.rsp",
            &SHA3_384,
        ),
        (
            "../thirdparty/vectors/cavp/sha3/SHA3_384LongMsg.rsp",
            &SHA3_384,
        ),
        (
            "../thirdparty/vectors/cavp/sha3/SHA3_512ShortMsg.rsp",
            &SHA3_512,
        ),
        (
            "../thirdparty/vectors/cavp/sha3/SHA3_512LongMsg.rsp",
            &SHA3_512,
        ),
    ] {
        process_cavp(
            file,
            &mut Cavp {
                algorithm,
                message: Vec::new(),
                message_bytes: 0,
            },
        );
    }
}

// RFC 1321's test suite, as no CAVP or Wycheproof vectors cover MD5.
#[test]
fn rfc1321() {
    for (message, wanted) in [
        ("", "d41d8cd98f00b204e9800998ecf8427e"),
        ("a", "0cc175b9c0f1b6a831c399e269772661"),
        ("abc", "900150983cd24fb0d6963f7d28e17f72"),
        ("message digest", "f96b697d7cb7938d525a2f31aaf161d0"),
        (
            "abcdefghijklmnopqrstuvwxyz",
            "c3fcd3d76192e4007dfb496cca67e13b",
        ),
        (
            "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789",
            "d174ab98d277d9f5a5611c2c9f419d9f",
        ),
        (
            "12345678901234567890123456789012345678901234567890123456789012345678901234567890",
            "57edf4a22be3c955ac49da2e2107b67a",
        ),
    ] {
        let got = digest(&MD5, message.as_bytes());
        assert_eq!(got.as_ref(), hex::decode(wanted).unwrap(), "{message:?}");
    }
}

#[test]
fn finish_matches_one_shot() {
    let finish: fn(Context) -> Digest = Context::finish;
    for algorithm in [
        &MD5,
        &SHA1,
        &SHA256,
        &SHA384,
        &SHA512,
        &SHA512_256,
        &SHA3_256,
        &SHA3_384,
        &SHA3_512,
    ] {
        let mut ctx = Context::new(algorithm);
        let empty = digest(algorithm, &[]);
        assert_eq!(finish(ctx.clone()).as_ref(), empty.as_ref());
        assert_eq!(ctx.finish_reset().as_ref(), empty.as_ref());
        for message in [&[0x61u8; 3][..], &[0x62; 300], &[], &[0x63; 128]] {
            ctx.update(message);
            let expected = digest(algorithm, message);
            assert_eq!(ctx.clone().finish().as_ref(), expected.as_ref());
            assert_eq!(
                ctx.finish_reset().as_ref(),
                expected.as_ref(),
                "{algorithm:?}, {} bytes",
                message.len()
            );
        }
    }
}

#[test]
fn cavp_monte_carlo() {
    #[derive(Debug)]
    struct Cavp {
        algorithm: &'static Algorithm,
        seed: Vec<u8>,
    }

    impl CavpSink for Cavp {
        fn on_meta(&mut self, meta: &str) {
            check_meta(self.algorithm, meta);
        }

        fn on_value(&mut self, name: &str, value: Value<'_>) {
            match name {
                "Seed" => self.seed = value.bytes(),
                "COUNT" => {}
                "MD" => {
                    self.seed = match is_sha3(self.algorithm) {
                        true => sha3_monte_carlo_1000(self.algorithm, &self.seed),
                        false => monte_carlo_1000(self.algorithm, &self.seed),
                    };
                    assert_eq!(self.seed, value.bytes());
                }
                _ => todo!("{self:?} value {name} = {value:?}"),
            }
        }
    }

    fn monte_carlo_1000(algorithm: &'static Algorithm, seed: &[u8]) -> Vec<u8> {
        let mut window = [seed.to_vec(), seed.to_vec(), seed.to_vec()];
        for _ in 0..1000 {
            let mut ctx = Context::new(algorithm);
            ctx.update(&window[0]);
            ctx.update(&window[1]);
            ctx.update(&window[2]);
            let r = ctx.finish();
            window.rotate_left(1);
            window[2].copy_from_slice(r.as_ref());
        }
        window[2].clone()
    }

    // SHA3VS hashes each digest alone, rather than the last three.
    fn sha3_monte_carlo_1000(algorithm: &'static Algorithm, seed: &[u8]) -> Vec<u8> {
        let mut md = seed.to_vec();
        for _ in 0..1000 {
            md = digest(algorithm, &md).as_ref().to_vec();
        }
        md
    }

    if std::env::var_os("SLOW_TESTS").is_some() {
        for (file, algorithm) in [
            ("../thirdparty/cavp-sha1/SHA1Monte.rsp", &SHA1),
            ("../thirdparty/vectors/cavp/sha2/SHA256Monte.rsp", &SHA256),
            ("../thirdparty/vectors/cavp/sha2/SHA384Monte.rsp", &SHA384),
            ("../thirdparty/vectors/cavp/sha2/SHA512Monte.rsp", &SHA512),
            (
                "../thirdparty/vectors/cavp/sha2/SHA512_256Monte.rsp",
                &SHA512_256,
            ),
            (
                "../thirdparty/vectors/cavp/sha3/SHA3_256Monte.rsp",
                &SHA3_256,
            ),
            (
                "../thirdparty/vectors/cavp/sha3/SHA3_384Monte.rsp",
                &SHA3_384,
            ),
            (
                "../thirdparty/vectors/cavp/sha3/SHA3_512Monte.rsp",
                &SHA3_512,
            ),
        ] {
            process_cavp(
                file,
                &mut Cavp {
                    algorithm,
                    seed: Vec::new(),
                },
            );
        }
    }
}

#[test]
fn algorithms_are_distinct() {
    crate::unit::assert_distinct(&[
        &MD5,
        &SHA1,
        &SHA256,
        &SHA384,
        &SHA512,
        &SHA512_256,
        &SHA3_256,
        &SHA3_384,
        &SHA3_512,
    ]);
}
