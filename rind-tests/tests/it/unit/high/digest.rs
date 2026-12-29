// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use rind::digest::{
    Algorithm, Context, Digest, Sha3_256, Sha3_384, Sha3_512, Sha256, Sha384, Sha512, Sha512_256,
    digest,
    legacy::{Md5, Sha1},
};
use rind_test_support::vectors::*;

use crate::unit::ct;

#[test]
fn acvp_sha256() {
    acvp_hash::<Sha256>("SHA2-256-1.0");
}

#[test]
fn acvp_sha384() {
    acvp_hash::<Sha384>("SHA2-384-1.0");
}

#[test]
fn acvp_sha512() {
    acvp_hash::<Sha512>("SHA2-512-1.0");
}

#[test]
fn acvp_sha512_256() {
    acvp_hash::<Sha512_256>("SHA2-512-256-1.0");
}

#[test]
fn acvp_sha3_256() {
    acvp_hash::<Sha3_256>("SHA3-256-2.0");
}

#[test]
fn acvp_sha3_384() {
    acvp_hash::<Sha3_384>("SHA3-384-2.0");
}

#[test]
fn acvp_sha3_512() {
    acvp_hash::<Sha3_512>("SHA3-512-2.0");
}

/// Runs an ACVP hash set: its messages, its Monte Carlo test, and, under
/// SLOW_TESTS, its messages of 1 to 8 GiB.
fn acvp_hash<H: Algorithm>(name: &str) {
    for group in acvp(name) {
        for test in group.tests() {
            let len = test.int("len") / 8;
            match group.str("testType") {
                "AFT" => {
                    let msg = test.hex("msg");
                    assert_eq!(digest::<H>(&msg[..len]).as_ref(), test.hex("md"));
                }
                "MCT" => acvp_hash_mct::<H>(name.starts_with("SHA3"), &group, test),
                "LDT" if std::env::var_os("SLOW_TESTS").is_some() => {
                    let large = &test["largeMsg"];
                    assert_eq!(large.str("expansionTechnique"), "repeating");
                    let content = large.hex("content");
                    let chunk = content.repeat((1 << 20) / content.len());
                    // Up to 8 GiB, more than a 32-bit `usize` holds.
                    let full_len = large["fullLength"].as_u64().unwrap() / 8;
                    let chunk_len = chunk.len() as u64;
                    assert_eq!(full_len % chunk_len, 0);
                    let mut ctx = Context::<H>::new();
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
fn acvp_hash_mct<H: Algorithm>(sha3: bool, group: &serde_json::Value, test: &serde_json::Value) {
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
                seed = digest::<H>(&seed).as_ref().to_vec();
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
                    digest::<H>(&msg).as_ref().to_vec(),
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
    fn check<H: Algorithm>() {
        let mut message = [0xa5; 300];
        let wanted = digest::<H>(&message);

        ct::secret_slice(&mut message);
        let mut ctx = Context::<H>::new();
        ctx.update(&message[..100]);
        ctx.update(&message[100..]);
        let snapshot = ct::into_public(ctx.fork_finish());
        assert_eq!(snapshot.as_ref(), wanted.as_ref());
        let got = ct::into_public(ctx.finish_reset());
        assert_eq!(got.as_ref(), wanted.as_ref());
        for chunk in message.chunks(31) {
            ctx.update(chunk);
        }
        let got = ct::into_public(ctx.finish());
        assert_eq!(got.as_ref(), wanted.as_ref());
        let got = ct::into_public(digest::<H>(&message));
        assert_eq!(got.as_ref(), wanted.as_ref());
    }
    check::<Md5>();
    check::<Sha1>();
    check::<Sha256>();
    check::<Sha384>();
    check::<Sha512>();
    check::<Sha512_256>();
    check::<Sha3_256>();
    check::<Sha3_384>();
    check::<Sha3_512>();
}

fn check_sha1_meta(meta: &str) {
    assert_eq!(meta, format!("L = {}", Sha1::OUTPUT_LEN));
}

// SHA-1 alone, whose only NIST vectors these are: ACVP's cover the others.
#[test]
fn cavp() {
    #[derive(Debug, Default)]
    struct Cavp {
        message: Vec<u8>,
        message_bytes: usize,
    }

    impl CavpSink for Cavp {
        fn on_meta(&mut self, meta: &str) {
            check_sha1_meta(meta);
        }

        fn on_value(&mut self, name: &str, value: Value<'_>) {
            match name {
                "Len" => self.message_bytes = (value.int() / 8) as usize,
                "Msg" => {
                    self.message = value.bytes();
                    self.message.truncate(self.message_bytes);
                }
                "MD" => assert_eq!(digest::<Sha1>(&self.message).as_ref(), value.bytes()),
                _ => todo!("{self:?} value {name} = {value:?}"),
            }
        }
    }

    for file in ["cavp-sha1/SHA1ShortMsg.rsp", "cavp-sha1/SHA1LongMsg.rsp"] {
        process_cavp(file, &mut Cavp::default());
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
        let got = digest::<Md5>(message.as_bytes());
        assert_eq!(got.as_ref(), hex::decode(wanted).unwrap(), "{message:?}");
    }
}

#[test]
fn finish_matches_one_shot() {
    fn check<H: Algorithm>() {
        let mut ctx = Context::<H>::new();
        let finish: fn(Context<H>) -> Digest<H> = Context::finish;
        let empty = digest::<H>(&[]);
        assert_eq!(finish(ctx.clone()).as_ref(), empty.as_ref());
        assert_eq!(ctx.finish_reset().as_ref(), empty.as_ref());
        for message in [&[0x61u8; 3][..], &[0x62; 300], &[], &[0x63; 128]] {
            let (prefix, rest) = message.split_at(message.len() / 2);
            ctx.update(prefix);
            assert_eq!(ctx.fork_finish().as_ref(), digest::<H>(prefix).as_ref());
            ctx.update(rest);
            let expected = digest::<H>(message);
            assert_eq!(ctx.clone().finish().as_ref(), expected.as_ref());
            assert_eq!(
                ctx.finish_reset().as_ref(),
                expected.as_ref(),
                "{ctx:?}, {} bytes",
                message.len()
            );
        }
    }
    check::<Md5>();
    check::<Sha1>();
    check::<Sha256>();
    check::<Sha384>();
    check::<Sha512>();
    check::<Sha512_256>();
    check::<Sha3_256>();
    check::<Sha3_384>();
    check::<Sha3_512>();
}

#[test]
fn cavp_monte_carlo() {
    #[derive(Debug, Default)]
    struct Cavp {
        seed: Vec<u8>,
    }

    impl CavpSink for Cavp {
        fn on_meta(&mut self, meta: &str) {
            check_sha1_meta(meta);
        }

        fn on_value(&mut self, name: &str, value: Value<'_>) {
            match name {
                "Seed" => self.seed = value.bytes(),
                "COUNT" => {}
                "MD" => {
                    self.seed = monte_carlo_1000(&self.seed);
                    assert_eq!(self.seed, value.bytes());
                }
                _ => todo!("{self:?} value {name} = {value:?}"),
            }
        }
    }

    fn monte_carlo_1000(seed: &[u8]) -> Vec<u8> {
        let mut window = [seed.to_vec(), seed.to_vec(), seed.to_vec()];
        for _ in 0..1000 {
            let mut ctx = Context::<Sha1>::new();
            ctx.update(&window[0]);
            ctx.update(&window[1]);
            ctx.update(&window[2]);
            let r = ctx.finish();
            window.rotate_left(1);
            window[2].copy_from_slice(r.as_ref());
        }
        window[2].clone()
    }

    if std::env::var_os("SLOW_TESTS").is_some() {
        process_cavp("cavp-sha1/SHA1Monte.rsp", &mut Cavp::default());
    }
}

#[test]
fn typed_outputs() {
    use core::panic::{RefUnwindSafe, UnwindSafe};
    fn generic<H: Algorithm>() {
        fn safe<T: UnwindSafe + RefUnwindSafe + Send + Sync>() {}
        safe::<Context<H>>();
        safe::<Digest<H>>();
        assert_eq!(size_of::<Digest<H>>(), H::OUTPUT_LEN);
        let d = digest::<H>(b"abc");
        assert_eq!(d.as_bytes().as_ref(), d.as_ref());
    }
    fn check<H: Algorithm<Output = [u8; N]>, const N: usize>() {
        generic::<H>();
        let _: &[u8; N] = digest::<H>(b"abc").as_bytes();
        assert_eq!(H::OUTPUT_LEN, N);
    }
    check::<Md5, 16>();
    check::<Sha1, 20>();
    check::<Sha256, 32>();
    check::<Sha384, 48>();
    check::<Sha512, 64>();
    check::<Sha512_256, 32>();
    check::<Sha3_256, 32>();
    check::<Sha3_384, 48>();
    check::<Sha3_512, 64>();
}
