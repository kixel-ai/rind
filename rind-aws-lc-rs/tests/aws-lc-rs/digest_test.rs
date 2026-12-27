// Copyright 2015-2017 Brian Smith.
// SPDX-License-Identifier: ISC
// Modifications copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
// SPDX-License-Identifier: Apache-2.0 OR ISC

use aws_lc_rs::digest;

use crate::{test, test_file};

/// Test vectors from `BoringSSL`, `Go`, and other sources.
#[test]
fn digest_misc() {
    run_digest_misc_test(test_file!("data/digest_tests.txt"));
}

fn run_digest_misc_test(test_file: test::File) {
    test::run(test_file, |section, test_case| {
        assert_eq!(section, "");
        let digest_alg = test_case.consume_digest_alg("Hash");
        let input = test_case.consume_bytes("Input");
        let repeat = test_case.consume_usize("Repeat");
        let expected = test_case.consume_bytes("Output");
        // rind-aws-lc-rs: rind offers no SHA-224.
        let Some(digest_alg) = digest_alg else {
            return Ok(());
        };

        let mut ctx = digest::Context::new(digest_alg);
        let mut data = Vec::new();
        for _ in 0..repeat {
            ctx.update(&input);
            data.extend(&input);
        }
        let actual_from_chunks = ctx.finish();
        assert_eq!(&expected, &actual_from_chunks.as_ref());

        let actual_from_one_shot = digest::digest(digest_alg, &data);
        assert_eq!(&expected, &actual_from_one_shot.as_ref());

        Ok(())
    });
}

mod digest_shavs {
    use aws_lc_rs::digest;

    use crate::test;

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum TestType {
        Fips202,
        Fips180_4,
    }

    fn run_known_answer_test(
        digest_alg: &'static digest::Algorithm,
        test_file: test::File,
        test_type: TestType,
    ) {
        let section_name = &match test_type {
            TestType::Fips180_4 => format!("L = {}", digest_alg.output_len),
            TestType::Fips202 => format!("L = {}", 8 * digest_alg.output_len),
        };
        test::run(test_file, |section, test_case| {
            assert_eq!(section_name, section);
            let len_bits = test_case.consume_usize("Len");

            let mut msg = test_case.consume_bytes("Msg");
            // The "msg" field contains the dummy value "00" when the
            // length is zero.
            if len_bits == 0 {
                assert_eq!(msg, &[0u8]);
                msg.clear();
            }
            assert_eq!(msg.len().checked_mul(8).unwrap(), len_bits);
            let expected = test_case.consume_bytes("MD");
            let actual = digest::digest(digest_alg, &msg);
            assert_eq!(&expected, &actual.as_ref());

            Ok(())
        });
    }

    // rind-aws-lc-rs: read when the test runs rather than built in, since
    // the vectors are not part of the published crate.
    fn vectors(name: &'static str) -> test::File<'static> {
        use std::io::Read;

        let path = format!("{}/../thirdparty/{name}.zst", env!("CARGO_MANIFEST_DIR"));
        let file = std::fs::File::open(&path).unwrap_or_else(|e| panic!("{path}: {e}"));
        let mut decoder = ruzstd::decoding::StreamingDecoder::new(std::io::BufReader::new(file))
            .unwrap_or_else(|e| panic!("{path}: {e}"));
        let mut contents = String::new();
        decoder
            .read_to_string(&mut contents)
            .unwrap_or_else(|e| panic!("{path}: {e}"));
        test::File {
            file_name: name,
            contents: Box::leak(contents.into_boxed_str()),
        }
    }

    macro_rules! shavs_tests {
        // rind-aws-lc-rs: the vectors are rind's copies of the same files, in
        // `thirdparty/$dir`.
        ( $dir:literal, $file_name:ident, $algorithm_name:ident, $test_type:expr ) => {
            #[allow(non_snake_case)]
            mod $algorithm_name {
                use aws_lc_rs::digest;

                use super::{
                    TestType, run_known_answer_test, run_monte_carlo_fips_180_4_test,
                    run_monte_carlo_fips_202_test,
                };

                #[test]
                fn short_msg_known_answer_test() {
                    run_known_answer_test(
                        &digest::$algorithm_name,
                        super::vectors(concat!($dir, stringify!($file_name), "ShortMsg.rsp")),
                        $test_type,
                    );
                }
                #[test]
                fn long_msg_known_answer_test() {
                    run_known_answer_test(
                        &digest::$algorithm_name,
                        super::vectors(concat!($dir, stringify!($file_name), "LongMsg.rsp")),
                        $test_type,
                    );
                }

                #[test]
                fn monte_carlo_test() {
                    if $test_type == TestType::Fips180_4 {
                        run_monte_carlo_fips_180_4_test(
                            &digest::$algorithm_name,
                            super::vectors(concat!($dir, stringify!($file_name), "Monte.rsp")),
                        );
                    } else {
                        run_monte_carlo_fips_202_test(
                            &digest::$algorithm_name,
                            super::vectors(concat!($dir, stringify!($file_name), "Monte.rsp")),
                        );
                    }
                }
            }
        };
    }

    #[allow(clippy::cast_sign_loss)]
    fn run_monte_carlo_fips_180_4_test(
        digest_alg: &'static digest::Algorithm,
        test_file: test::File,
    ) {
        let section_name = format!("L = {}", digest_alg.output_len);

        let mut expected_count: isize = -1;
        let mut seed = Vec::with_capacity(digest_alg.output_len);

        test::run(test_file, |section, test_case| {
            assert_eq!(section_name, section);

            if expected_count == -1 {
                seed.extend(test_case.consume_bytes("Seed"));
                expected_count = 0;
                return Ok(());
            }

            assert!(expected_count >= 0);
            let actual_count = test_case.consume_usize("COUNT");
            assert_eq!(expected_count as usize, actual_count);
            expected_count += 1;

            let expected_md = test_case.consume_bytes("MD");

            let mut mds = Vec::with_capacity(4);
            mds.push(seed.clone());
            mds.push(seed.clone());
            mds.push(seed.clone());
            for _ in 0..1000 {
                let mut ctx = digest::Context::new(digest_alg);
                ctx.update(&mds[0]);
                ctx.update(&mds[1]);
                ctx.update(&mds[2]);
                let md_i = ctx.finish();
                #[allow(let_underscore_drop)]
                let _: Vec<u8> = mds.remove(0);
                mds.push(Vec::from(md_i.as_ref()));
            }
            let md_j = mds.last().unwrap();
            assert_eq!(&expected_md, md_j);
            seed.clone_from(md_j);

            Ok(())
        });

        assert_eq!(expected_count, 100);
    }

    #[allow(clippy::cast_sign_loss)]
    fn run_monte_carlo_fips_202_test(
        digest_alg: &'static digest::Algorithm,
        test_file: test::File,
    ) {
        let section_name = format!("L = {}", 8 * digest_alg.output_len);

        let mut expected_count: isize = -1;
        let mut seed = Vec::with_capacity(digest_alg.output_len);

        test::run(test_file, |section, test_case| {
            assert_eq!(section_name, section);

            if expected_count == -1 {
                seed.extend(test_case.consume_bytes("Seed"));
                expected_count = 0;
                return Ok(());
            }

            assert!(expected_count >= 0);
            let actual_count = test_case.consume_usize("COUNT");
            assert_eq!(expected_count as usize, actual_count);
            expected_count += 1;

            let expected_md = test_case.consume_bytes("MD");

            let mut prev_md = seed.clone();
            for _ in 0..1000 {
                let mut ctx = digest::Context::new(digest_alg);
                ctx.update(&prev_md);
                prev_md = Vec::from(ctx.finish().as_ref());
            }

            assert_eq!(&expected_md, &prev_md);
            seed = prev_md;

            Ok(())
        });

        assert_eq!(expected_count, 100);
    }

    shavs_tests!(
        "cavp-sha1/",
        SHA1,
        SHA1_FOR_LEGACY_USE_ONLY,
        TestType::Fips180_4
    );
    shavs_tests!("vectors/cavp/sha2/", SHA256, SHA256, TestType::Fips180_4);
    shavs_tests!("vectors/cavp/sha2/", SHA384, SHA384, TestType::Fips180_4);
    shavs_tests!("vectors/cavp/sha2/", SHA512, SHA512, TestType::Fips180_4);
    shavs_tests!("vectors/cavp/sha3/", SHA3_256, SHA3_256, TestType::Fips202);
    shavs_tests!("vectors/cavp/sha3/", SHA3_384, SHA3_384, TestType::Fips202);
    shavs_tests!("vectors/cavp/sha3/", SHA3_512, SHA3_512, TestType::Fips202);
}

// rind-aws-lc-rs: without upstream's tests of every three-part split and of 8 GiB
// messages. rind-tests checks split updates against one-shot digests, and SHA-2
// on ACVP's messages of up to 8 GiB.

#[test]
fn test_fmt_algorithm() {
    assert_eq!("SHA1", &format!("{:?}", digest::SHA1_FOR_LEGACY_USE_ONLY));
    assert_eq!("SHA256", &format!("{:?}", digest::SHA256));
    assert_eq!("SHA384", &format!("{:?}", digest::SHA384));
    assert_eq!("SHA512", &format!("{:?}", digest::SHA512));
    assert_eq!("SHA512_256", &format!("{:?}", digest::SHA512_256));
}

#[test]
fn digest_test_fmt() {
    assert_eq!(
        "SHA1:b7e23ec29af22b0b4e41da31e868d57226121c84",
        &format!(
            "{:?}",
            digest::digest(&digest::SHA1_FOR_LEGACY_USE_ONLY, b"hello, world")
        )
    );
    assert_eq!(
        "SHA256:09ca7e4eaa6e8ae9c7d261167129184883644d\
         07dfba7cbfbc4c8a2e08360d5b",
        &format!("{:?}", digest::digest(&digest::SHA256, b"hello, world"))
    );
    assert_eq!(
        "SHA384:1fcdb6059ce05172a26bbe2a3ccc88ed5a8cd5\
         fc53edfd9053304d429296a6da23b1cd9e5c9ed3bb34f0\
         0418a70cdb7e",
        &format!("{:?}", digest::digest(&digest::SHA384, b"hello, world"))
    );
    assert_eq!(
        "SHA512:8710339dcb6814d0d9d2290ef422285c9322b7\
         163951f9a0ca8f883d3305286f44139aa374848e4174f5\
         aada663027e4548637b6d19894aec4fb6c46a139fbf9",
        &format!("{:?}", digest::digest(&digest::SHA512, b"hello, world"))
    );

    assert_eq!(
        "SHA512_256:11f2c88c04f0a9c3d0970894ad2472505e\
         0bc6e8c7ec46b5211cd1fa3e253e62",
        &format!("{:?}", digest::digest(&digest::SHA512_256, b"hello, world"))
    );
}
