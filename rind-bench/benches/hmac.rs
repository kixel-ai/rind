//! Each row keys HMAC per message, as a one-off MAC does; the `reused_key`
//! rows sign with a long-lived key, such as a STUN or SRTP session's.

mod common;
#[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
mod ossl_evp;

use std::hint::black_box;

use common::{Buf, Dit, HASH_SIZES, Size};

fn input(size: Size) -> Buf {
    size.zeros()
}

fn rind_input(size: Size) -> Dit<Buf> {
    Dit::hold(size.zeros())
}

/// The rows every HMAC hash has, keyed with `[0xff; $len]`. Its modules are
/// named after crates, so paths here start with `::`.
macro_rules! rows {
    ($ring:ident, $rind:path, $rustcrypto:ty, $vg:ty, $len:literal) => {
        const KEY: [u8; $len] = [0xff; $len];

        #[bench(args = HASH_SIZES, setup = input)]
        fn ring(input: &[u8]) {
            let mut ctx =
                ::ring::hmac::Context::with_key(&::ring::hmac::Key::new(::ring::hmac::$ring, &KEY));
            ctx.update(input);
            black_box(ctx.sign());
        }

        #[bench(args = HASH_SIZES, setup = input)]
        fn aws_lc_rs(input: &[u8]) {
            let mut ctx = ::aws_lc_rs::hmac::Context::with_key(&::aws_lc_rs::hmac::Key::new(
                ::aws_lc_rs::hmac::$ring,
                &KEY,
            ));
            ctx.update(input);
            black_box(ctx.sign());
        }

        #[bench(args = HASH_SIZES, setup = input)]
        fn rustcrypto(input: &[u8]) {
            use ::hmac::{KeyInit, Mac};
            let mut ctx = <$rustcrypto as KeyInit>::new_from_slice(&KEY).unwrap();
            ctx.update(input);
            black_box(ctx.finalize());
        }

        #[bench(args = HASH_SIZES, setup = rind_input)]
        fn rind(input: &Dit<Buf>) {
            black_box(::rind::hmac::sign(
                &::rind::hmac::Key::new(&$rind, &KEY),
                input,
            ));
        }

        /// The message, after checking verified-garbage's MAC of it matches
        /// rind's.
        fn vg_input(size: Size) -> Buf {
            let input = size.zeros();
            assert_eq!(
                ::verified_garbage::hmac::Hmac::<$vg>::mac(&KEY, &input).as_ref(),
                ::rind::hmac::sign(&::rind::hmac::Key::new(&$rind, &KEY), &input).as_ref()
            );
            input
        }

        #[bench(args = HASH_SIZES, setup = vg_input)]
        fn verified_garbage(input: &[u8]) {
            let mut ctx = ::verified_garbage::hmac::Hmac::<$vg>::new(&KEY);
            ctx.update(input);
            black_box(ctx.finalize());
        }

        mod ring {
            use swole::bench;

            use super::*;

            fn keyed(size: Size) -> (::ring::hmac::Key, Buf) {
                (
                    ::ring::hmac::Key::new(::ring::hmac::$ring, &KEY),
                    size.zeros(),
                )
            }

            #[bench(args = HASH_SIZES, setup = keyed)]
            fn reused_key((key, input): &(::ring::hmac::Key, Buf)) {
                black_box(::ring::hmac::sign(key, input));
            }
        }

        mod aws_lc_rs {
            use swole::bench;

            use super::*;

            fn keyed(size: Size) -> (::aws_lc_rs::hmac::Key, Buf) {
                (
                    ::aws_lc_rs::hmac::Key::new(::aws_lc_rs::hmac::$ring, &KEY),
                    size.zeros(),
                )
            }

            #[bench(args = HASH_SIZES, setup = keyed)]
            fn reused_key((key, input): &(::aws_lc_rs::hmac::Key, Buf)) {
                black_box(::aws_lc_rs::hmac::sign(key, input));
            }
        }

        mod rind {
            use swole::bench;

            use super::*;

            #[bench(args = HASH_SIZES, setup = rind_input)]
            fn streaming(input: &Dit<Buf>) {
                let key = ::rind::hmac::Key::new(&$rind, &KEY);
                let mut ctx = ::rind::hmac::Context::with_key(&key);
                ctx.update(input);
                black_box(ctx.sign());
            }

            fn keyed(size: Size) -> Dit<(::rind::hmac::Key, Buf)> {
                Dit::hold((::rind::hmac::Key::new(&$rind, &KEY), size.zeros()))
            }

            #[bench(args = HASH_SIZES, setup = keyed)]
            fn reused_key(keyed: &Dit<(::rind::hmac::Key, Buf)>) {
                let (key, input) = &**keyed;
                black_box(::rind::hmac::sign(key, input));
            }
        }

        mod rustcrypto {
            use ::hmac::{KeyInit, Mac};
            use swole::bench;

            use super::*;

            fn keyed(size: Size) -> ($rustcrypto, Buf) {
                (
                    <$rustcrypto as KeyInit>::new_from_slice(&KEY).unwrap(),
                    size.zeros(),
                )
            }

            #[bench(args = HASH_SIZES, setup = keyed)]
            fn reused_key((key, input): &($rustcrypto, Buf)) {
                let mut ctx = key.clone();
                ctx.update(input);
                black_box(ctx.finalize());
            }
        }

        // Its keyed state, cloned per message, is the key schedule reused.
        mod verified_garbage {
            use swole::bench;

            use super::*;

            fn keyed(size: Size) -> (::verified_garbage::hmac::Hmac<$vg>, Buf) {
                (
                    ::verified_garbage::hmac::Hmac::<$vg>::new(&KEY),
                    size.zeros(),
                )
            }

            #[bench(args = HASH_SIZES, setup = keyed)]
            fn reused_key((key, input): &(::verified_garbage::hmac::Hmac<$vg>, Buf)) {
                let mut ctx = key.clone();
                ctx.update(input);
                black_box(ctx.finalize());
            }
        }
    };
}

/// OpenSSL's one-shot and reused-key HMAC rows using a fetched `EVP_MAC` and
/// reused `EVP_MAC_CTX`, verified against `rind` on two consecutive calls in
/// setup.
#[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
macro_rules! openssl {
    ($digest:literal, $rind:path, $len:literal) => {
        fn openssl_oneshot(size: Size) -> (ossl_evp::Hmac, Buf) {
            let mut hmac = ossl_evp::Hmac::new($digest);
            let input = size.zeros();
            let expected = ::rind::hmac::sign(&::rind::hmac::Key::new(&$rind, &KEY), &input);
            assert_eq!(hmac.mac::<$len>(&KEY, &input), expected.as_ref());
            assert_eq!(hmac.mac::<$len>(&KEY, &input), expected.as_ref());
            (hmac, input)
        }

        #[bench(args = HASH_SIZES, setup = openssl_oneshot)]
        fn openssl((hmac, input): &mut (ossl_evp::Hmac, Buf)) -> [u8; $len] {
            hmac.mac::<$len>(&KEY, input)
        }

        mod openssl {
            use swole::bench;

            use super::*;

            fn keyed(size: Size) -> (ossl_evp::Hmac, Buf) {
                let mut hmac = ossl_evp::Hmac::new_keyed($digest, &KEY);
                let input = size.zeros();
                let expected = ::rind::hmac::sign(&::rind::hmac::Key::new(&$rind, &KEY), &input);
                assert_eq!(hmac.mac_reused::<$len>(&input), expected.as_ref());
                assert_eq!(hmac.mac_reused::<$len>(&input), expected.as_ref());
                (hmac, input)
            }

            #[bench(args = HASH_SIZES, setup = keyed)]
            fn reused_key((hmac, input): &mut (ossl_evp::Hmac, Buf)) -> [u8; $len] {
                hmac.mac_reused::<$len>(input)
            }
        }
    };
}

/// Graviola's row.
#[cfg(graviola)]
macro_rules! graviola {
    ($hash:ident) => {
        #[bench(args = HASH_SIZES, setup = input)]
        fn graviola(input: &[u8]) {
            let mut ctx = ::graviola::hashing::hmac::Hmac::<::graviola::hashing::$hash>::new(&KEY);
            ctx.update(input);
            black_box(ctx.finish());
        }

        mod graviola {
            use swole::bench;

            use super::*;

            type Key = ::graviola::hashing::hmac::Hmac<::graviola::hashing::$hash>;

            fn keyed(size: Size) -> (Key, Buf) {
                (Key::new(&KEY), size.zeros())
            }

            #[bench(args = HASH_SIZES, setup = keyed)]
            fn reused_key((key, input): &(Key, Buf)) {
                let mut ctx = key.clone();
                ctx.update(&input[..]);
                black_box(ctx.finish());
            }
        }
    };
}

/// libcrux's row.
macro_rules! libcrux {
    ($mac:ident, $len:literal) => {
        #[bench(args = HASH_SIZES, setup = input)]
        fn libcrux(input: &[u8]) -> [u8; $len] {
            let mut tag = [0u8; $len];
            ::libcrux_hmac::$mac(&mut tag, &KEY, input);
            tag
        }
    };
}

mod hmac_sha1 {
    use swole::bench;

    use super::*;

    rows!(
        HMAC_SHA1_FOR_LEGACY_USE_ONLY,
        ::rind::hmac::legacy::HMAC_SHA1,
        ::hmac::Hmac<::sha1::Sha1>,
        ::verified_garbage::hashes::sha1::Sha1,
        20
    );
    #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
    openssl!(c"SHA1", ::rind::hmac::legacy::HMAC_SHA1, 20);
}

mod hmac_sha256 {
    use swole::bench;

    use super::*;

    rows!(
        HMAC_SHA256,
        ::rind::hmac::HMAC_SHA256,
        ::hmac::Hmac<::sha2::Sha256>,
        ::verified_garbage::hashes::sha256::Sha256,
        32
    );
    libcrux!(hmac_sha2_256, 32);
    #[cfg(graviola)]
    graviola!(Sha256);
    #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
    openssl!(c"SHA256", ::rind::hmac::HMAC_SHA256, 32);
}

mod hmac_sha384 {
    use swole::bench;

    use super::*;

    rows!(
        HMAC_SHA384,
        ::rind::hmac::HMAC_SHA384,
        ::hmac::Hmac<::sha2::Sha384>,
        ::verified_garbage::hashes::sha384::Sha384,
        48
    );
    libcrux!(hmac_sha2_384, 48);
    #[cfg(graviola)]
    graviola!(Sha384);
    #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
    openssl!(c"SHA384", ::rind::hmac::HMAC_SHA384, 48);
}

mod hmac_sha512 {
    use swole::bench;

    use super::*;

    rows!(
        HMAC_SHA512,
        ::rind::hmac::HMAC_SHA512,
        ::hmac::Hmac<::sha2::Sha512>,
        ::verified_garbage::hashes::sha512::Sha512,
        64
    );
    libcrux!(hmac_sha2_512, 64);
    #[cfg(graviola)]
    graviola!(Sha512);
    #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
    openssl!(c"SHA512", ::rind::hmac::HMAC_SHA512, 64);
}

fn main() {
    swole::main();
}
