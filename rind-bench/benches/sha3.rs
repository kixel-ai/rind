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

/// Each SHA-3 hash's rows.
macro_rules! rows {
    ($alg:ident, $rustcrypto:ty, $libcrux:path, $openssl:literal, $len:literal, $vg:ty) => {
        #[bench(args = HASH_SIZES, setup = input)]
        fn aws_lc_rs(input: &[u8]) {
            let mut ctx = aws_lc_rs::digest::Context::new(&aws_lc_rs::digest::$alg);
            ctx.update(input);
            black_box(ctx.finish());
        }

        #[bench(args = HASH_SIZES, setup = input)]
        fn rustcrypto(input: &[u8]) {
            use sha3::Digest;
            let mut ctx = <$rustcrypto>::new();
            ctx.update(input);
            black_box(ctx.finalize());
        }

        #[bench(args = HASH_SIZES, setup = input)]
        fn libcrux(input: &[u8]) {
            black_box($libcrux(input));
        }

        #[bench(args = HASH_SIZES, setup = rind_input)]
        fn rind(input: &Dit<Buf>) {
            let mut ctx = rind::digest::Context::new(&rind::digest::$alg);
            ctx.update(input);
            black_box(ctx.finish());
        }

        /// The fetched digest and message, after checking OpenSSL's digest of
        /// it matches rind's on two consecutive calls.
        #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
        fn openssl_input(size: Size) -> (ossl_evp::Digest, Buf) {
            let mut digest = ossl_evp::Digest::new($openssl);
            let input = size.zeros();
            let expected = rind::digest::digest(&rind::digest::$alg, &input);
            assert_eq!(digest.hash::<$len>(&input), expected.as_ref());
            assert_eq!(digest.hash::<$len>(&input), expected.as_ref());
            (digest, input)
        }

        #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
        #[bench(args = HASH_SIZES, setup = openssl_input)]
        fn openssl((digest, input): &mut (ossl_evp::Digest, Buf)) -> [u8; $len] {
            digest.hash(input)
        }

        /// The message, after checking verified-garbage's digest of it
        /// matches rind's.
        fn vg_input(size: Size) -> Buf {
            let input = size.zeros();
            assert_eq!(
                verified_garbage_digest(&input).as_ref(),
                rind::digest::digest(&rind::digest::$alg, &input).as_ref()
            );
            input
        }

        #[bench(args = HASH_SIZES, setup = vg_input)]
        fn verified_garbage(input: &[u8]) {
            black_box(verified_garbage_digest(input));
        }

        fn verified_garbage_digest(input: &[u8]) -> impl AsRef<[u8]> + use<> {
            let mut ctx = <$vg>::new();
            ctx.update(input);
            ctx.finalize()
        }
    };
}

mod sha3_256 {
    use swole::bench;

    use super::*;

    rows!(
        SHA3_256,
        sha3::Sha3_256,
        libcrux_sha3::sha256,
        c"SHA3-256",
        32,
        verified_garbage::hashes::sha3::Sha3_256
    );
}

mod sha3_384 {
    use swole::bench;

    use super::*;

    rows!(
        SHA3_384,
        sha3::Sha3_384,
        libcrux_sha3::sha384,
        c"SHA3-384",
        48,
        verified_garbage::hashes::sha3::Sha3_384
    );
}

mod sha3_512 {
    use swole::bench;

    use super::*;

    rows!(
        SHA3_512,
        sha3::Sha3_512,
        libcrux_sha3::sha512,
        c"SHA3-512",
        64,
        verified_garbage::hashes::sha3::Sha3_512
    );
}

fn main() {
    swole::main();
}
