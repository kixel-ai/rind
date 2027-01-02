#[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
mod ossl_evp;

use std::hint::black_box;

use rind_bench_common::{Buf, Dit, HASH_SIZES, Size};

fn input(size: Size) -> Buf {
    size.zeros()
}

fn rind_input(size: Size) -> Dit<Buf> {
    Dit::hold(size.zeros())
}

/// The rows every SHA-2 hash has.
macro_rules! rows {
    ($ring:ident, $rustcrypto:ty, $rind:ident, $vg:ty) => {
        #[bench(args = HASH_SIZES, setup = input)]
        fn ring(input: &[u8]) {
            black_box(ring::digest::digest(&ring::digest::$ring, input));
        }

        #[bench(args = HASH_SIZES, setup = input)]
        fn aws_lc_rs(input: &[u8]) {
            black_box(aws_lc_rs::digest::digest(&aws_lc_rs::digest::$ring, input));
        }

        #[bench(args = HASH_SIZES, setup = input)]
        fn rustcrypto(input: &[u8]) {
            black_box(<$rustcrypto as sha2::Digest>::digest(input));
        }

        #[bench(args = HASH_SIZES, setup = rind_input)]
        fn rind(input: &Dit<Buf>) {
            let _ = black_box(rind::digest::digest::<rind::digest::$rind>(input));
        }

        /// The message, after checking verified-garbage's digest of it
        /// matches rind's.
        fn vg_input(size: Size) -> Buf {
            let input = size.zeros();
            assert_eq!(
                verified_garbage_digest(&input).as_ref(),
                rind::digest::digest::<rind::digest::$rind>(&input).as_ref()
            );
            input
        }

        #[bench(args = HASH_SIZES, setup = vg_input)]
        fn verified_garbage(input: &[u8]) {
            black_box(verified_garbage_digest(input));
        }

        fn verified_garbage_digest(input: &[u8]) -> impl AsRef<[u8]> + use<> {
            <$vg>::digest(input)
        }
    };
}

mod sha256 {
    use swole::bench;

    use super::*;

    rows!(
        SHA256,
        sha2::Sha256,
        Sha256,
        verified_garbage::hashes::sha256::Sha256
    );

    #[cfg(graviola)]
    #[bench(args = HASH_SIZES, setup = input)]
    fn graviola(input: &[u8]) {
        use graviola::hashing::Hash;
        black_box(graviola::hashing::Sha256::hash(input));
    }

    #[bench(args = HASH_SIZES, setup = input)]
    fn libcrux(input: &[u8]) -> [u8; 32] {
        libcrux_sha2::sha256(input)
    }

    #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
    fn openssl_input(size: Size) -> (ossl_evp::Digest<32>, Buf) {
        let mut digest = ossl_evp::Digest::new(c"SHA256");
        let input = size.zeros();
        let expected = rind::digest::digest::<rind::digest::Sha256>(&input);
        assert_eq!(digest.hash(&input), expected.as_ref());
        assert_eq!(digest.hash(&input), expected.as_ref());
        (digest, input)
    }

    #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
    #[bench(args = HASH_SIZES, setup = openssl_input)]
    fn openssl((digest, input): &mut (ossl_evp::Digest<32>, Buf)) -> [u8; 32] {
        digest.hash(input)
    }
}

mod sha384 {
    use swole::bench;

    use super::*;

    rows!(
        SHA384,
        sha2::Sha384,
        Sha384,
        verified_garbage::hashes::sha384::Sha384
    );
}

mod sha512 {
    use swole::bench;

    use super::*;

    rows!(
        SHA512,
        sha2::Sha512,
        Sha512,
        verified_garbage::hashes::sha512::Sha512
    );

    #[cfg(graviola)]
    #[bench(args = HASH_SIZES, setup = input)]
    fn graviola(input: &[u8]) {
        use graviola::hashing::Hash;
        black_box(graviola::hashing::Sha512::hash(input));
    }

    #[bench(args = HASH_SIZES, setup = input)]
    fn libcrux(input: &[u8]) -> [u8; 64] {
        libcrux_sha2::sha512(input)
    }

    #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
    fn openssl_input(size: Size) -> (ossl_evp::Digest<64>, Buf) {
        let mut digest = ossl_evp::Digest::new(c"SHA512");
        let input = size.zeros();
        let expected = rind::digest::digest::<rind::digest::Sha512>(&input);
        assert_eq!(digest.hash(&input), expected.as_ref());
        assert_eq!(digest.hash(&input), expected.as_ref());
        (digest, input)
    }

    #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
    #[bench(args = HASH_SIZES, setup = openssl_input)]
    fn openssl((digest, input): &mut (ossl_evp::Digest<64>, Buf)) -> [u8; 64] {
        digest.hash(input)
    }
}

mod sha512_256 {
    use swole::bench;

    use super::*;

    rows!(
        SHA512_256,
        sha2::Sha512_256,
        Sha512_256,
        verified_garbage::hashes::sha512_256::Sha512_256
    );
}

/// Many small updates show the cost of dispatching each one on the algorithm.
mod sha256_updates {
    use swole::bench;

    use super::*;

    const CHUNKS: [Size; 2] = [Size::new(1, "1B"), Size::new(16, "16B")];

    /// A 4 KB message, fed in `chunk`-byte updates.
    fn message(chunk: Size) -> (Buf, usize) {
        (Buf::zeros(4096), chunk.len)
    }

    fn rind_message(chunk: Size) -> Dit<(Buf, usize)> {
        Dit::hold(message(chunk))
    }

    #[bench(args = CHUNKS, setup = message)]
    fn aws_lc_rs((input, chunk): &(Buf, usize)) {
        let mut ctx = aws_lc_rs::digest::Context::new(&aws_lc_rs::digest::SHA256);
        for part in input.chunks(*chunk) {
            ctx.update(part);
        }
        black_box(ctx.finish());
    }

    #[bench(args = CHUNKS, setup = rind_message)]
    fn rind(message: &Dit<(Buf, usize)>) {
        let (input, chunk) = &**message;
        let mut ctx = rind::digest::Context::<rind::digest::Sha256>::new();
        for part in input.chunks(*chunk) {
            ctx.update(part);
        }
        let _ = black_box(ctx.finish());
    }
}

fn main() {
    swole::main();
}
