use std::hint::black_box;

use rind_bench_common::{Buf, Dit, HASH_SIZES, Size};

fn input(size: Size) -> Buf {
    size.zeros()
}

fn rind_input(size: Size) -> Dit<Buf> {
    Dit::hold(size.zeros())
}

// A module named after the crate, so the crate is `::sha1` inside it.
mod sha1 {
    use swole::bench;

    use super::*;

    #[bench(args = HASH_SIZES, setup = input)]
    fn ring(input: &[u8]) {
        black_box(ring::digest::digest(
            &ring::digest::SHA1_FOR_LEGACY_USE_ONLY,
            input,
        ));
    }

    #[bench(args = HASH_SIZES, setup = input)]
    fn aws_lc_rs(input: &[u8]) {
        black_box(aws_lc_rs::digest::digest(
            &aws_lc_rs::digest::SHA1_FOR_LEGACY_USE_ONLY,
            input,
        ));
    }

    #[bench(args = HASH_SIZES, setup = input)]
    fn rustcrypto(input: &[u8]) {
        use ::sha1::Digest;
        black_box(::sha1::Sha1::digest(input));
    }

    #[bench(args = HASH_SIZES, setup = rind_input)]
    fn rind(input: &Dit<Buf>) {
        let _ = black_box(rind::digest::digest::<rind::digest::legacy::Sha1>(input));
    }

    /// The message, after checking verified-garbage's digest of it matches
    /// rind's.
    fn vg_input(size: Size) -> Buf {
        let input = size.zeros();
        assert_eq!(
            verified_garbage_digest(&input).as_ref(),
            rind::digest::digest::<rind::digest::legacy::Sha1>(&input).as_ref()
        );
        input
    }

    #[bench(args = HASH_SIZES, setup = vg_input)]
    fn verified_garbage(input: &[u8]) {
        black_box(verified_garbage_digest(input));
    }

    fn verified_garbage_digest(input: &[u8]) -> impl AsRef<[u8]> + use<> {
        verified_garbage::hashes::sha1::Sha1::digest(input)
    }
}

fn main() {
    swole::main();
}
