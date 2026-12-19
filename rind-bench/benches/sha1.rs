mod common;

use std::hint::black_box;

use common::{Buf, Dit, HASH_SIZES, Size};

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
        let mut ctx = ring::digest::Context::new(&ring::digest::SHA1_FOR_LEGACY_USE_ONLY);
        ctx.update(input);
        black_box(ctx.finish());
    }

    #[bench(args = HASH_SIZES, setup = input)]
    fn aws_lc_rs(input: &[u8]) {
        let mut ctx = aws_lc_rs::digest::Context::new(&aws_lc_rs::digest::SHA1_FOR_LEGACY_USE_ONLY);
        ctx.update(input);
        black_box(ctx.finish());
    }

    #[bench(args = HASH_SIZES, setup = input)]
    fn rustcrypto(input: &[u8]) {
        use ::sha1::Digest;
        let mut ctx = ::sha1::Sha1::new();
        ctx.update(input);
        black_box(ctx.finalize());
    }

    #[bench(args = HASH_SIZES, setup = rind_input)]
    fn rind(input: &Dit<Buf>) {
        let mut ctx = rind::digest::Context::new(&rind::digest::legacy::SHA1);
        ctx.update(input);
        black_box(ctx.finish());
    }

    /// The message, after checking verified-garbage's digest of it matches
    /// rind's.
    fn vg_input(size: Size) -> Buf {
        let input = size.zeros();
        assert_eq!(
            verified_garbage_digest(&input).as_ref(),
            rind::digest::digest(&rind::digest::legacy::SHA1, &input).as_ref()
        );
        input
    }

    #[bench(args = HASH_SIZES, setup = vg_input)]
    fn verified_garbage(input: &[u8]) {
        black_box(verified_garbage_digest(input));
    }

    fn verified_garbage_digest(input: &[u8]) -> impl AsRef<[u8]> + use<> {
        let mut ctx = verified_garbage::hashes::sha1::Sha1::new();
        ctx.update(input);
        ctx.finalize()
    }
}

fn main() {
    swole::main();
}
