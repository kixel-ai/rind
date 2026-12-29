#[cfg(unix)]
use boring_sys as b;

fn main() {
    #[cfg(unix)]
    swole::main();
}
#[cfg(unix)]
#[macro_use]
#[path = "support/hash.rs"]
mod hash;
#[cfg(unix)]
hash!(sha256, EVP_sha256, rind::digest::Sha256);
#[cfg(unix)]
hash!(sha384, EVP_sha384, rind::digest::Sha384);
#[cfg(unix)]
hash!(sha512, EVP_sha512, rind::digest::Sha512);
#[cfg(unix)]
hash!(sha512_256, EVP_sha512_256, rind::digest::Sha512_256);
#[cfg(unix)]
mod sha256_updates {
    use rind_bench_common::{Buf, Size};

    use super::*;
    const CHUNKS: [Size; 2] = [Size::new(1, "1B"), Size::new(16, "16B")];
    /// A stack digest context, initialized in place and cleaned up on drop.
    struct Context(std::mem::MaybeUninit<b::EVP_MD_CTX>);

    impl Context {
        fn ptr(&mut self) -> *mut b::EVP_MD_CTX {
            self.0.as_mut_ptr()
        }
    }

    impl Drop for Context {
        fn drop(&mut self) {
            // SAFETY: the bench initializes the context right after wrapping it.
            unsafe { b::EVP_MD_CTX_cleanup(self.ptr()) };
        }
    }
    fn setup(chunk: Size) -> (Buf, usize) {
        let input = (Buf::zeros(4096), chunk.len);
        assert_eq!(
            boringssl(&input),
            rind::digest::digest::<rind::digest::Sha256>(&input.0).as_ref()
        );
        input
    }
    #[swole::bench(args = CHUNKS, setup = setup)]
    fn boringssl((buf, chunk): &(Buf, usize)) -> [u8; 32] {
        let mut ctx = Context(std::mem::MaybeUninit::uninit());
        let mut out = [0; 32];
        // SAFETY: init zeroes the context in place, which then never moves, and Context
        // cleans it up. Each chunk stays live and out holds the full SHA-256 digest.
        unsafe {
            b::EVP_MD_CTX_init(ctx.ptr());
            assert_eq!(
                b::EVP_DigestInit_ex(ctx.ptr(), b::EVP_sha256(), std::ptr::null_mut()),
                1
            );
            for bytes in buf.chunks(*chunk) {
                assert_eq!(
                    b::EVP_DigestUpdate(ctx.ptr(), bytes.as_ptr().cast(), bytes.len()),
                    1
                );
            }
            assert_eq!(
                b::EVP_DigestFinal_ex(ctx.ptr(), out.as_mut_ptr(), &mut 0),
                1
            );
        }
        out
    }
}
