// boring-sys emits link paths its build lacks; see UPSTREAM.md "boring-sys emits link search paths its build does not create".
#![cfg_attr(target_os = "macos", allow(linker_messages))]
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
hash!(sha256, EVP_sha256, rind::digest::SHA256);
#[cfg(unix)]
hash!(sha384, EVP_sha384, rind::digest::SHA384);
#[cfg(unix)]
hash!(sha512, EVP_sha512, rind::digest::SHA512);
#[cfg(unix)]
hash!(sha512_256, EVP_sha512_256, rind::digest::SHA512_256);
#[cfg(unix)]
mod sha256_updates {
    use rind_bench_common::{Buf, Size};

    use super::*;
    const CHUNKS: [Size; 2] = [Size::new(1, "1B"), Size::new(16, "16B")];
    fn setup(chunk: Size) -> (Buf, usize) {
        let input = (Buf::zeros(4096), chunk.len);
        assert_eq!(
            boringssl(&input),
            rind::digest::digest(&rind::digest::SHA256, &input.0).as_ref()
        );
        input
    }
    #[swole::bench(args = CHUNKS, setup = setup)]
    fn boringssl((buf, chunk): &(Buf, usize)) -> [u8; 32] {
        let mut ctx = std::mem::MaybeUninit::uninit();
        let mut out = [0; 32];
        // SAFETY: DigestInit initializes the stack context and DigestFinal cleans it up.
        // Each chunk stays live and out holds the full SHA-256 digest.
        unsafe {
            assert_eq!(b::EVP_DigestInit(ctx.as_mut_ptr(), b::EVP_sha256()), 1);
            for bytes in buf.chunks(*chunk) {
                assert_eq!(
                    b::EVP_DigestUpdate(ctx.as_mut_ptr(), bytes.as_ptr().cast(), bytes.len()),
                    1
                );
            }
            assert_eq!(
                b::EVP_DigestFinal(ctx.as_mut_ptr(), out.as_mut_ptr(), &mut 0),
                1
            );
        }
        out
    }
}
