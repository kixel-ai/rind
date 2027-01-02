macro_rules! hash {
    ($name:ident, $md:ident, $alg:path) => {
        mod $name {
            use rind_bench_common::{Buf, HASH_SIZES, Size};

            use super::*;

            fn input(size: Size) -> Buf {
                let buf = size.zeros();
                let digest = rind::digest::digest::<$alg>(&buf);
                assert_eq!(&boringssl(&buf)[..digest.as_ref().len()], digest.as_ref());
                buf
            }

            #[swole::bench(args = HASH_SIZES, setup = input)]
            fn boringssl(input: &[u8]) -> [u8; 64] {
                let mut out = [0; 64];
                // SAFETY: the input is live and out holds EVP_MAX_MD_SIZE bytes.
                unsafe {
                    assert_eq!(
                        b::EVP_Digest(
                            input.as_ptr().cast(),
                            input.len(),
                            out.as_mut_ptr(),
                            &mut 0,
                            b::$md(),
                            std::ptr::null_mut()
                        ),
                        1
                    );
                }
                out
            }
        }
    };
}
