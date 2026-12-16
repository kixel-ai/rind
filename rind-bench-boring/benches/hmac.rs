// boring-sys emits link paths its build lacks; see UPSTREAM.md "boring-sys emits link search paths its build does not create".
#![cfg_attr(target_os = "macos", allow(linker_messages))]
#[cfg(unix)]
use boring_sys as b;

fn main() {
    #[cfg(unix)]
    swole::main();
}
#[cfg(unix)]
macro_rules! rows {
    ($name:ident, $md:ident, $alg:path, $len:literal) => {
        mod $name {
            use std::ptr::{null, null_mut};

            use rind_bench_common::{Buf, HASH_SIZES, Size};

            use super::*;
            const KEY: [u8; $len] = [0xff; $len];

            fn input(size: Size) -> Buf {
                let buf = size.zeros();
                let expected = rind::hmac::sign(&rind::hmac::Key::new(&$alg, &KEY), &buf);
                assert_eq!(&boringssl(&buf)[..$len], expected.as_ref());
                buf
            }
            #[swole::bench(args = HASH_SIZES, setup = input)]
            fn boringssl(buf: &[u8]) -> [u8; 64] {
                let mut out = [0; 64];
                // SAFETY: the slices are live and out holds EVP_MAX_MD_SIZE.
                unsafe {
                    assert!(
                        !b::HMAC(
                            b::$md(),
                            KEY.as_ptr().cast(),
                            KEY.len(),
                            buf.as_ptr(),
                            buf.len(),
                            out.as_mut_ptr(),
                            &mut 0
                        )
                        .is_null()
                    );
                }
                out
            }
            mod boringssl {
                use super::*;
                struct Key(*mut b::HMAC_CTX, Buf);
                impl Drop for Key {
                    fn drop(&mut self) {
                        // SAFETY: this owns the context allocated in keyed.
                        unsafe { b::HMAC_CTX_free(self.0) }
                    }
                }
                fn keyed(size: Size) -> Key {
                    // SAFETY: new returns an initialized context and init copies KEY.
                    let mut key = unsafe {
                        let ctx = b::HMAC_CTX_new();
                        assert!(!ctx.is_null());
                        assert_eq!(
                            b::HMAC_Init_ex(
                                ctx,
                                KEY.as_ptr().cast(),
                                KEY.len(),
                                b::$md(),
                                null_mut()
                            ),
                            1
                        );
                        Key(ctx, input(size))
                    };
                    assert_eq!(reused_key(&mut key), super::boringssl(&key.1));
                    key
                }
                #[swole::bench(args = HASH_SIZES, setup = keyed)]
                fn reused_key(key: &mut Key) -> [u8; 64] {
                    let mut out = [0; 64];
                    // SAFETY: a null key resets the initialized context to its saved key.
                    unsafe {
                        assert_eq!(b::HMAC_Init_ex(key.0, null(), 0, null(), null_mut()), 1);
                        assert_eq!(b::HMAC_Update(key.0, key.1.as_ptr(), key.1.len()), 1);
                        assert_eq!(b::HMAC_Final(key.0, out.as_mut_ptr(), &mut 0), 1);
                    }
                    out
                }
            }
        }
    };
}
#[cfg(unix)]
rows!(hmac_sha1, EVP_sha1, rind::hmac::legacy::HMAC_SHA1, 20);
#[cfg(unix)]
rows!(hmac_sha256, EVP_sha256, rind::hmac::HMAC_SHA256, 32);
#[cfg(unix)]
rows!(hmac_sha384, EVP_sha384, rind::hmac::HMAC_SHA384, 48);
#[cfg(unix)]
rows!(hmac_sha512, EVP_sha512, rind::hmac::HMAC_SHA512, 64);
