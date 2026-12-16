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
            use super::*;
            fn check() -> [u8; $len] {
                let mut expected = [0; $len];
                rind::pbkdf2::Secret::new(&$alg, b"password")
                    .derive(1000.try_into().unwrap(), b"salt", &mut expected)
                    .unwrap();
                let mut out = [0; $len];
                boringssl(&mut out);
                assert_eq!(out, expected);
                out
            }
            #[swole::bench(setup = check)]
            fn boringssl(out: &mut [u8; $len]) {
                // SAFETY: lengths match both literals and the output array.
                unsafe {
                    assert_eq!(
                        b::PKCS5_PBKDF2_HMAC(
                            b"password".as_ptr().cast(),
                            8,
                            b"salt".as_ptr(),
                            4,
                            1000,
                            b::$md(),
                            out.len(),
                            out.as_mut_ptr()
                        ),
                        1
                    )
                }
            }
        }
    };
}
#[cfg(unix)]
rows!(
    pbkdf2_sha1,
    EVP_sha1,
    rind::pbkdf2::legacy::PBKDF2_HMAC_SHA1,
    20
);
#[cfg(unix)]
rows!(
    pbkdf2_sha256,
    EVP_sha256,
    rind::pbkdf2::PBKDF2_HMAC_SHA256,
    32
);
#[cfg(unix)]
rows!(
    pbkdf2_sha384,
    EVP_sha384,
    rind::pbkdf2::PBKDF2_HMAC_SHA384,
    48
);
#[cfg(unix)]
rows!(
    pbkdf2_sha512,
    EVP_sha512,
    rind::pbkdf2::PBKDF2_HMAC_SHA512,
    64
);
