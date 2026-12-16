// boring-sys emits link paths its build lacks; see UPSTREAM.md "boring-sys emits link search paths its build does not create".
#![cfg_attr(target_os = "macos", allow(linker_messages))]
#[cfg(unix)]
use boring_sys as b;

fn main() {
    #[cfg(unix)]
    swole::main();
}
#[cfg(unix)]
macro_rules! generate {
    ($name:ident,$bits:literal) => {
        mod $name {
            use super::*;
            fn setup() {
                let key = generate();
                let mut bytes = std::ptr::null_mut();
                let mut n = 0;
                // SAFETY: successful serialization allocates n bytes. Copy into
                // rind before freeing with BoringSSL's allocator.
                unsafe {
                    assert_eq!(b::RSA_private_key_to_bytes(&mut bytes, &mut n, key), 1);
                    let parsed =
                        rind::rsa::KeyPair::from_pkcs1(std::slice::from_raw_parts(bytes, n))
                            .unwrap();
                    assert_eq!(parsed.public_key().modulus_bits(), $bits);
                    b::OPENSSL_free(bytes.cast());
                    b::RSA_free(key);
                }
            }
            fn generate() -> *mut b::RSA {
                // SAFETY: null callbacks, standard public exponent.
                let key = unsafe {
                    let key = b::RSA_new();
                    let e = b::BN_new();
                    assert!(!key.is_null() && !e.is_null());
                    assert_eq!(b::BN_set_word(e, 65537), 1);
                    assert_eq!(
                        b::RSA_generate_key_ex(key, $bits, e, std::ptr::null_mut()),
                        1
                    );
                    b::BN_free(e);
                    key
                };
                key
            }
            #[swole::bench(setup = setup)]
            fn boringssl(_: &()) {
                // SAFETY: generate transfers its single reference.
                unsafe { b::RSA_free(generate()) }
            }
        }
    };
}
#[cfg(unix)]
generate!(rsa2048_key_generation, 2048);
#[cfg(unix)]
generate!(rsa3072_key_generation, 3072);
#[cfg(unix)]
generate!(rsa4096_key_generation, 4096);
