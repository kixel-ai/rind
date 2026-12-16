// boring-sys emits link paths its build lacks; see UPSTREAM.md "boring-sys emits link search paths its build does not create".
#![cfg_attr(target_os = "macos", allow(linker_messages))]
#[cfg(unix)]
use boring_sys as b;

fn main() {
    #[cfg(unix)]
    swole::main();
}
#[cfg(unix)]
#[path = "support/rsa.rs"]
mod rsa;
#[cfg(unix)]
use rsa::*;
#[cfg(unix)]
macro_rules! sign {
    ($name:ident,$bits:literal,$pss:literal) => {
        mod $name {
            use super::*;
            const KEY: &[u8] = include_bytes!(concat!(
                "../../rind/src/high/rsa/rsa",
                stringify!($bits),
                ".pkcs8.der"
            ));
            const MSG: &[u8] = if $bits == 2048 { &[0; 20] } else { b"hello" };
            fn setup() -> Key {
                let key = parse(KEY, true);
                let sig = boringssl(&key);
                use rind::rsa::verify::*;
                let alg = if $pss { &PSS_SHA256 } else { &PKCS1_SHA256 };
                rind::rsa::KeyPair::from_pkcs8(KEY)
                    .unwrap()
                    .public_key()
                    .verify(alg, MSG, &sig)
                    .unwrap();
                key
            }
            #[swole::bench(setup = setup)]
            fn boringssl(key: &Key) -> [u8; $bits / 8] {
                let hash = digest(MSG);
                let mut out = [0; $bits / 8];
                // SAFETY: RSA_sign needs one full modulus, checked before writing.
                unsafe {
                    assert_eq!(b::RSA_size(key.0) as usize, out.len());
                    let ok = if $pss {
                        b::RSA_sign_pss_mgf1(
                            key.0,
                            &mut 0,
                            out.as_mut_ptr(),
                            out.len(),
                            hash.as_ptr(),
                            32,
                            b::EVP_sha256(),
                            b::EVP_sha256(),
                            32,
                        )
                    } else {
                        b::RSA_sign(
                            b::NID_sha256,
                            hash.as_ptr(),
                            32,
                            out.as_mut_ptr(),
                            &mut 0,
                            key.0,
                        )
                    };
                    assert_eq!(ok, 1);
                }
                out
            }
        }
    };
}
#[cfg(unix)]
mod rsa2048_load_pkcs8 {
    use super::*;
    fn setup() {
        let key = parse(DER, true);
        let expected = rind::rsa::KeyPair::from_pkcs8(DER).unwrap();
        key.check_public(expected.public_key());
    }
    #[swole::bench(setup = setup)]
    fn boringssl(_: &()) {
        std::hint::black_box(parse(DER, true));
    }
}
#[cfg(unix)]
macro_rules! oaep {
    ($name:ident,$bits:literal) => {
        mod $name {
            const KEY: &[u8] = include_bytes!(concat!(
                "../../rind/src/high/rsa/rsa",
                stringify!($bits),
                ".pkcs8.der"
            ));
            use super::*;
            fn setup() -> (Oaep, Vec<u8>) {
                let key =
                    rind::rsa::DecryptingKey::from_pkcs8(&rind::rsa::OAEP_SHA256, KEY).unwrap();
                let ct = key.public_key().encrypt(&[0; 32], b"").unwrap();
                let mut input = (Oaep::new(KEY, true), ct.as_ref().to_vec());
                let (out, n) = boringssl(&mut input);
                assert_eq!(out[..n], [0; 32]);
                input
            }
            #[swole::bench(setup = setup)]
            fn boringssl((ctx, ct): &mut (Oaep, Vec<u8>)) -> ([u8; $bits / 8], usize) {
                ctx.run(ct, true)
            }
        }
    };
}
#[cfg(unix)]
oaep!(rsa2048_oaep_sha256_decrypt, 2048);
#[cfg(unix)]
oaep!(rsa3072_oaep_sha256_decrypt, 3072);
#[cfg(unix)]
oaep!(rsa4096_oaep_sha256_decrypt, 4096);
#[cfg(unix)]
sign!(rsa2048_pkcs1_sha256_sign, 2048, false);
#[cfg(unix)]
sign!(rsa2056_pkcs1_sha256_sign, 2056, false);
#[cfg(unix)]
sign!(rsa2560_pkcs1_sha256_sign, 2560, false);
#[cfg(unix)]
sign!(rsa3072_pkcs1_sha256_sign, 3072, false);
#[cfg(unix)]
sign!(rsa4096_pkcs1_sha256_sign, 4096, false);
#[cfg(unix)]
sign!(rsa6144_pkcs1_sha256_sign, 6144, false);
#[cfg(unix)]
sign!(rsa8192_pkcs1_sha256_sign, 8192, false);
#[cfg(unix)]
sign!(rsa2048_pss_sha256_sign, 2048, true);

#[cfg(unix)]
macro_rules! load {
    ($name:ident,$bits:literal) => {
        mod $name {
            use super::*;
            const KEY: &[u8] = include_bytes!(concat!(
                "../../rind/src/high/rsa/rsa",
                stringify!($bits),
                ".der"
            ));
            fn load() -> Key {
                // SAFETY: parser reads the live DER and transfers one reference.
                let key = unsafe { b::RSA_private_key_from_bytes(KEY.as_ptr(), KEY.len()) };
                assert!(!key.is_null());
                Key(key)
            }
            fn check() {
                let key = load();
                let expected = rind::rsa::KeyPair::from_pkcs1(KEY).unwrap();
                key.check_public(expected.public_key());
            }
            #[swole::bench(setup = check)]
            fn boringssl(_: &()) {
                std::hint::black_box(load());
            }
        }
    };
}
#[cfg(unix)]
load!(rsa2048_load, 2048);
#[cfg(unix)]
load!(rsa8192_load, 8192);
