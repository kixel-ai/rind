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
fn public(bytes: &[u8]) -> Key {
    // SAFETY: parser borrows bytes for the call, returning an owned key.
    let key = unsafe { b::RSA_public_key_from_bytes(bytes.as_ptr(), bytes.len()) };
    assert!(!key.is_null());
    Key(key)
}
#[cfg(unix)]
fn verify(key: &Key, msg: &[u8], sig: &[u8], pss: bool) {
    let hash = digest(msg);
    // SAFETY: all inputs are borrowed for the call with their exact lengths.
    unsafe {
        let ok = if pss {
            b::RSA_verify_pss_mgf1(
                key.0,
                hash.as_ptr(),
                32,
                b::EVP_sha256(),
                b::EVP_sha256(),
                32,
                sig.as_ptr(),
                sig.len(),
            )
        } else {
            b::RSA_verify(
                b::NID_sha256,
                hash.as_ptr(),
                32,
                sig.as_ptr(),
                sig.len(),
                key.0,
            )
        };
        assert_eq!(ok, 1);
    }
}
#[cfg(unix)]
macro_rules! verify_row {
    ($name:ident,$bits:literal,$pss:literal) => {
        mod $name {
            use super::*;
            const KEY: &[u8] = include_bytes!(concat!(
                "../../rind/src/high/rsa/rsa",
                stringify!($bits),
                ".pkcs8.der"
            ));
            const MSG: &[u8] = if $bits == 2048 { &[0; 20] } else { b"hello" };
            pub(super) fn setup() -> (Vec<u8>, Vec<u8>) {
                use rind::rsa::sign::*;
                let key = rind::rsa::KeyPair::from_pkcs8(KEY).unwrap();
                let sig = key
                    .sign(if $pss { &PSS_SHA256 } else { &PKCS1_SHA256 }, MSG)
                    .unwrap();
                let input = (key.public_key().as_ref().to_vec(), sig.as_ref().to_vec());
                boringssl(&input);
                input
            }
            #[swole::bench(setup = setup)]
            fn boringssl((pk, sig): &(Vec<u8>, Vec<u8>)) {
                verify(&public(pk), MSG, sig, $pss)
            }
        }
    };
}
#[cfg(unix)]
mod rsa2048_pkcs1_sha256_verify_parsed {
    use super::*;
    fn setup() -> (Key, Vec<u8>) {
        let (pk, sig) = rsa2048_pkcs1_sha256_verify::setup();
        (public(&pk), sig)
    }
    #[swole::bench(setup = setup)]
    fn boringssl((pk, sig): &(Key, Vec<u8>)) {
        verify(pk, &[0; 20], sig, false)
    }
}
#[cfg(unix)]
mod rsa2048_load_spki {
    use super::*;
    fn setup() -> Vec<u8> {
        let key = rind::rsa::KeyPair::from_pkcs8(DER).unwrap();
        let bytes = key.public_key().to_spki().as_ref().to_vec();
        let pk = parse(&bytes, false);
        pk.check_public(key.public_key());
        bytes
    }
    #[swole::bench(setup = setup)]
    fn boringssl(bytes: &[u8]) {
        std::hint::black_box(parse(bytes, false));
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
            fn setup() -> Oaep {
                let mut ctx = Oaep::new(KEY, false);
                let (ct, n) = boringssl(&mut ctx);
                assert_eq!(
                    rind::rsa::DecryptingKey::from_pkcs8(&rind::rsa::OAEP_SHA256, KEY)
                        .unwrap()
                        .decrypt(&ct[..n], b"")
                        .unwrap()
                        .as_ref(),
                    [0; 32]
                );
                ctx
            }
            #[swole::bench(setup = setup)]
            fn boringssl(ctx: &mut Oaep) -> ([u8; $bits / 8], usize) {
                ctx.run(&[0; 32], false)
            }
        }
    };
}
#[cfg(unix)]
oaep!(rsa2048_oaep_sha256_encrypt, 2048);
#[cfg(unix)]
oaep!(rsa3072_oaep_sha256_encrypt, 3072);
#[cfg(unix)]
oaep!(rsa4096_oaep_sha256_encrypt, 4096);
#[cfg(unix)]
verify_row!(rsa2048_pkcs1_sha256_verify, 2048, false);
#[cfg(unix)]
verify_row!(rsa2056_pkcs1_sha256_verify, 2056, false);
#[cfg(unix)]
verify_row!(rsa3072_pkcs1_sha256_verify, 3072, false);
#[cfg(unix)]
verify_row!(rsa4096_pkcs1_sha256_verify, 4096, false);
#[cfg(unix)]
verify_row!(rsa6144_pkcs1_sha256_verify, 6144, false);
#[cfg(unix)]
verify_row!(rsa8192_pkcs1_sha256_verify, 8192, false);
#[cfg(unix)]
verify_row!(rsa2048_pss_sha256_verify, 2048, true);

#[cfg(unix)]
mod rsa1024_pkcs1_sha1_verify {
    use rind_bench_common::{PUBLIC_KEY_1024, SIGNATURE_1024};

    use super::*;
    fn setup() {
        rind::rsa::PublicKey::from_pkcs1(PUBLIC_KEY_1024)
            .unwrap()
            .verify(
                &rind::rsa::verify::legacy::PKCS1_1024_SHA1,
                b"",
                SIGNATURE_1024,
            )
            .unwrap();
        boringssl(&());
    }
    #[swole::bench(setup = setup)]
    fn boringssl(_: &()) {
        let key = public(PUBLIC_KEY_1024);
        let mut hash = [0; 20];
        // SAFETY: SHA-1 writes 20 bytes. The signature is live for the call.
        unsafe {
            assert!(!b::SHA1(b"".as_ptr(), 0, hash.as_mut_ptr()).is_null());
            assert_eq!(
                b::RSA_verify(
                    b::NID_sha1,
                    hash.as_ptr(),
                    hash.len(),
                    SIGNATURE_1024.as_ptr(),
                    SIGNATURE_1024.len(),
                    key.0
                ),
                1
            );
        }
    }
}
