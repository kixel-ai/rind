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
#[path = "support/ec.rs"]
mod ec;
#[cfg(unix)]
curve!(
    NID_X9_62_prime256v1,
    ECDH_P256,
    SHA256,
    32,
    b"123400",
    P256_SHA256_FIXED,
    p256_keygen,
    p256_ecdh,
    p256_ecdh_stored,
    p256_ecdsa_sign,
    p256_ecdsa_sign_digest,
    p256_ecdsa_verify,
    p256_ecdsa_verify_der,
    p256_ecdsa_verify_parsed,
    p256_ecdsa_verify_digest
);
#[cfg(unix)]
#[macro_use]
#[path = "support/load.rs"]
mod load;
#[cfg(unix)]
load!(
    p256_ecdsa_load_pkcs8,
    "../../rind/src/high/ecdsa/secp256r1.pkcs8.der",
    P256_SHA256_FIXED,
    from_pkcs8,
    true
);
#[cfg(unix)]
load!(
    p256_ecdsa_load_sec1,
    "../../rind/src/high/ecdsa/secp256r1.der",
    P256_SHA256_FIXED,
    from_sec1,
    false
);

#[cfg(unix)]
mod p256_ecdsa_keygen {
    use super::*;
    fn setup() {
        checked();
    }
    #[swole::bench(setup = setup)]
    fn boringssl(_: &()) {
        std::hint::black_box(Key::generate(NID).public());
    }
}
