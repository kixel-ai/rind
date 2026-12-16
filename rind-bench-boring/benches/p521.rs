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
    NID_secp521r1,
    ECDH_P521,
    SHA512,
    64,
    b"sample",
    P521_SHA512_FIXED,
    p521_keygen,
    p521_ecdh,
    p521_ecdh_stored,
    p521_ecdsa_sign,
    p521_ecdsa_sign_digest,
    p521_ecdsa_verify,
    p521_ecdsa_verify_der,
    p521_ecdsa_verify_parsed,
    p521_ecdsa_verify_digest
);
