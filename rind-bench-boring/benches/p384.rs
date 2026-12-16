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
    NID_secp384r1,
    ECDH_P384,
    SHA384,
    48,
    b"123400",
    P384_SHA384_FIXED,
    p384_keygen,
    p384_ecdh,
    p384_ecdh_stored,
    p384_ecdsa_sign,
    p384_ecdsa_sign_digest,
    p384_ecdsa_verify,
    p384_ecdsa_verify_der,
    p384_ecdsa_verify_parsed,
    p384_ecdsa_verify_digest
);
#[cfg(unix)]
#[macro_use]
#[path = "support/load.rs"]
mod load;
#[cfg(unix)]
load!(
    p384_ecdsa_load_pkcs8,
    "../../rind/src/high/ecdsa/secp384r1.pkcs8.der",
    P384_SHA384_FIXED,
    from_pkcs8,
    true
);
#[cfg(unix)]
load!(
    p384_ecdsa_load_sec1,
    "../../rind/src/high/ecdsa/secp384r1.der",
    P384_SHA384_FIXED,
    from_sec1,
    false
);
