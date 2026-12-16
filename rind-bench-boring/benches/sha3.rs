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
hash!(sha3_256, EVP_sha3_256, rind::digest::SHA3_256);
#[cfg(unix)]
hash!(sha3_384, EVP_sha3_384, rind::digest::SHA3_384);
#[cfg(unix)]
hash!(sha3_512, EVP_sha3_512, rind::digest::SHA3_512);
