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
hash!(md5, EVP_md5, rind::digest::legacy::MD5);
