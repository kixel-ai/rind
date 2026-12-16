// boring-sys emits link paths its build lacks; see UPSTREAM.md "boring-sys emits link search paths its build does not create".
#![cfg_attr(target_os = "macos", allow(linker_messages))]
#[cfg(unix)]
use boring_sys as b;

fn main() {
    #[cfg(unix)]
    swole::main();
}
#[cfg(unix)]
#[path = "support/aead.rs"]
mod aead;
#[cfg(unix)]
#[macro_use]
#[path = "support/standard.rs"]
mod standard;
#[cfg(unix)]
standard!(
    chacha20poly1305,
    chacha20poly1305_open,
    CHACHA20_POLY1305,
    EVP_aead_chacha20_poly1305,
    32,
    AEAD_ROWS
);
