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
    aes128_gcm,
    aes128_gcm_open,
    AES_128_GCM,
    EVP_aead_aes_128_gcm,
    16,
    GCM_ROWS
);
#[cfg(unix)]
standard!(
    aes192_gcm,
    aes192_gcm_open,
    AES_192_GCM,
    EVP_aead_aes_192_gcm,
    24,
    GCM_ROWS
);
#[cfg(unix)]
standard!(
    aes256_gcm,
    aes256_gcm_open,
    AES_256_GCM,
    EVP_aead_aes_256_gcm,
    32,
    GCM_ROWS
);
