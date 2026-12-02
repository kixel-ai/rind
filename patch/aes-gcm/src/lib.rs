//! Unpublished AES-GCM patch experiment.
#![no_std]

#[cfg(feature = "aes")]
pub use aes;
pub use rind_aead::aes_gcm::{
    AeadCore, AeadInOut, Error, Key, KeyInit, KeySizeUser, Nonce, Tag, aead,
};
#[cfg(feature = "aes")]
pub use rind_aead::aes_gcm::{Aes128Gcm, Aes256Gcm};
