// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Unauthenticated, typed ciphers.

pub use crate::mid::aes::{Aes, AesCtr, AesCtrStream, CtrNonce};
pub use crate::mid::aes_cbc::{AesCbcDecryptingKey, AesCbcEncryptingKey, CbcIv};
pub use crate::mid::chacha20::{ChaCha20, ChaCha20Stream, ChaChaNonce};

/// AES with a 16-byte key.
#[derive(Debug)]
pub enum Aes128 {}

/// AES with a 24-byte key.
#[derive(Debug)]
pub enum Aes192 {}

/// AES with a 32-byte key.
#[derive(Debug)]
pub enum Aes256 {}

/// An AES algorithm marker. The sealed trait prevents selecting an unimplemented
/// key size while still allowing generic callers to name the three AES sizes.
pub trait Algorithm: sealed::Sealed + Send + Sync + Unpin + Sized + 'static {
    /// The bytes accepted by a constructor for this algorithm.
    type KeyBytes: AsRef<[u8]>;

    /// The key length in bytes.
    const KEY_LEN: usize;
}

mod sealed {
    pub trait Sealed {}
}

impl sealed::Sealed for Aes128 {}
impl Algorithm for Aes128 {
    type KeyBytes = [u8; 16];
    const KEY_LEN: usize = 16;
}

impl sealed::Sealed for Aes192 {}
impl Algorithm for Aes192 {
    type KeyBytes = [u8; 24];
    const KEY_LEN: usize = 24;
}

impl sealed::Sealed for Aes256 {}
impl Algorithm for Aes256 {
    type KeyBytes = [u8; 32];
    const KEY_LEN: usize = 32;
}

#[cfg(test)]
mod tests {
    fn assert_traits<
        T: Send + Sync + Unpin + core::panic::UnwindSafe + core::panic::RefUnwindSafe,
    >() {
    }

    #[test]
    fn generic_auto_traits() {
        assert_traits::<super::Aes<super::Aes128>>();
        assert_traits::<super::AesCtr<super::Aes128>>();
        assert_traits::<super::AesCtrStream<'static, super::Aes128>>();
        assert_traits::<super::AesCbcEncryptingKey<super::Aes128>>();
        assert_traits::<super::AesCbcDecryptingKey<super::Aes128>>();
        assert_traits::<super::ChaCha20>();
        assert_traits::<super::ChaCha20Stream<'static>>();
        assert_traits::<crate::key_wrap::AesKek<super::Aes128, crate::key_wrap::Kw>>();
    }
}
