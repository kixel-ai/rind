//! `aead` 0.5's traits on rind: AES-GCM and ChaCha20-Poly1305 as `Aead` and
//! `AeadInPlace`, with the 12-byte nonce and 16-byte tag RustCrypto's aliases fix.
//!
//! Each module keeps the path, names, and re-exports of the RustCrypto crate it
//! stands in for (`aes_gcm`, `chacha20poly1305`). Every type is a thin wrapper
//! that calls rind; nothing here is a primitive. The README lists what rind
//! cannot back.
#![no_std]
// Library code never panics by accident: what can fail returns an error, and
// what cannot states why it holds. Tests may panic (clippy.toml).
#![warn(
    clippy::allow_attributes_without_reason,
    clippy::indexing_slicing,
    clippy::panic,
    clippy::unwrap_used
)]
#![cfg_attr(not(test), warn(clippy::arithmetic_side_effects))]

/// `len` rounded up to rind's key's alignment, so that the key's bytes, zero
/// padded to it and placed after rind's key, leave the wrapper no padding byte
/// that neither field's wipe covers. A macro, not a `const fn`, since it is
/// only ever evaluated at compile time, where coverage cannot count a run.
macro_rules! padded {
    ($len:literal) => {
        usize::next_multiple_of($len, align_of::<::rind::aead::Key>())
    };
}

// One wrapper over rind's `aead::Key`, which holds the expanded key and wipes
// it on drop. rind's key is not `Clone`, as upstream's types are, so the
// wrapper also keeps the key's bytes for a clone to expand again; `Zeroizing`
// wipes them on drop.
macro_rules! aead {
    ($($(#[$meta:meta])* $name:ident, $algorithm:ident, $key:ident, $len:literal;)*) => {$(
        $(#[$meta])*
        #[repr(C)]
        pub struct $name {
            key: ::rind::aead::Key,
            bytes: ::zeroize::Zeroizing<[u8; padded!($len)]>,
        }

        // The two fields' wipes cover the whole wrapper: it has no padding.
        const _: () = assert!(
            size_of::<$name>() == size_of::<::rind::aead::Key>() + padded!($len)
        );

        impl $name {
            #[expect(
                clippy::indexing_slicing,
                reason = "padded! rounds $len up, so the copy holds at least $len bytes"
            )]
            fn expand(bytes: &[u8]) -> Self {
                let key = ::rind::aead::Key::new(&::rind::aead::$algorithm, bytes)
                    .expect("the key type has the algorithm's key length");
                let mut copy = ::zeroize::Zeroizing::new([0; padded!($len)]);
                copy[..$len].copy_from_slice(bytes);
                Self { key, bytes: copy }
            }
        }

        impl Clone for $name {
            #[expect(
                clippy::indexing_slicing,
                reason = "padded! rounds $len up, so the copy holds at least $len bytes"
            )]
            fn clone(&self) -> Self {
                Self::expand(&self.bytes[..$len])
            }
        }

        impl ::core::fmt::Debug for $name {
            fn fmt(&self, f: &mut ::core::fmt::Formatter<'_>) -> ::core::fmt::Result {
                f.write_str(concat!(stringify!($name), " { .. }"))
            }
        }

        impl ::aead::KeySizeUser for $name {
            type KeySize = ::aead::consts::$key;
        }

        impl ::aead::KeyInit for $name {
            fn new(key: &::aead::Key<Self>) -> Self {
                Self::expand(key)
            }
        }

        impl ::aead::AeadCore for $name {
            type NonceSize = ::aead::consts::U12;
            type TagSize = ::aead::consts::U16;
            type CiphertextOverhead = ::aead::consts::U0;
        }

        impl ::aead::AeadInPlace for $name {
            fn encrypt_in_place_detached(
                &self,
                nonce: &::aead::Nonce<Self>,
                associated_data: &[u8],
                buffer: &mut [u8],
            ) -> ::aead::Result<::aead::Tag<Self>> {
                let nonce = ::rind::aead::Nonce::assume_unique_for_key((*nonce).into());
                let tag = self
                    .key
                    .seal_in_place_separate_tag(nonce, associated_data, buffer)
                    .map_err(|_| ::aead::Error)?;
                ::aead::Tag::<Self>::from_exact_iter(tag.as_ref().iter().copied())
                    .ok_or(::aead::Error)
            }

            fn decrypt_in_place_detached(
                &self,
                nonce: &::aead::Nonce<Self>,
                associated_data: &[u8],
                buffer: &mut [u8],
                tag: &::aead::Tag<Self>,
            ) -> ::aead::Result<()> {
                let nonce = ::rind::aead::Nonce::assume_unique_for_key((*nonce).into());
                let tag = ::rind::aead::Tag::try_from(tag.as_slice()).map_err(|_| ::aead::Error)?;
                self.key
                    .open_in_place_separate_tag(nonce, associated_data, tag, buffer)
                    .map(|_| ())
                    .map_err(|_| ::aead::Error)
            }
        }
    )*};
}

/// AES-GCM with a 12-byte nonce and a 16-byte tag, as `aes_gcm` names its
/// aliases. Other nonce and tag lengths, and AES-192 (which `aes_gcm` offers
/// only as `AesGcm<Aes192, U12>`), are not offered.
pub mod aes_gcm {
    use aead::consts::U16;
    use aead::generic_array::GenericArray;
    pub use aead::{self, AeadCore, AeadInPlace, Error, Key, KeyInit, KeySizeUser};

    /// A nonce of `NonceSize` bytes; rind's types take 12.
    pub type Nonce<NonceSize> = GenericArray<u8, NonceSize>;

    /// A tag of `TagSize` bytes; rind's types make 16.
    pub type Tag<TagSize = U16> = GenericArray<u8, TagSize>;

    aead! {
        /// AES-128-GCM.
        Aes128Gcm, AES_128_GCM, U16, 16;
        /// AES-256-GCM.
        Aes256Gcm, AES_256_GCM, U32, 32;
    }
}

/// ChaCha20-Poly1305 (RFC 8439), as `chacha20poly1305` names it.
pub mod chacha20poly1305 {
    use aead::consts::{U12, U16, U32};
    use aead::generic_array::GenericArray;
    pub use aead::{self, AeadCore, AeadInPlace, Error, KeyInit, KeySizeUser, consts};

    /// A ChaCha20-Poly1305 key.
    pub type Key = GenericArray<u8, U32>;

    /// A ChaCha20-Poly1305 nonce.
    pub type Nonce = GenericArray<u8, U12>;

    /// A Poly1305 tag.
    pub type Tag = GenericArray<u8, U16>;

    aead! {
        /// ChaCha20-Poly1305 with a 12-byte nonce.
        ChaCha20Poly1305, CHACHA20_POLY1305, U32, 32;
    }
}
