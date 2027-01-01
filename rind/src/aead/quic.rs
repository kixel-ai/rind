// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::fmt;
use core::panic::{RefUnwindSafe, UnwindSafe};

use sealed::HeaderCipher;

use super::sealed::Internal;
use super::{Aes128Gcm, Aes256Gcm, Algorithm, ChaCha20Poly1305};
use crate::cipher::{self, Aes, Aes128, Aes256, ChaCha20};

/// The length of a header-protection sample, in bytes, for every algorithm.
pub const SAMPLE_LEN: usize = 16;

/// An AEAD algorithm QUIC protects packets with, [`Aes128Gcm`], [`Aes256Gcm`],
/// or [`ChaCha20Poly1305`], whose cipher also protects their headers.
pub trait QuicAlgorithm: Algorithm {
    /// An expanded header-protection key.
    #[doc(hidden)]
    type HeaderKey: HeaderCipher;
}

impl QuicAlgorithm for Aes128Gcm {
    type HeaderKey = Aes<Aes128>;
}

impl QuicAlgorithm for Aes256Gcm {
    type HeaderKey = Aes<Aes256>;
}

impl QuicAlgorithm for ChaCha20Poly1305 {
    type HeaderKey = ChaCha20;
}

mod sealed {
    use super::{Internal, SAMPLE_LEN};

    /// A cipher that masks QUIC headers, whose key wipes itself on drop.
    ///
    /// Its bounds leave out `UnwindSafe` and `RefUnwindSafe`, as
    /// `aead::sealed::Cipher`'s do.
    pub trait HeaderCipher: Send + Sync + Unpin + 'static {
        /// Expands `key`, which the caller has checked is the algorithm's
        /// length.
        fn new(_: Internal, key: &[u8]) -> Self;
        fn mask(&self, sample: &[u8; SAMPLE_LEN]) -> [u8; 5];
    }
}

impl<A: cipher::Algorithm> HeaderCipher for Aes<A> {
    fn new(_: Internal, key: &[u8]) -> Self {
        Self::expand(key)
    }

    #[inline(always)]
    fn mask(&self, sample: &[u8; SAMPLE_LEN]) -> [u8; 5] {
        self.header_protection_mask(sample)
    }
}

impl HeaderCipher for ChaCha20 {
    #[expect(
        clippy::unwrap_used,
        reason = "the caller checked the key is ChaCha20Poly1305::KEY_LEN's 32 bytes"
    )]
    fn new(_: Internal, key: &[u8]) -> Self {
        Self::new(key.try_into().unwrap())
    }

    fn mask(&self, sample: &[u8; SAMPLE_LEN]) -> [u8; 5] {
        self.header_protection_mask(sample)
    }
}

/// A header-protection key, expanded once for its algorithm and wiped on drop.
pub struct HeaderProtectionKey<A: QuicAlgorithm>(A::HeaderKey);

impl<A: QuicAlgorithm> HeaderProtectionKey<A> {
    /// Expands `key`.
    pub fn new(key: &A::KeyBytes) -> Self {
        Self::expand(key.as_ref())
    }

    /// Expands `key`, which the caller has checked is [`Algorithm::KEY_LEN`]
    /// bytes.
    pub(crate) fn expand(key: &[u8]) -> Self {
        Self(A::HeaderKey::new(Internal(()), key))
    }

    /// Computes the mask for `sample`: its first byte masks the packet's first
    /// byte, and the rest mask the packet number.
    #[must_use = "the header-protection mask must be applied"]
    #[inline(always)]
    pub fn mask(&self, sample: &[u8; SAMPLE_LEN]) -> [u8; 5] {
        self.0.mask(sample)
    }
}

impl<A: QuicAlgorithm> fmt::Debug for HeaderProtectionKey<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("HeaderProtectionKey")
            .field("algorithm", &format_args!("{}", A::NAME))
            .finish_non_exhaustive()
    }
}

// As `aead::Key`'s: a shared key never changes, so a panic leaves none
// half-changed.
impl<A: QuicAlgorithm> UnwindSafe for HeaderProtectionKey<A> {}
impl<A: QuicAlgorithm> RefUnwindSafe for HeaderProtectionKey<A> {}

const _: () = {
    const fn unwind_safe<T: UnwindSafe + RefUnwindSafe>() {}
    unwind_safe::<Aes<Aes128>>();
    unwind_safe::<Aes<Aes256>>();
    unwind_safe::<ChaCha20>();
};
