// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Typed cryptographic hash functions.

use core::fmt;
use core::panic::{RefUnwindSafe, UnwindSafe};

use crate::low::{Entry, ct, ct_equal};
use crate::mid::{md5, sha1, sha2, sha3};

/// A hash function supported by rind. This trait is sealed.
///
/// Each algorithm selects its own streaming state and fixed-size output.
/// Both [`Context`] and [`Digest`] are unwind-safe for any `H: Algorithm`.
#[expect(
    private_bounds,
    reason = "only rind supplies hash states and their operations"
)]
pub trait Algorithm: Operations<Self::Output> + Send + Sync + 'static {
    /// The length of the digest in bytes.
    const OUTPUT_LEN: usize;
    /// The byte array returned by [`Digest::as_bytes`].
    type Output: AsRef<[u8]> + Copy + Send + Sync;
}

// Keep the mid-level state private and make the output an explicit parameter
// so the operations never have to refer back to their own Algorithm impl.
trait Operations<O> {
    type State: Copy + Send + Sync;
    const ID: Id;
    fn initial() -> Self::State;
    fn update(state: &mut Self::State, data: &[u8]);
    fn finish(state: &Self::State) -> O;
    fn hash(data: &[u8]) -> O;
}

macro_rules! algorithm {
    ($(#[$doc:meta])* $name:ident, $state:ty, |$data:ident| $hash:expr) => {
        $(#[$doc])*
        #[derive(Clone, Copy, Debug)]
        pub enum $name {}

        impl Algorithm for $name {
            const OUTPUT_LEN: usize = <$state>::OUTPUT_SZ;
            type Output = [u8; <$state>::OUTPUT_SZ];
        }

        impl Operations<[u8; <$state>::OUTPUT_SZ]> for $name {
            type State = $state;
            const ID: Id = Id::$name;

            fn initial() -> Self::State {
                <$state>::new()
            }

            #[inline]
            fn update(state: &mut Self::State, data: &[u8]) {
                state.update(data)
            }

            fn finish(state: &Self::State) -> [u8; <$state>::OUTPUT_SZ] {
                state.finish()
            }

            fn hash($data: &[u8]) -> [u8; <$state>::OUTPUT_SZ] {
                $hash
            }
        }

        // Aeneas cannot translate unwind-safety supertraits. Check the actual
        // fields behind the generic impls below for every supported algorithm.
        const _: () = {
            const fn unwind_safe<T: UnwindSafe + RefUnwindSafe>() {}
            unwind_safe::<$state>();
            unwind_safe::<<$name as Algorithm>::Output>();
        };
    };
}

algorithm!(
    /// MD5 (RFC 1321), for legacy protocols only. Its collision resistance is broken.
    Md5, md5::Md5Context, |data| md5::Md5State::new().finish_with(data)
);
algorithm!(
    /// SHA-1, for legacy protocols only. Its collision resistance is broken.
    Sha1, sha1::Sha1Context, |data| sha1::Sha1State::new().finish_with(data)
);
algorithm!(
    /// SHA-256 (FIPS 180-4).
    Sha256, sha2::Sha256Context, |data| sha2::Sha256State::new().finish_with(data)
);
algorithm!(
    /// SHA-384 (FIPS 180-4).
    Sha384, sha2::Sha384Context, |data| sha2::Sha384Context::truncate(&sha2::Sha384Context::INITIAL.finish_with(data))
);
algorithm!(
    /// SHA-512 (FIPS 180-4).
    Sha512, sha2::Sha512Context, |data| sha2::Sha512State::new().finish_with(data)
);
algorithm!(
    /// SHA-512/256 (FIPS 180-4), with its own initial value.
    Sha512_256, sha2::Sha512_256Context, |data| sha2::Sha512_256Context::truncate(&sha2::Sha512_256Context::INITIAL.finish_with(data))
);

fn sha3_hash<const R: usize, const OUT: usize>(data: &[u8]) -> [u8; OUT] {
    let mut context = sha3::Sha3Context::<R, OUT>::new();
    context.update(data);
    context.finish()
}

algorithm!(
    /// SHA3-256 (FIPS 202).
    Sha3_256, sha3::Sha3_256Context, |data| sha3_hash::<136, 32>(data)
);
algorithm!(
    /// SHA3-384 (FIPS 202).
    Sha3_384, sha3::Sha3_384Context, |data| sha3_hash::<104, 48>(data)
);
algorithm!(
    /// SHA3-512 (FIPS 202).
    Sha3_512, sha3::Sha3_512Context, |data| sha3_hash::<72, 64>(data)
);

/// Hashes `data` in one go.
pub fn digest<H: Algorithm>(data: &[u8]) -> Digest<H> {
    let _entry = Entry::new_secret();
    Digest(H::hash(data))
}

/// An in-progress hash. Clone it to continue with two different suffixes.
#[repr(C, align(16))]
pub struct Context<H: Algorithm>(H::State);

// Only the stored state and output need to be Copy. Requiring Copy on H as
// well gives Aeneas two identically named fields on the Algorithm trait.
impl<H: Algorithm> Clone for Context<H> {
    fn clone(&self) -> Self {
        Self(self.0)
    }
}

impl<H: Algorithm> Context<H> {
    /// Starts a new message.
    #[inline]
    pub fn new() -> Self {
        Self(H::initial())
    }

    /// Adds `data` to the message.
    #[inline]
    pub fn update(&mut self, data: &[u8]) {
        // The compressors enter, so buffering alone skips enabling DIT.
        H::update(&mut self.0, data);
    }

    /// Returns the digest so far, leaving the context ready for more input.
    #[inline]
    pub fn fork_finish(&self) -> Digest<H> {
        let _entry = Entry::new_secret();
        Digest(H::finish(&self.0))
    }

    /// Consumes the context and returns the digest of the message.
    #[inline]
    pub fn finish(self) -> Digest<H> {
        self.fork_finish()
    }

    /// Returns the digest and starts a new message with the same algorithm.
    pub fn finish_reset(&mut self) -> Digest<H> {
        let digest = self.fork_finish();
        *self = Self::new();
        digest
    }
}

impl<H: Algorithm> Default for Context<H> {
    fn default() -> Self {
        Self::new()
    }
}

impl<H: Algorithm> fmt::Debug for Context<H> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Context")
            .field("algorithm", &H::ID)
            .finish_non_exhaustive()
    }
}

/// The output of a hash function.
///
/// It has no `PartialEq`, as `==` leaks where two values differ. Where a digest
/// or its input is secret, compare `as_ref()` with
/// [`constant_time::verify`](crate::constant_time::verify).
#[must_use]
pub struct Digest<H: Algorithm>(H::Output);

impl<H: Algorithm> Copy for Digest<H> {}

impl<H: Algorithm> Clone for Digest<H> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<H: Algorithm> Digest<H> {
    /// Borrows the fixed-size byte array.
    pub fn as_bytes(&self) -> &H::Output {
        &self.0
    }

    pub(super) fn id(&self) -> Id {
        H::ID
    }
}

impl<H: Algorithm> AsRef<[u8]> for Digest<H> {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

impl<H: Algorithm> fmt::Debug for Digest<H> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Digest")
            .field("algorithm", &H::ID)
            .field("value", &self.as_ref())
            .finish()
    }
}

impl<H: Algorithm> UnwindSafe for Context<H> {}
impl<H: Algorithm> RefUnwindSafe for Context<H> {}
impl<H: Algorithm> UnwindSafe for Digest<H> {}
impl<H: Algorithm> RefUnwindSafe for Digest<H> {}

/// Which hash an [`Algorithm`] is, and a [`Digest`] is of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Id {
    Md5,
    Sha1,
    Sha256,
    Sha384,
    Sha512,
    Sha512_256,
    Sha3_256,
    Sha3_384,
    Sha3_512,
}

impl Id {
    /// The length of this hash's digest, in bytes.
    const fn output_len(self) -> usize {
        match self {
            Self::Md5 => md5::Md5Context::OUTPUT_SZ,
            Self::Sha1 => sha1::Sha1Context::OUTPUT_SZ,
            Self::Sha256 => sha2::Sha256Context::OUTPUT_SZ,
            Self::Sha384 => sha2::Sha384Context::OUTPUT_SZ,
            Self::Sha512 => sha2::Sha512Context::OUTPUT_SZ,
            Self::Sha512_256 => sha2::Sha512_256Context::OUTPUT_SZ,
            Self::Sha3_256 => sha3::Sha3_256Context::OUTPUT_SZ,
            Self::Sha3_384 => sha3::Sha3_384Context::OUTPUT_SZ,
            Self::Sha3_512 => sha3::Sha3_512Context::OUTPUT_SZ,
        }
    }
}

/// Scratch output for the internal hash traits. HMAC and the KDFs need
/// one buffer size across algorithms. RSA and ECDSA use the same traits.
#[derive(Clone, Copy)]
pub(crate) struct RawDigest {
    // An `Id`, not the algorithm, so a digest links no hash's code, and
    // Aeneas, which cannot end a borrow across a `'static` one, translates it.
    id: Id,
    value: [u8; MAX_OUTPUT_LEN],
}

pub(super) const MAX_OUTPUT_LEN: usize = sha2::Sha512Context::OUTPUT_SZ;

impl RawDigest {
    /// `id`'s digest `value`, which must be its output length.
    pub(crate) fn new(id: Id, value: &[u8]) -> Self {
        let mut digest = Self::zeroed(id);
        digest.as_mut().copy_from_slice(value);
        digest
    }

    /// A zeroed digest of `id`, for building one in place.
    pub(crate) fn zeroed(id: Id) -> Self {
        Self {
            id,
            value: [0; MAX_OUTPUT_LEN],
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "every output_len is at most MAX_OUTPUT_LEN = value.len()"
    )]
    pub(crate) fn as_mut(&mut self) -> &mut [u8] {
        &mut self.value[..self.id.output_len()]
    }

    pub(crate) fn id(&self) -> Id {
        self.id
    }

    /// Constant-time equality, `other` may not be truncated.
    pub(crate) fn ct_equal(&self, other: &[u8]) -> bool {
        ct::into_public(ct_equal(self.as_ref(), other))
    }
}

impl AsRef<[u8]> for RawDigest {
    #[expect(
        clippy::indexing_slicing,
        reason = "every output_len is at most MAX_OUTPUT_LEN = value.len()"
    )]
    fn as_ref(&self) -> &[u8] {
        &self.value[..self.id.output_len()]
    }
}

#[cfg(all(test, target_pointer_width = "64"))]
mod tests {
    use super::*;

    #[test]
    fn layout() {
        fn check<H: Algorithm>() {
            let ctx = Context::<H>::new();
            assert_eq!(align_of::<Context<H>>(), 16);
            assert_eq!(core::ptr::from_ref(&ctx.0) as usize % 16, 0);
        }
        check::<Sha256>();
        check::<Sha384>();
        check::<Sha512>();
        check::<Sha512_256>();
        assert_eq!(size_of::<Context<Sha256>>(), 112);
    }
}
