// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Hashing through an algorithm constant.

use core::fmt;

use super::hash::{
    Hash, HashContext, LegacySha1, Sha1Context, Sha256, Sha256Context, Sha384, Sha384Context,
    Sha512, Sha512Context,
};
use crate::low::{Entry, ct, ct_equal};
use crate::mid::{md5, sha1, sha2, sha3};

/// A hash function, chosen by one of this module's constants.
pub struct Algorithm {
    id: Id,
    output_len: usize,
    // The only paths to the hash's code, so a binary links only the hashes
    // whose algorithms it names.
    hash: fn(&[u8]) -> Digest,
    start: fn(&[u8]) -> Active,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Id {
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

impl Algorithm {
    /// The length of this algorithm's digest, in bytes.
    pub fn output_len(&self) -> usize {
        self.output_len
    }
}

impl fmt::Debug for Algorithm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Algorithm")
            .field("id", &self.id)
            .field("output_len", &self.output_len)
            .finish()
    }
}

/// MD5, from [RFC 1321](https://www.rfc-editor.org/rfc/rfc1321), for legacy
/// protocols only: its collision resistance is broken.
///
/// Only hashing takes it: no HMAC, key derivation, or signature does.
pub static MD5: Algorithm = Algorithm {
    id: Id::Md5,
    output_len: md5::Md5Context::OUTPUT_SZ,
    hash: |data| Digest::new(&MD5, &md5::Md5State::new().finish_with(data)),
    start: Hashing::<Md5Context>::start,
};

/// SHA-1, for legacy protocols only: its collision resistance is broken.
///
/// HMAC-SHA1 does not rely on collision resistance, and remains required by
/// STUN (RFC 8489) and SRTP (RFC 3711). No signature algorithm accepts it.
pub static SHA1: Algorithm = Algorithm {
    id: Id::Sha1,
    output_len: sha1::Sha1Context::OUTPUT_SZ,
    hash: LegacySha1::hash,
    start: Hashing::<Sha1Context>::start,
};

/// SHA-256, from [FIPS 180-4](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf).
pub static SHA256: Algorithm = Algorithm {
    id: Id::Sha256,
    output_len: sha2::Sha256Context::OUTPUT_SZ,
    hash: Sha256::hash,
    start: Hashing::<Sha256Context>::start,
};

/// SHA-384, from [FIPS 180-4](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf).
pub static SHA384: Algorithm = Algorithm {
    id: Id::Sha384,
    output_len: sha2::Sha384Context::OUTPUT_SZ,
    hash: Sha384::hash,
    start: Hashing::<Sha384Context>::start,
};

/// SHA-512, from [FIPS 180-4](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf).
pub static SHA512: Algorithm = Algorithm {
    id: Id::Sha512,
    output_len: sha2::Sha512Context::OUTPUT_SZ,
    hash: Sha512::hash,
    start: Hashing::<Sha512Context>::start,
};

/// SHA-512/256: SHA-512 with its own initial value, truncated to 256 bits, from [FIPS 180-4](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.180-4.pdf).
pub static SHA512_256: Algorithm = Algorithm {
    id: Id::Sha512_256,
    output_len: sha2::Sha512_256Context::OUTPUT_SZ,
    hash: |data| {
        let output = sha2::Sha512_256Context::INITIAL.finish_with(data);
        Digest::new(&SHA512_256, &sha2::Sha512_256Context::truncate(&output))
    },
    start: Hashing::<Sha512_256Context>::start,
};

/// SHA3-256, from [FIPS 202](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf).
pub static SHA3_256: Algorithm = Algorithm {
    id: Id::Sha3_256,
    output_len: sha3::Sha3_256Context::OUTPUT_SZ,
    hash: one_shot::<Sha3_256Context>,
    start: Hashing::<Sha3_256Context>::start,
};

/// SHA3-384, from [FIPS 202](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf).
pub static SHA3_384: Algorithm = Algorithm {
    id: Id::Sha3_384,
    output_len: sha3::Sha3_384Context::OUTPUT_SZ,
    hash: one_shot::<Sha3_384Context>,
    start: Hashing::<Sha3_384Context>::start,
};

/// SHA3-512, from [FIPS 202](https://nvlpubs.nist.gov/nistpubs/FIPS/NIST.FIPS.202.pdf).
pub static SHA3_512: Algorithm = Algorithm {
    id: Id::Sha3_512,
    output_len: sha3::Sha3_512Context::OUTPUT_SZ,
    hash: one_shot::<Sha3_512Context>,
    start: Hashing::<Sha3_512Context>::start,
};

/// Hashes `data` in one go.
#[must_use]
pub fn digest(algorithm: &'static Algorithm, data: &[u8]) -> Digest {
    let _entry = Entry::new_secret();
    (algorithm.hash)(data)
}

/// An in-progress hash computation.
///
/// A clone forks the computation, so messages sharing a prefix hash it once.
#[derive(Clone)]
pub struct Context(Computation);

/// Copy the whole computation at once when cloning a context.
#[derive(Clone, Copy)]
#[repr(C, align(16))]
struct Computation {
    algorithm: &'static Algorithm,
    state: State,
}

// Keep the fresh tag separate from the value returned by `start`. With a
// pointer-sized tag there is no padding before that value on 64-bit targets,
// so LLVM can build it directly in the consuming finish's stack slot.
#[derive(Clone, Copy)]
#[repr(usize)]
#[expect(
    clippy::large_enum_variant,
    reason = "keep streaming hashes allocation-free and the computation Copy"
)]
enum State {
    Fresh,
    Started(Active),
}

// Each variant puts its ops pointer at the same offset. On 64-bit targets
// the hash context starts 32 bytes into the aligned computation, so its
// 16-byte lanes never straddle cache lines (see `mid::sha2`).
#[derive(Clone, Copy)]
#[repr(u8)]
enum Active {
    Md5(Hashing<Md5Context>),
    Sha1(Hashing<Sha1Context>),
    Sha256(Hashing<Sha256Context>),
    Sha384(Hashing<Sha384Context>),
    Sha512(Hashing<Sha512Context>),
    Sha512_256(Hashing<Sha512_256Context>),
    Sha3_256(Hashing<Sha3_256Context>),
    Sha3_384(Hashing<Sha3_384Context>),
    Sha3_512(Hashing<Sha3_512Context>),
}

impl State {
    #[inline]
    fn update(&mut self, algorithm: &Algorithm, data: &[u8]) {
        match self {
            Self::Fresh => *self = Self::Started((algorithm.start)(data)),
            Self::Started(active) => match active {
                Active::Md5(hashing) => hashing.update(data),
                Active::Sha1(hashing) => hashing.update(data),
                Active::Sha256(hashing) => hashing.update(data),
                Active::Sha384(hashing) => hashing.update(data),
                Active::Sha512(hashing) => hashing.update(data),
                Active::Sha512_256(hashing) => hashing.update(data),
                Active::Sha3_256(hashing) => hashing.update(data),
                Active::Sha3_384(hashing) => hashing.update(data),
                Active::Sha3_512(hashing) => hashing.update(data),
            },
        }
    }

    #[inline]
    fn finish(&self, algorithm: &Algorithm) -> Digest {
        match self {
            Self::Fresh => (algorithm.hash)(&[]),
            Self::Started(active) => match active {
                Active::Md5(hashing) => hashing.finish(),
                Active::Sha1(hashing) => hashing.finish(),
                Active::Sha256(hashing) => hashing.finish(),
                Active::Sha384(hashing) => hashing.finish(),
                Active::Sha512(hashing) => hashing.finish(),
                Active::Sha512_256(hashing) => hashing.finish(),
                Active::Sha3_256(hashing) => hashing.finish(),
                Active::Sha3_384(hashing) => hashing.finish(),
                Active::Sha3_512(hashing) => hashing.finish(),
            },
        }
    }
}

/// A hash context with its hash's code, which it reaches only through
/// `ops`: matching on [`Active`] then names no hash's code.
///
/// `ops` comes first, so every variant holds it at one offset and the match
/// folds to a single load rather than a jump per variant.
#[derive(Clone, Copy)]
#[repr(C)]
struct Hashing<C: Variant> {
    ops: &'static Ops<C>,
    context: C,
}

struct Ops<C> {
    update: fn(&mut C, &[u8]),
    finish: fn(&C) -> Digest,
}

impl<C: Variant> Hashing<C> {
    fn start(data: &[u8]) -> Active {
        let mut context = C::NEW;
        context.update(data);
        C::state(Self {
            ops: const {
                &Ops {
                    update: C::update,
                    finish: C::finish,
                }
            },
            context,
        })
    }

    fn update(&mut self, data: &[u8]) {
        (self.ops.update)(&mut self.context, data)
    }

    fn finish(&self) -> Digest {
        (self.ops.finish)(&self.context)
    }
}

/// A hash's context, as an [`Active`] variant holds it.
trait Variant: HashContext + Copy + 'static {
    /// A context before any input.
    // A constant rather than a function, so starting a context copies it
    // from read-only memory instead of building it on the stack.
    const NEW: Self;

    fn state(hashing: Hashing<Self>) -> Active;
}

macro_rules! variant {
    ($context:ty, $variant:ident, $new:expr) => {
        impl Variant for $context {
            const NEW: Self = $new;

            fn state(hashing: Hashing<Self>) -> Active {
                Active::$variant(hashing)
            }
        }
    };
}

variant!(Sha1Context, Sha1, Sha1Context(sha1::Sha1Context::new()));
variant!(
    Sha256Context,
    Sha256,
    Sha256Context(sha2::Sha256Context::new())
);
variant!(
    Sha384Context,
    Sha384,
    Sha384Context(sha2::Sha384Context::new())
);
variant!(
    Sha512Context,
    Sha512,
    Sha512Context(sha2::Sha512Context::new())
);
variant!(
    Sha512_256Context,
    Sha512_256,
    Sha512_256Context(sha2::Sha512_256Context::new())
);

/// MD5's context, which no [`Hash`] has: nothing keyed or signed takes MD5.
#[derive(Clone, Copy)]
struct Md5Context(md5::Md5Context);

// `HashContext` requires it of every context, as HMAC's keys hold some; no
// key holds the ones here, so nothing wipes them.
crate::zeroable!(Md5Context { 0 });

impl HashContext for Md5Context {
    #[inline(always)]
    fn update(&mut self, bytes: &[u8]) {
        self.0.update(bytes)
    }

    fn finish(&self) -> Digest {
        Digest::new(&MD5, &self.0.finish())
    }
}

variant!(Md5Context, Md5, Md5Context(md5::Md5Context::new()));

/// SHA-512/256's context, which no [`Hash`] has.
#[derive(Clone, Copy)]
struct Sha512_256Context(sha2::Sha512_256Context);

crate::zeroable!(Sha512_256Context { 0 });

impl HashContext for Sha512_256Context {
    #[inline(always)]
    fn update(&mut self, bytes: &[u8]) {
        self.0.update(bytes)
    }

    fn finish(&self) -> Digest {
        Digest::new(&SHA512_256, &self.0.finish())
    }
}

/// A SHA-3 context, which no [`Hash`] has: HMAC and signatures take only
/// SHA-1 and SHA-2.
macro_rules! sha3_context {
    ($name:ident, $variant:ident, $algorithm:ident) => {
        #[derive(Clone, Copy)]
        struct $name(sha3::$name);

        crate::zeroable!($name { 0 });

        impl HashContext for $name {
            fn update(&mut self, bytes: &[u8]) {
                self.0.update(bytes)
            }

            fn finish(&self) -> Digest {
                Digest::new(&$algorithm, &self.0.finish())
            }
        }

        variant!($name, $variant, $name(sha3::$name::new()));
    };
}

sha3_context!(Sha3_256Context, Sha3_256, SHA3_256);
sha3_context!(Sha3_384Context, Sha3_384, SHA3_384);
sha3_context!(Sha3_512Context, Sha3_512, SHA3_512);

/// Hashes `data` with a fresh `C`, for an algorithm with no [`Hash`].
fn one_shot<C: Variant>(data: &[u8]) -> Digest {
    let mut context = C::NEW;
    context.update(data);
    context.finish()
}

impl Context {
    /// Starts hashing with `algorithm`.
    // Inlined, so a context built in place, as by `Box::new`, writes just
    // its algorithm and tag there.
    #[inline]
    pub fn new(algorithm: &'static Algorithm) -> Self {
        Self(Computation {
            algorithm,
            state: State::Fresh,
        })
    }

    /// Adds `data` to the message.
    #[inline]
    pub fn update(&mut self, data: &[u8]) {
        // The compressors enter instead, so an update that only buffers skips
        // the cost of enabling DIT.
        self.0.state.update(self.0.algorithm, data);
    }

    /// Consumes the context and returns the digest of the message.
    #[inline]
    #[must_use]
    pub fn finish(self) -> Digest {
        let _entry = Entry::new_secret();
        self.0.state.finish(self.0.algorithm)
    }

    /// Returns the digest and starts a new message with the same algorithm.
    #[must_use]
    pub fn finish_reset(&mut self) -> Digest {
        let _entry = Entry::new_secret();
        let digest = self.0.state.finish(self.0.algorithm);
        self.0.state = State::Fresh;
        digest
    }
}

impl fmt::Debug for Context {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // An `Id`, not the static, so formatting links no hash's code.
        f.debug_struct("Context")
            .field("algorithm", &self.0.algorithm.id)
            .finish_non_exhaustive()
    }
}

/// The output of a hash function.
#[derive(Clone, Copy)]
pub struct Digest {
    algorithm: &'static Algorithm,
    value: [u8; MAX_OUTPUT_LEN],
}

pub(super) const MAX_OUTPUT_LEN: usize = sha2::Sha512Context::OUTPUT_SZ;

impl Digest {
    /// A digest of `algorithm` holding `value`, which must be its output length.
    pub(crate) fn new(algorithm: &'static Algorithm, value: &[u8]) -> Self {
        let mut digest = Self::zeroed(algorithm);
        digest.as_mut().copy_from_slice(value);
        digest
    }

    /// A zeroed digest of `algorithm`, for building one in place.
    pub(crate) fn zeroed(algorithm: &'static Algorithm) -> Self {
        Self {
            algorithm,
            value: [0; MAX_OUTPUT_LEN],
        }
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "every output_len is at most MAX_OUTPUT_LEN = value.len()"
    )]
    pub(crate) fn as_mut(&mut self) -> &mut [u8] {
        &mut self.value[..self.algorithm.output_len()]
    }

    pub(super) fn id(&self) -> Id {
        self.algorithm.id
    }

    /// Constant-time equality, `other` may not be truncated.
    pub(crate) fn ct_equal(&self, other: &[u8]) -> bool {
        ct::into_public(ct_equal(self.as_ref(), other))
    }
}

impl AsRef<[u8]> for Digest {
    #[expect(
        clippy::indexing_slicing,
        reason = "every output_len is at most MAX_OUTPUT_LEN = value.len()"
    )]
    fn as_ref(&self) -> &[u8] {
        &self.value[..self.algorithm.output_len()]
    }
}

impl fmt::Debug for Digest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Digest")
            .field("algorithm", &self.algorithm.id)
            .field("value", &self.as_ref())
            .finish()
    }
}

#[cfg(all(test, target_pointer_width = "64"))]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;

    // Each context starts on a 16-byte boundary of a 16-byte-aligned
    // `Context`, which `mid::sha2`'s layout test builds on.
    #[test]
    fn layout() {
        assert_eq!(align_of::<Context>(), 16);
        for algorithm in [&SHA256, &SHA384, &SHA512, &SHA512_256] {
            let mut ctx = Context::new(algorithm);
            ctx.update(&[]);
            let State::Started(active) = &ctx.0.state else {
                unreachable!()
            };
            let context: *const u8 = match active {
                Active::Sha256(hashing) => core::ptr::from_ref(&hashing.context).cast(),
                Active::Sha384(hashing) => core::ptr::from_ref(&hashing.context).cast(),
                Active::Sha512(hashing) => core::ptr::from_ref(&hashing.context).cast(),
                Active::Sha512_256(hashing) => core::ptr::from_ref(&hashing.context).cast(),
                _ => unreachable!(),
            };
            assert_eq!(
                (context as usize - core::ptr::from_ref(&ctx) as usize) % 16,
                0
            );
        }
    }
}
