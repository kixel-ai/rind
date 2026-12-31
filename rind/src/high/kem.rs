// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::fmt;
use core::panic::{RefUnwindSafe, UnwindSafe};

use crate::Error;
use crate::error::KeyFormatError;
use crate::low;
use crate::mid::mlkem::{self, FixedArray, Operations};
pub use crate::mid::mlkem::{MlKem512, MlKem768, MlKem1024};
use crate::mid::xwing;

// The marker is defined here rather than in `mid::xwing`, so that its
// `Algorithm` implementation, which names `high` items, stays in `high`, as
// `admin/structure` requires.
/// X-Wing: X25519 and ML-KEM-768, as draft-connolly-cfrg-xwing-kem defines
/// it.
#[derive(Debug)]
pub enum XWing {}

mod sealed {
    pub trait Sealed {}
    impl<P: super::Operations> Sealed for P {}
    impl Sealed for super::XWing {}
}

/// A key encapsulation algorithm: an ML-KEM parameter set, [`MlKem512`],
/// [`MlKem768`], or [`MlKem1024`], or [`XWing`], the hybrid of X25519 and
/// ML-KEM-768.
///
/// Each key, ciphertext, and secret names its algorithm, so a ciphertext of
/// one fails to compile against a key of another.
///
/// The key, seed, ciphertext and shared secret wrappers implement
/// [`UnwindSafe`] and [`RefUnwindSafe`] for any `A: Algorithm`. The trait
/// itself imposes neither bound on `A`.
pub trait Algorithm: sealed::Sealed + fmt::Debug + Sized + Plain {
    /// A decapsulation key.
    #[doc(hidden)]
    type DecapKey: Plain;
    /// An encapsulation key.
    #[doc(hidden)]
    type EncapKey: Plain + Clone;
    /// A ciphertext.
    #[doc(hidden)]
    type Ciphertext: Plain + Clone + AsRef<[u8]>;
    /// A shared secret.
    #[doc(hidden)]
    type SharedSecret: Plain + AsRef<[u8; 32]>;
    /// FIPS 203's 64-byte `d || z` for ML-KEM, or X-Wing's 32-byte private key.
    type SeedBytes: AsRef<[u8]> + AsMut<[u8]> + Copy + Send + Sync + Unpin + 'static;

    // The operations, each taking an `Internal`, which only rind can make, so
    // that no other crate calls them. Each algorithm's compile in rind, not in
    // each generic caller, as `Operations`'s do.
    #[doc(hidden)]
    fn generate(_: Internal) -> Result<(Pair<Self>, Self::SeedBytes), Error>;
    #[doc(hidden)]
    fn from_seed(_: Internal, seed: &Self::SeedBytes) -> Pair<Self>;
    #[doc(hidden)]
    fn zero_seed(_: Internal) -> Self::SeedBytes;
    #[doc(hidden)]
    fn seed_from_slice(_: Internal, seed: &[u8]) -> Option<Self::SeedBytes>;
    /// `public` is the encapsulation key `key` was made with: `key` holds no
    /// copy of it.
    #[doc(hidden)]
    fn decapsulate(
        _: Internal,
        key: &Self::DecapKey,
        public: &Self::EncapKey,
        ciphertext: &Self::Ciphertext,
    ) -> Self::SharedSecret;
    #[doc(hidden)]
    fn parse_encapsulation_key(_: Internal, bytes: &[u8]) -> Result<Self::EncapKey, Error>;
    #[doc(hidden)]
    fn encapsulation_key_bytes(_: Internal, key: &Self::EncapKey) -> &[u8];
    #[doc(hidden)]
    fn encapsulate(
        _: Internal,
        key: &Self::EncapKey,
    ) -> Result<(Self::SharedSecret, Self::Ciphertext), Error>;
    #[doc(hidden)]
    fn parse_ciphertext(_: Internal, bytes: &[u8]) -> Option<Self::Ciphertext>;
    /// Wipes and frees what a key holds only decoded, so that its holder's
    /// drop can wipe the rest of its value.
    #[doc(hidden)]
    fn free_decoded(_: Internal, key: &mut Self::EncapKey);
}

/// A decapsulation key and the encapsulation key it came with, of which it
/// holds no copy.
type Pair<A> = (<A as Algorithm>::DecapKey, <A as Algorithm>::EncapKey);

/// An ML-KEM parameter set, [`MlKem512`], [`MlKem768`], or [`MlKem1024`]:
/// the algorithms with FIPS 203's expanded decapsulation key, which X-Wing
/// lacks.
pub trait MlKem:
    Operations
    + Algorithm<
        DecapKey = mlkem::DecapKey<Self>,
        EncapKey = mlkem::EncapKey<Self>,
        Ciphertext = mlkem::Ciphertext<Self>,
        SharedSecret = mlkem::SharedSecret,
        SeedBytes = [u8; 64],
    >
{
}

impl<P: Operations> MlKem for P {}

/// The auto traits every key, ciphertext, and secret has, which a generic
/// caller may rely on. The types below add `UnwindSafe` and `RefUnwindSafe`
/// themselves: see UPSTREAM.md, "Aeneas cannot translate an auto trait's
/// built-in impl".
#[doc(hidden)]
pub trait Plain: Send + Sync + Unpin + 'static {}

impl<T: Send + Sync + Unpin + 'static> Plain for T {}

/// Proof that a call to an [`Algorithm`] method comes from rind: no other
/// crate can make one, though a generic caller can name the methods.
#[doc(hidden)]
#[derive(Clone, Copy)]
pub struct Internal(());

// Each ML-KEM parameter set, whose operations run under `Operations`'s MXCSR
// mitigation.
impl<P: Operations> Algorithm for P {
    type DecapKey = mlkem::DecapKey<P>;
    type EncapKey = mlkem::EncapKey<P>;
    type Ciphertext = mlkem::Ciphertext<P>;
    type SharedSecret = mlkem::SharedSecret;
    /// FIPS 203's `d || z`.
    type SeedBytes = [u8; 64];

    fn generate(_: Internal) -> Result<(Pair<Self>, Self::SeedBytes), Error> {
        mlkem::DecapKey::generate()
    }

    fn from_seed(_: Internal, seed: &Self::SeedBytes) -> Pair<Self> {
        mlkem::DecapKey::from_seed(seed)
    }

    fn zero_seed(_: Internal) -> Self::SeedBytes {
        [0; 64]
    }

    fn seed_from_slice(_: Internal, seed: &[u8]) -> Option<Self::SeedBytes> {
        Self::SeedBytes::from_slice(seed)
    }

    fn decapsulate(
        _: Internal,
        key: &Self::DecapKey,
        public: &Self::EncapKey,
        ciphertext: &Self::Ciphertext,
    ) -> Self::SharedSecret {
        key.decaps(public, ciphertext)
    }

    fn parse_encapsulation_key(_: Internal, bytes: &[u8]) -> Result<Self::EncapKey, Error> {
        let bytes = P::EncapKeyBytes::from_slice(bytes).ok_or(KeyFormatError::WrongLength)?;
        mlkem::EncapKey::from_bytes(&bytes)
    }

    fn encapsulation_key_bytes(_: Internal, key: &Self::EncapKey) -> &[u8] {
        key.as_bytes().as_ref()
    }

    fn encapsulate(
        _: Internal,
        key: &Self::EncapKey,
    ) -> Result<(Self::SharedSecret, Self::Ciphertext), Error> {
        key.encaps()
    }

    fn parse_ciphertext(_: Internal, bytes: &[u8]) -> Option<Self::Ciphertext> {
        mlkem::Ciphertext::from_slice(bytes)
    }

    fn free_decoded(_: Internal, key: &mut Self::EncapKey) {
        key.free_decoded();
    }
}

// X-Wing: the draft's key generation, encapsulation, and decapsulation over
// ML-KEM-768 and X25519, which `mid::xwing` composes.
impl Algorithm for XWing {
    type DecapKey = xwing::DecapKey;
    type EncapKey = xwing::EncapKey;
    type Ciphertext = xwing::Ciphertext;
    type SharedSecret = xwing::SharedSecret;
    type SeedBytes = [u8; xwing::SEED_LEN];

    fn generate(_: Internal) -> Result<(Pair<Self>, Self::SeedBytes), Error> {
        xwing::DecapKey::generate()
    }

    fn from_seed(_: Internal, seed: &Self::SeedBytes) -> Pair<Self> {
        xwing::DecapKey::from_seed(seed)
    }

    fn zero_seed(_: Internal) -> Self::SeedBytes {
        [0; xwing::SEED_LEN]
    }

    fn seed_from_slice(_: Internal, seed: &[u8]) -> Option<Self::SeedBytes> {
        Self::SeedBytes::from_slice(seed)
    }

    fn decapsulate(
        _: Internal,
        key: &Self::DecapKey,
        public: &Self::EncapKey,
        ciphertext: &Self::Ciphertext,
    ) -> Self::SharedSecret {
        key.decaps(public, ciphertext)
    }

    fn parse_encapsulation_key(_: Internal, bytes: &[u8]) -> Result<Self::EncapKey, Error> {
        xwing::EncapKey::from_bytes(bytes)
    }

    fn encapsulation_key_bytes(_: Internal, key: &Self::EncapKey) -> &[u8] {
        key.as_bytes()
    }

    fn encapsulate(
        _: Internal,
        key: &Self::EncapKey,
    ) -> Result<(Self::SharedSecret, Self::Ciphertext), Error> {
        key.encaps()
    }

    fn parse_ciphertext(_: Internal, bytes: &[u8]) -> Option<Self::Ciphertext> {
        xwing::Ciphertext::from_slice(bytes)
    }

    fn free_decoded(_: Internal, key: &mut Self::EncapKey) {
        key.free_decoded();
    }
}

/// A decapsulation key, which decapsulates any number of ciphertexts, and
/// its encapsulation key; wiped on drop.
pub struct DecapsulationKey<A: Algorithm> {
    key: A::DecapKey,
    public: EncapsulationKey<A>,
    seed: SeedSlot<A>,
}

/// The seed a key was generated or loaded from, if it was: `held` says
/// whether it was, so all zero bytes are still a seed.
struct SeedSlot<A: Algorithm> {
    bytes: A::SeedBytes,
    /// Whether `bytes` holds a seed: a `u64` rather than a `bool` or a
    /// word, so the key has no padding (asserted below), even on 32-bit
    /// targets where a `u64` aligns to eight bytes.
    held: u64,
}

// SAFETY: every `Algorithm`'s `SeedBytes` is a byte array, and `held` an integer.
low::zeroable!(unsafe impl<A: Algorithm> Zeroable for SeedSlot<A>);

impl<A: Algorithm> DecapsulationKey<A> {
    fn from_parts((key, public): Pair<A>, seed: Option<A::SeedBytes>) -> Self {
        Self {
            key,
            public: EncapsulationKey { key: public },
            seed: SeedSlot {
                held: seed.is_some().into(),
                bytes: match seed {
                    Some(seed) => seed,
                    None => A::zero_seed(Internal(())),
                },
            },
        }
    }

    /// Generates a decapsulation key from the system random source.
    pub fn generate() -> Result<Self, Error> {
        let (pair, seed) = A::generate(Internal(()))?;
        Ok(Self::from_parts(pair, Some(seed)))
    }

    /// Expands a seed into its key: 64 bytes for ML-KEM, FIPS 203's
    /// `d || z`, as `ML-KEM.KeyGen_internal` takes it, and 32 for X-Wing,
    /// the draft's private key, as `GenerateKeyPairDerand` takes it.
    ///
    /// ```compile_fail
    /// use rind::kem::{DecapsulationKey, MlKem768, XWing};
    /// let key = DecapsulationKey::<XWing>::from_seed(&[7; 32]);
    /// let seed = key.to_seed().unwrap();
    /// DecapsulationKey::<MlKem768>::from_seed(seed.as_bytes());
    /// ```
    pub fn from_seed(seed: &A::SeedBytes) -> Self {
        Self::from_parts(A::from_seed(Internal(()), seed), Some(*seed))
    }

    /// HPKE's serialized private key has a runtime-selected algorithm.
    pub(crate) fn from_hpke_seed(bytes: &[u8]) -> Result<Self, Error> {
        let seed = A::seed_from_slice(Internal(()), bytes).ok_or(KeyFormatError::WrongLength)?;
        Ok(Self::from_seed(&seed))
    }

    /// Returns the seed [`Self::from_seed`] loads, unless the key was loaded
    /// from ML-KEM's expanded form, which has none. An X-Wing key always has
    /// one.
    pub fn to_seed(&self) -> Option<Seed<A>> {
        if self.seed.held == 0 {
            return None;
        }
        let _entry = low::Entry::new_secret();
        low::Entry::assert_secret_held();
        Some(Seed(self.seed.bytes))
    }

    /// Returns the encapsulation key to send to the peer.
    pub fn public_key(&self) -> &EncapsulationKey<A> {
        &self.public
    }

    /// Recovers the secret the peer encapsulated in `ciphertext`.
    ///
    /// A tampered ciphertext yields an unrelated secret (ML-KEM's implicit
    /// rejection, which X-Wing keeps), so the peer learns nothing until the
    /// secret is used.
    #[must_use = "use the decapsulated shared secret"]
    pub fn decapsulate(&self, ciphertext: &Ciphertext<A>) -> SharedSecret<A> {
        SharedSecret(A::decapsulate(
            Internal(()),
            &self.key,
            &self.public.key,
            &ciphertext.0,
        ))
    }
}

// FIPS 203's expanded form, which only ML-KEM has: X-Wing's draft forbids
// sending its expanded key, so its key loads only from the seed.
impl<A: MlKem> DecapsulationKey<A> {
    /// Parses FIPS 203's expanded encoding of an ML-KEM decapsulation key,
    /// `dkPKE || ek || H(ek) || z`, as [`Self::to_bytes`] writes it.
    ///
    /// Fails with [`Error::KeyRejected`] for the wrong length, a coefficient
    /// not below q, or an `H(ek)` that is not its encapsulation key's
    /// (FIPS 203's decapsulation input check). Prefer [`Self::from_seed`]:
    /// a key loaded so has no seed to give back.
    pub fn new(bytes: &[u8]) -> Result<Self, Error> {
        let bytes = A::DecapKeyBytes::from_slice(bytes).ok_or(KeyFormatError::WrongLength)?;
        Ok(Self::from_parts(mlkem::DecapKey::parse(&bytes)?, None))
    }

    /// Encodes the key as FIPS 203's expanded form, which [`Self::new`]
    /// parses.
    pub fn to_bytes(&self) -> DecapsulationKeyBytes<A> {
        DecapsulationKeyBytes(self.key.as_bytes(&self.public.key))
    }
}

impl<A: Algorithm> Drop for DecapsulationKey<A> {
    fn drop(&mut self) {
        low::zeroise_value(&mut self.seed);
    }
}

/// A decapsulation key's seed, wiped on drop: 64 bytes for ML-KEM, `d || z`,
/// and 32 for X-Wing.
pub struct Seed<A: Algorithm>(A::SeedBytes);

impl<A: Algorithm> Seed<A> {
    /// Borrows the seed for [`DecapsulationKey::from_seed`].
    pub fn as_bytes(&self) -> &A::SeedBytes {
        &self.0
    }
}

impl<A: Algorithm> AsRef<[u8]> for Seed<A> {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

impl<A: Algorithm> fmt::Debug for Seed<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Seed").finish_non_exhaustive()
    }
}

impl<A: Algorithm> Drop for Seed<A> {
    fn drop(&mut self) {
        low::zeroise(self.0.as_mut());
    }
}

/// An ML-KEM decapsulation key in FIPS 203's expanded encoding, wiped on
/// drop.
pub struct DecapsulationKeyBytes<A: MlKem>(A::DecapKeyBytes);

impl<A: MlKem> AsRef<[u8]> for DecapsulationKeyBytes<A> {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

impl<A: MlKem> fmt::Debug for DecapsulationKeyBytes<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("DecapsulationKeyBytes")
            .finish_non_exhaustive()
    }
}

impl<A: MlKem> Drop for DecapsulationKeyBytes<A> {
    fn drop(&mut self) {
        low::zeroise(self.0.as_mut());
    }
}

// SAFETY: bytes, a hash and its flag, and a decoded form that is `None` once freed.
low::zeroable!(unsafe impl<A: Algorithm> Zeroable for EncapsulationKey<A>);

impl<A: Algorithm> fmt::Debug for DecapsulationKey<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("DecapsulationKey").finish_non_exhaustive()
    }
}

/// A public encapsulation key, wiped on drop.
pub struct EncapsulationKey<A: Algorithm> {
    key: A::EncapKey,
}

impl<A: Algorithm> EncapsulationKey<A> {
    /// Parses a peer's encapsulation key.
    ///
    /// Fails with [`Error::KeyRejected`] for the wrong length, or if its
    /// ML-KEM key fails FIPS-203's modulus check.
    pub fn new(bytes: &[u8]) -> Result<Self, Error> {
        Ok(Self {
            key: A::parse_encapsulation_key(Internal(()), bytes)?,
        })
    }

    /// Encapsulates a fresh random secret, returning the ciphertext to send
    /// to the key's holder and the secret.
    pub fn encapsulate(&self) -> Result<(Ciphertext<A>, SharedSecret<A>), Error> {
        let (secret, ciphertext) = A::encapsulate(Internal(()), &self.key)?;
        Ok((Ciphertext(ciphertext), SharedSecret(secret)))
    }
}

#[cfg(test)]
impl EncapsulationKey<XWing> {
    /// Encapsulates with the draft's `eseed`, as its test vectors do.
    pub(crate) fn encapsulate_with(
        &self,
        eseed: &[u8; 64],
    ) -> (Ciphertext<XWing>, SharedSecret<XWing>) {
        let (secret, ciphertext) = self.key.encaps_internal(eseed);
        (Ciphertext(ciphertext), SharedSecret(secret))
    }
}

impl<A: Algorithm> Clone for EncapsulationKey<A> {
    fn clone(&self) -> Self {
        Self {
            key: self.key.clone(),
        }
    }
}

impl<A: Algorithm> Drop for EncapsulationKey<A> {
    fn drop(&mut self) {
        A::free_decoded(Internal(()), &mut self.key);
        low::zeroise_value(self);
    }
}

impl<A: Algorithm> AsRef<[u8]> for EncapsulationKey<A> {
    fn as_ref(&self) -> &[u8] {
        A::encapsulation_key_bytes(Internal(()), &self.key)
    }
}

impl<A: Algorithm> fmt::Debug for EncapsulationKey<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("EncapsulationKey")
            .field(&self.as_ref())
            .finish()
    }
}

// Every algorithm's keys, ciphertexts, and secrets hold only owned data, with no
// interior mutability, so a panic leaves none half-changed behind a shared
// borrow. `Plain` cannot say so for a generic caller, since Aeneas translates no
// supertrait that is one of these two.
macro_rules! unwind_safe {
    ($($type:ident: $bound:ident),*) => {$(
        impl<A: $bound> UnwindSafe for $type<A> {}
        impl<A: $bound> RefUnwindSafe for $type<A> {}
    )*};
}
unwind_safe!(
    DecapsulationKey: Algorithm,
    EncapsulationKey: Algorithm,
    Seed: Algorithm,
    DecapsulationKeyBytes: MlKem,
    Ciphertext: Algorithm,
    SharedSecret: Algorithm
);

// What the impls above claim holds of each algorithm's own types, which carry no
// such impl.
const _: () = {
    const fn unwind_safe<T: UnwindSafe + RefUnwindSafe>() {}
    macro_rules! held {
        ($($a:ty),*) => {$(
            unwind_safe::<<$a as Algorithm>::DecapKey>();
            unwind_safe::<<$a as Algorithm>::EncapKey>();
            unwind_safe::<<$a as Algorithm>::Ciphertext>();
            unwind_safe::<<$a as Algorithm>::SharedSecret>();
            unwind_safe::<<$a as Algorithm>::SeedBytes>();
        )*};
    }
    held!(MlKem512, MlKem768, MlKem1024, XWing);
    unwind_safe::<<MlKem512 as mlkem::Params>::DecapKeyBytes>();
    unwind_safe::<<MlKem768 as mlkem::Params>::DecapKeyBytes>();
    unwind_safe::<<MlKem1024 as mlkem::Params>::DecapKeyBytes>();
};

// Moving a key calls `memcpy`, which from 8 KiB is glibc's `rep movsb` on
// AVX2 CPUs without FSRM. Valgrind counts that per byte, which would swamp
// real changes in the ML-KEM benchmarks.
const _: () = {
    macro_rules! small {
        ($($a:ty),*) => {$(
            assert!(size_of::<EncapsulationKey<$a>>() < 8192);
            assert!(size_of::<Result<EncapsulationKey<$a>, Error>>() < 8192);
            assert!(size_of::<DecapsulationKey<$a>>() < 8192);
            assert!(size_of::<Result<DecapsulationKey<$a>, Error>>() < 8192);
        )*};
    }
    small!(MlKem512, MlKem768, MlKem1024, XWing);
};

// Each field's drop wipes it, so a decapsulation key must hold no padding
// between or after its fields, which no wipe would reach.
const _: () = {
    macro_rules! unpadded {
        ($($a:ty),*) => {$(
            assert!(
                size_of::<DecapsulationKey<$a>>()
                    == size_of::<<$a as Algorithm>::DecapKey>()
                        + size_of::<EncapsulationKey<$a>>()
                        + size_of::<SeedSlot<$a>>()
            );
        )*};
    }
    unpadded!(MlKem512, MlKem768, MlKem1024, XWing);
};

#[cfg(test)]
impl<A: MlKem> EncapsulationKey<A> {
    /// Replays the message from an ML-KEM or HPKE test vector.
    pub(crate) fn encapsulate_message(&self, m: [u8; 32]) -> (Ciphertext<A>, SharedSecret<A>) {
        let _entry = low::Entry::new_secret();
        let (secret, ciphertext) = self.key.encaps_internal(mlkem::Message(m));
        (Ciphertext(ciphertext), SharedSecret(secret))
    }
}

/// A ciphertext carrying an encapsulated secret, to send to the key's holder.
#[must_use = "a KEM ciphertext must be sent or decapsulated"]
pub struct Ciphertext<A: Algorithm>(A::Ciphertext);

impl<A: Algorithm> Ciphertext<A> {
    /// Takes a ciphertext the peer sent.
    ///
    /// Fails with [`Error::WrongLength`] unless it is the algorithm's
    /// length.
    pub fn new(bytes: &[u8]) -> Result<Self, Error> {
        A::parse_ciphertext(Internal(()), bytes)
            .map(Self)
            .ok_or(Error::WrongLength)
    }
}

impl<A: Algorithm> Clone for Ciphertext<A> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl<A: Algorithm> fmt::Debug for Ciphertext<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Ciphertext").field(&self.as_ref()).finish()
    }
}

impl<A: Algorithm> AsRef<[u8]> for Ciphertext<A> {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

/// The secret both parties share, wiped on drop.
#[must_use]
pub struct SharedSecret<A: Algorithm>(A::SharedSecret);

impl<A: Algorithm> AsRef<[u8]> for SharedSecret<A> {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

impl<A: Algorithm> fmt::Debug for SharedSecret<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("SharedSecret").finish_non_exhaustive()
    }
}

#[cfg(test)]
mod tests {
    use serde::Deserialize;

    use super::*;
    use crate::low;
    use crate::test::{ExpectedResult, cctv, open_zst, wycheproof};

    /// Runs the generic test `f` for every parameter set.
    macro_rules! each_set {
        ($f:ident) => {
            $f::<MlKem512>();
            $f::<MlKem768>();
            $f::<MlKem1024>();
        };
    }

    #[derive(Deserialize, Debug)]
    struct KemTest {
        #[serde(rename = "tcId")]
        id: usize,
        #[serde(default, with = "hex::serde")]
        seed: Vec<u8>,
        #[serde(default, with = "hex::serde")]
        ek: Vec<u8>,
        #[serde(default, with = "hex::serde")]
        m: Vec<u8>,
        #[serde(default, with = "hex::serde")]
        c: Vec<u8>,
        #[serde(default, rename = "K", with = "hex::serde")]
        k: Vec<u8>,
        result: ExpectedResult,
    }

    /// The parameter set's size, as file names spell it: `512`, `768`, or
    /// `1024`.
    fn size<A: Operations>() -> &'static str {
        A::NAME.trim_start_matches("ML-KEM-")
    }

    fn secret_bytes<A: Algorithm>(secret: &SharedSecret<A>) -> Vec<u8> {
        let mut bytes = secret.as_ref().to_vec();
        low::ct::public_slice(&mut bytes);
        bytes
    }

    fn keygen<A: Operations>(seed: &[u8]) -> (mlkem::DecapKey<A>, mlkem::EncapKey<A>) {
        mlkem::DecapKey::keygen_internal(&seed.try_into().unwrap())
    }

    fn encaps<A: MlKem>(key: &EncapsulationKey<A>, m: &[u8]) -> (Vec<u8>, Ciphertext<A>) {
        let (ciphertext, secret) = key.encapsulate_message(m.try_into().unwrap());
        (secret_bytes(&secret), ciphertext)
    }

    /// The expanded decapsulation key `dk`, or `None` if rind refuses it.
    fn expanded<A: Operations>(dk: &[u8]) -> Option<DecapsulationKey<A>> {
        DecapsulationKey::new(dk).ok()
    }

    fn decapsulate<A: Algorithm>(key: &DecapsulationKey<A>, c: &[u8]) -> Result<Vec<u8>, Error> {
        Ciphertext::new(c).map(|c| secret_bytes(&key.decapsulate(&c)))
    }

    #[test]
    fn wycheproof_encaps() {
        fn check<A: MlKem>() {
            let file = format!("mlkem_{}_encaps_test.json", size::<A>());
            for test in wycheproof::<KemTest>(&file) {
                let result = EncapsulationKey::<A>::new(&test.ek).map(|key| encaps(&key, &test.m));
                match (test.result, &result) {
                    (ExpectedResult::Valid, Ok((secret, ciphertext))) => {
                        assert_eq!(secret, &test.k, "{}", test.id);
                        assert_eq!(ciphertext.as_ref(), &test.c, "{}", test.id);
                    }
                    (ExpectedResult::Invalid, Err(Error::KeyRejected(_))) => {}
                    _ => panic!("{}: expected {:?} got {:?}", test.id, test.result, result),
                }
            }
        }
        each_set!(check);
    }

    // CCTV's keys come from FIPS 203's draft, whose key generation lacked
    // `k` in `G(d || k)`, so these check encapsulation and decapsulation,
    // which the final standard kept, from the encoded keys.
    fn cctv_encaps_decaps<A: MlKem>(record: &[(String, Vec<u8>)]) {
        let ek = EncapsulationKey::<A>::new(cctv_value(record, "ek")).unwrap();
        let (secret, ciphertext) = encaps(&ek, cctv_value(record, "m"));
        assert_eq!(ciphertext.as_ref(), cctv_value(record, "c"));
        assert_eq!(secret, cctv_value(record, "K"));

        let dk = expanded::<A>(cctv_value(record, "dk")).unwrap();
        assert_eq!(dk.public_key().as_ref(), cctv_value(record, "ek"));
        let secret = decapsulate(&dk, cctv_value(record, "c")).unwrap();
        assert_eq!(secret, cctv_value(record, "K"));
    }

    // One key's every intermediate value, of which we check the results.
    #[test]
    fn cctv_intermediate() {
        fn check<A: MlKem>() {
            for record in cctv_records(&format!("ML-KEM/intermediate/{}.txt", A::NAME)) {
                cctv_encaps_decaps::<A>(&record);
            }
        }
        each_set!(check);
    }

    // Keys whose matrix needs over 575 bytes of SHAKE-128 to sample.
    #[test]
    fn cctv_unlucky_sample() {
        fn check<A: MlKem>() {
            for record in cctv_records(&format!("ML-KEM/unluckysample/{}.txt", A::NAME)) {
                cctv_encaps_decaps::<A>(&record);
            }
        }
        each_set!(check);
    }

    // A ciphertext that matches the re-encryption up to a zero byte, which a
    // `strcmp` comparison would accept.
    #[test]
    fn cctv_strcmp() {
        fn check<A: MlKem>() {
            for record in cctv_records(&format!("ML-KEM/strcmp/{}.txt", A::NAME)) {
                let key = expanded::<A>(cctv_value(&record, "dk")).unwrap();
                let secret = decapsulate(&key, cctv_value(&record, "c")).unwrap();
                assert_eq!(secret, cctv_value(&record, "K"));
            }
        }
        each_set!(check);
    }

    // BoringSSL's EVP tests: rind has the raw encodings, not the SPKI or
    // PKCS#8 ones, so of the keys it takes the seeds.
    #[test]
    fn boringssl_evp() {
        use crate::test::file_test::tests;

        fn check<A: MlKem>() {
            let mut keys = std::collections::HashMap::new();
            for test in tests("boringssl/crypto/evp/test/mlkem_tests.txt") {
                if test.get("Algorithm").is_some_and(|alg| alg != A::NAME) {
                    continue;
                }
                if let Some(name) = test.get("Key") {
                    if test.get("Error").is_some() {
                        continue;
                    }
                    let seed = match test.get("PrivateSeed") {
                        Some(_) => test.bytes("PrivateSeed"),
                        // A seed-only PKCS#8 key ends in its 64-byte seed.
                        None => test.bytes("PKCS8")[22..].to_vec(),
                    };
                    let key = DecapsulationKey::<A>::from_seed(seed.as_slice().try_into().unwrap());
                    if test.get("RawPublic").is_some() {
                        assert_eq!(key.public_key().as_ref(), test.bytes("RawPublic"), "{test}");
                    }
                    keys.insert(name.to_string(), key);
                } else if let Some(name) = test.get("Decapsulate") {
                    // Each key's tests follow its own `Key` line.
                    let Some(key) = keys.get(name.trim_end_matches("/Private")) else {
                        continue;
                    };
                    let result = decapsulate(key, &test.bytes("Input"));
                    match test.get("DecapsulateFail") {
                        Some(_) => assert_eq!(result, Err(Error::WrongLength), "{test}"),
                        None => assert_eq!(result, Ok(test.bytes("Output")), "{test}"),
                    }
                } else if let Some(name) = test.get("Encapsulate") {
                    let Some(key) = keys.get(name) else {
                        continue;
                    };
                    let ek = key.public_key();
                    if test.get("Entropy").is_none() {
                        let (ciphertext, secret) = ek.encapsulate().unwrap();
                        let decapsulated = key.decapsulate(&ciphertext);
                        assert_eq!(secret_bytes(&decapsulated), secret_bytes(&secret), "{test}");
                        continue;
                    }
                    let (secret, ciphertext) = encaps(ek, &test.bytes("Entropy"));
                    assert_eq!(ciphertext.as_ref(), test.bytes("Ciphertext"), "{test}");
                    assert_eq!(secret, test.bytes("Secret"), "{test}");
                } else if let Some(name) = test.get("EncapsulateDecapsulate") {
                    let Some(key) = keys.get(name.trim_end_matches("/Private")) else {
                        continue;
                    };
                    let (ciphertext, secret) = key.public_key().encapsulate().unwrap();
                    let decapsulated = key.decapsulate(&ciphertext);
                    assert_eq!(secret_bytes(&decapsulated), secret_bytes(&secret), "{test}");
                } else {
                    panic!("{test}: unexpected test");
                }
            }
            assert!(!keys.is_empty(), "{}", A::NAME);
        }
        check::<MlKem768>();
        check::<MlKem1024>();
    }

    /// Reads a CCTV file of `name = hex` lines, each blank-line-separated record
    /// as its values in order.
    fn cctv_records(name: &str) -> Vec<Vec<(String, Vec<u8>)>> {
        let text = std::io::read_to_string(cctv(name)).unwrap();
        let records: Vec<_> = text
            .split("\n\n")
            .map(|record| {
                record
                    .lines()
                    .map(|line| {
                        let (name, value) =
                            line.split_once(" = ").expect("expected `name = value`");
                        (name.to_string(), hex::decode(value).unwrap_or_default())
                    })
                    .collect::<Vec<_>>()
            })
            .filter(|record| !record.is_empty())
            .collect();
        assert!(!records.is_empty(), "{name} has no records");
        records
    }

    /// The first value named `name` in a CCTV record.
    fn cctv_value<'a>(record: &'a [(String, Vec<u8>)], name: &str) -> &'a [u8] {
        &record
            .iter()
            .find(|(n, _)| n == name)
            .unwrap_or_else(|| panic!("record lacks {name}"))
            .1
    }

    #[test]
    fn wycheproof_decaps() {
        fn check<A: Operations>() {
            let file = format!("mlkem_{}_test.json", size::<A>());
            for test in wycheproof::<KemTest>(&file) {
                let Ok(seed) = test.seed.as_slice().try_into() else {
                    assert_eq!(test.result, ExpectedResult::Invalid, "{}", test.id);
                    continue;
                };
                let key = DecapsulationKey::<A>::from_seed(seed);
                assert_eq!(key.public_key().as_ref(), &test.ek, "{}", test.id);
                let result = decapsulate(&key, &test.c);
                match (test.result, &result) {
                    (ExpectedResult::Valid, Ok(secret)) => {
                        assert_eq!(secret, &test.k, "{}", test.id)
                    }
                    (ExpectedResult::Invalid, Err(Error::WrongLength)) => {}
                    _ => panic!("{}: expected {:?} got {:?}", test.id, test.result, result),
                }
            }
        }
        each_set!(check);
    }

    /// An expanded key with a coefficient of q or more in its secret
    /// vector, or in its encapsulation key's, is refused for its modulus.
    #[test]
    fn expanded_key_modulus() {
        fn check<A: Operations>() {
            let key = DecapsulationKey::<A>::from_seed(&[7; 64]);
            let dk = low::ct::into_public(key.to_bytes()).as_ref().to_vec();
            // `dkPKE` and `ek`'s `t_hat` are each the length of `ek` less
            // its 32-byte `rho`.
            let vector = key.public_key().as_ref().len() - 32;
            for start in [0, vector] {
                let mut bad = dk.clone();
                // The first coefficient becomes 4095.
                bad[start] = 0xff;
                bad[start + 1] |= 0x0f;
                assert_eq!(
                    DecapsulationKey::<A>::new(&bad).err(),
                    Some(KeyFormatError::MlKemModulus.into()),
                    "{} at {start}",
                    A::NAME
                );
            }
        }
        each_set!(check);
    }

    // Encapsulation keys with one coefficient from q to 4095, for every value
    // and position.
    #[test]
    fn cctv_modulus() {
        fn check<A: Operations>(want: usize) {
            use std::io::BufRead;

            let file = cctv(&format!("ML-KEM/modulus/{}.txt", A::NAME));
            let mut count = 0;
            for line in file.lines() {
                let ek = hex::decode(line.unwrap()).unwrap();
                assert_eq!(
                    EncapsulationKey::<A>::new(&ek).err(),
                    Some(KeyFormatError::MlKemModulus.into())
                );
                count += 1;
            }
            assert_eq!(count, want, "{}", A::NAME);
        }
        check::<MlKem512>(775);
        check::<MlKem768>(780);
        check::<MlKem1024>(1040);
    }

    // CCTV's pq-crystals vectors, as Go's `crypto/mlkem` updated them for
    // the final FIPS 203 (`TestAccumulated`, golang/go@73de90f): each test
    // draws its inputs from one SHAKE-128 stream and hashes its outputs into
    // another. 10 000 tests run always, and the million SLOW_TESTS asks for.
    #[test]
    fn cctv_accumulated() {
        use crate::mid::sha3::{Shake128, Shake128Sponge};

        let tier = std::env::var_os("RIND_TEST_MLKEM_CCTV_DIR").map(|dir| {
            #[cfg(rind_backend = "x86_64")]
            let tier = low::mlkem768_vg::cctv_tier();
            #[cfg(rind_backend = "aarch64")]
            let tier = if low::mlkem_keygen_interleaves() {
                "sha3"
            } else {
                "neon"
            };
            #[cfg(not(any(rind_backend = "x86_64", rind_backend = "aarch64")))]
            let tier = "portable";
            (tier, std::path::PathBuf::from(dir).join(tier))
        });
        let slow = std::env::var_os("SLOW_TESTS").is_some()
            && !tier
                .as_ref()
                .is_some_and(|(_, passed)| passed.try_exists().unwrap());
        let tests = if slow { 1_000_000 } else { 10_000 };
        if let Some((tier, _)) = &tier {
            println!("ML-KEM-768 {tier} runs {tests} cases");
        }

        let mut rng = Shake128::new(&Shake128Sponge::new());
        let mut acc = Shake128Sponge::new();
        let hash = |acc: &Shake128Sponge| {
            let mut out = [0u8; 32];
            acc.finish().squeeze(&mut out);
            hex::encode(out)
        };
        for i in 1..=tests {
            let mut seed = [0u8; 64];
            let mut m = [0u8; 32];
            let mut ct = [0u8; 1088];
            rng.read(&mut seed);
            rng.read(&mut m);
            rng.read(&mut ct);

            let key = DecapsulationKey::<MlKem768>::from_seed(&seed);
            let (secret, ciphertext) = encaps(key.public_key(), &m);
            assert_eq!(decapsulate(&key, ciphertext.as_ref()).unwrap(), secret);
            let rejected = decapsulate(&key, &ct).unwrap();

            acc.absorb(key.public_key().as_ref());
            acc.absorb(ciphertext.as_ref());
            acc.absorb(&secret);
            acc.absorb(&rejected);

            match i {
                10_000 => assert_eq!(
                    hash(&acc),
                    "8a518cc63da366322a8e7a818c7a0d63483cb3528d34a4cf42f35d5ad73f22fc"
                ),
                1_000_000 => assert_eq!(
                    hash(&acc),
                    "424bf8f0e8ae99b78d788a6e2e8e9cdaf9773fc0c08a6f433507cb559edfd0f0"
                ),
                _ => {}
            }
        }
        if slow && let Some((_, passed)) = tier {
            std::fs::write(passed, []).unwrap();
        }
    }

    // BoringSSL's key generation, encapsulation, and decapsulation vectors,
    // NIST's among them, for ML-KEM-768 and ML-KEM-1024.
    #[test]
    fn boringssl() {
        use crate::test::file_test::tests;

        fn check<A: Operations>() {
            let file =
                |name: &str| format!("boringssl/crypto/mlkem/mlkem{}_{name}.txt", size::<A>());

            for test in tests(&file("keygen_tests")) {
                let (key, ek) = keygen::<A>(&test.bytes("seed"));
                let public = ek.as_bytes().clone();
                assert_eq!(public.as_ref(), test.bytes("public_key"), "{test}");
                let private = low::ct::into_public(key.as_bytes(&ek));
                assert_eq!(private.as_ref(), test.bytes("private_key"), "{test}");
            }

            for test in tests(&file("nist_keygen_tests")) {
                let (key, ek) = keygen::<A>(&[test.bytes("d"), test.bytes("z")].concat());
                let public = ek.as_bytes().clone();
                assert_eq!(public.as_ref(), test.bytes("ek"), "{test}");
                let private = low::ct::into_public(key.as_bytes(&ek));
                assert_eq!(private.as_ref(), test.bytes("dk"), "{test}");
            }

            for test in tests(&file("encap_tests")) {
                let key = EncapsulationKey::<A>::new(&test.bytes("public_key"));
                match test.str("result") {
                    "pass" => {
                        let (secret, ciphertext) = encaps(&key.unwrap(), &test.bytes("entropy"));
                        assert_eq!(ciphertext.as_ref(), test.bytes("ciphertext"), "{test}");
                        assert_eq!(secret, test.bytes("shared_secret"), "{test}");
                    }
                    _ => assert!(matches!(key, Err(Error::KeyRejected(_))), "{test}"),
                }
            }

            // A malformed key is refused as it loads, rather than failing its
            // decapsulation.
            for test in tests(&file("decap_tests")) {
                let Some(key) = expanded::<A>(&test.bytes("private_key")) else {
                    assert_eq!(test.str("result"), "fail", "{test}");
                    continue;
                };
                let result = decapsulate(&key, &test.bytes("ciphertext"));
                match test.str("result") {
                    "pass" => assert_eq!(result, Ok(test.bytes("shared_secret")), "{test}"),
                    _ => assert_eq!(result, Err(Error::WrongLength), "{test}"),
                }
            }

            for test in tests(&file("nist_decap_tests")) {
                let key = expanded::<A>(&test.bytes("dk")).unwrap();
                let secret = decapsulate(&key, &test.bytes("c")).unwrap();
                assert_eq!(secret, test.bytes("k"), "{test}");
            }
        }
        check::<MlKem768>();
        check::<MlKem1024>();
    }

    // draft-connolly-cfrg-xwing-kem's Appendix C, as its repository holds it.
    #[derive(Deserialize)]
    struct XWingVector {
        #[serde(with = "hex::serde")]
        seed: Vec<u8>,
        #[serde(with = "hex::serde")]
        sk: Vec<u8>,
        #[serde(with = "hex::serde")]
        pk: Vec<u8>,
        #[serde(with = "hex::serde")]
        eseed: Vec<u8>,
        #[serde(with = "hex::serde")]
        ct: Vec<u8>,
        #[serde(with = "hex::serde")]
        ss: Vec<u8>,
    }

    // The KEM fields in draft-ietf-hpke-pq's Appendix A.
    // `skRm` is the derived seed and `ikmE` is the encapsulation randomness.
    #[derive(Deserialize)]
    struct HpkePqVector {
        kem_id: u16,
        #[serde(rename = "ikmE", with = "hex::serde")]
        ikm_e: Vec<u8>,
        #[serde(rename = "skRm", with = "hex::serde")]
        sk_rm: Vec<u8>,
        #[serde(rename = "pkRm", with = "hex::serde")]
        pk_rm: Vec<u8>,
        #[serde(with = "hex::serde")]
        enc: Vec<u8>,
        #[serde(with = "hex::serde")]
        shared_secret: Vec<u8>,
    }

    /// The draft's `EncapsulateDerand` of `eseed` to `key`: its secret and
    /// ciphertext.
    fn xwing_encaps(key: &EncapsulationKey<XWing>, eseed: &[u8]) -> (Vec<u8>, Ciphertext<XWing>) {
        // A copy, since encapsulation marks its randomness secret in place.
        let (ciphertext, secret) = key.encapsulate_with(&eseed.try_into().unwrap());
        (secret_bytes(&secret), ciphertext)
    }

    /// The bytes of the seed `key` exports.
    fn seed_bytes<A: Algorithm>(key: &DecapsulationKey<A>) -> Vec<u8> {
        let mut bytes = key.to_seed().unwrap().as_ref().to_vec();
        low::ct::public_slice(&mut bytes);
        bytes
    }

    // The draft's three vectors: key generation from the seed, then
    // encapsulation of the `eseed`, then decapsulation of its ciphertext.
    #[test]
    fn xwing_draft_vectors() {
        let vectors: Vec<XWingVector> =
            serde_json::from_reader(open_zst("vectors/xwing/spec/test-vectors.json")).unwrap();
        assert_eq!(vectors.len(), 3);
        for (i, v) in vectors.iter().enumerate() {
            assert_eq!(v.seed, v.sk, "{i}");
            let key = DecapsulationKey::<XWing>::from_seed(v.sk.as_slice().try_into().unwrap());
            assert_eq!(key.public_key().as_ref(), v.pk, "{i}");
            assert_eq!(seed_bytes(&key), v.seed, "{i}");

            let ek = EncapsulationKey::<XWing>::new(&v.pk).unwrap();
            let (secret, ciphertext) = xwing_encaps(&ek, &v.eseed);
            assert_eq!(ciphertext.as_ref(), v.ct, "{i}");
            assert_eq!(secret, v.ss, "{i}");
            assert_eq!(decapsulate(&key, &v.ct).unwrap(), v.ss, "{i}");
        }
    }

    #[test]
    fn hpke_pq_kem_vectors() {
        fn check<A: Algorithm>(
            v: &HpkePqVector,
            encapsulate: impl FnOnce(&EncapsulationKey<A>, &[u8]) -> (Vec<u8>, Ciphertext<A>),
        ) {
            let key = DecapsulationKey::<A>::from_hpke_seed(&v.sk_rm).unwrap();
            assert_eq!(key.public_key().as_ref(), v.pk_rm);
            assert_eq!(seed_bytes(&key), v.sk_rm);

            let ek = EncapsulationKey::<A>::new(&v.pk_rm).unwrap();
            let (secret, ciphertext) = encapsulate(&ek, &v.ikm_e);
            assert_eq!(ciphertext.as_ref(), v.enc);
            assert_eq!(secret, v.shared_secret);
            assert_eq!(decapsulate(&key, &v.enc).unwrap(), v.shared_secret);
        }

        let file = open_zst("vectors/hpke-pq/test-vectors.json");
        let mut ids = Vec::new();
        for vector in serde_json::Deserializer::from_reader(file).into_iter::<HpkePqVector>() {
            let v = vector.unwrap();
            match v.kem_id {
                0x0040 => check::<MlKem512>(&v, encaps),
                0x0041 => check::<MlKem768>(&v, encaps),
                0x0042 => check::<MlKem1024>(&v, encaps),
                0x647a => check::<XWing>(&v, xwing_encaps),
                id => panic!("unexpected KEM {id:#06x}"),
            }
            ids.push(v.kem_id);
        }
        ids.sort_unstable();
        assert_eq!(ids, [0x0040, 0x0041, 0x0042, 0x0042, 0x647a, 0x647a]);
    }

    // What X-Wing refuses: a key or ciphertext of the wrong length,
    // and an ML-KEM key that fails FIPS 203's modulus check. The X25519 half
    // of a key is any 32 bytes.
    #[test]
    fn xwing_refuses_malformed() {
        let key = DecapsulationKey::<XWing>::from_seed(&[7; 32]);
        let pk = key.public_key().as_ref().to_vec();
        let (ciphertext, _) = key.public_key().encapsulate().unwrap();

        for len in [0, 31, 1184, 1215, 1217, 1248] {
            let mut bytes = pk.clone();
            bytes.resize(len, 0);
            assert_eq!(
                EncapsulationKey::<XWing>::new(&bytes).err(),
                Some(KeyFormatError::WrongLength.into()),
                "{len}"
            );
        }
        let mut bytes = pk.clone();
        bytes[..2].copy_from_slice(&[0xff, 0x0f]);
        assert_eq!(
            EncapsulationKey::<XWing>::new(&bytes).err(),
            Some(KeyFormatError::MlKemModulus.into())
        );
        let mut bytes = pk.clone();
        bytes[1184..].fill(0xff);
        assert!(EncapsulationKey::<XWing>::new(&bytes).is_ok());

        for len in [0, 1088, 1119, 1121] {
            let mut bytes = ciphertext.as_ref().to_vec();
            bytes.resize(len, 0);
            assert_eq!(
                Ciphertext::<XWing>::new(&bytes).err(),
                Some(Error::WrongLength)
            );
        }
    }
}
