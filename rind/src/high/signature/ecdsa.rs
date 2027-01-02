// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! ECDSA's public API: key pairs, public keys, and the algorithms each is
//! bound to.

use core::fmt;
use core::panic::{RefUnwindSafe, UnwindSafe};

use super::{Buffer, Sec1};
#[cfg(feature = "alloc")]
use super::{MAX_CURVE_PKCS8_LEN, MAX_CURVE_SPKI_LEN, Pkcs8, Spki};
use crate::error::{Error, KeyFormatError};
#[cfg(any(feature = "alloc", test))]
use crate::high::asn1;
use crate::high::curve::{
    Curve, MAX_SCALAR_LEN, MAX_UNCOMPRESSED_PUBLIC_KEY_LEN, P256, P384, P521,
};
use crate::high::digest::{self, Digest};
use crate::high::ecdsa::{self, EncodedPoint};
use crate::high::hash::{self, SignatureHash};
use crate::high::{sec1, spki};
use crate::low::{self, zeroable};
use crate::mid::{p256, p384, p521};

/// An ECDSA curve, hash and signature encoding. This trait is sealed.
#[expect(
    private_bounds,
    reason = "only rind selects curve and encoding implementations"
)]
pub trait Scheme: Operations<Self::ScalarBytes> + Send + Sync + 'static {
    /// The hash used for messages and precomputed digests.
    type Hash: digest::Algorithm;
    /// A big-endian scalar of exactly the curve's width.
    type ScalarBytes: AsRef<[u8]> + Copy + Send + Sync;
}

trait Operations<B> {
    type Curve: Curve<PublicKey: Clone + Send + Sync, PrivateKey: Send + Sync>;
    type Hasher: SignatureHash;
    type Encoding: Encoding;

    fn decompress<'a>(point: &[u8], output: &'a mut [u8]) -> Result<&'a [u8], Error>;
    fn scalar(key: &ecdsa::SigningKey<Self::Curve>) -> B;
}

macro_rules! scheme {
    ($name:ident, $curve:ident, $mid:ident, $len:literal, $hash:ident, $encoding:ident) => {
        #[doc = concat!("ECDSA on ", stringify!($curve), " with ", stringify!($hash), " and ", stringify!($encoding), " signatures.")]
        #[derive(Clone, Copy, Debug)]
        pub enum $name {}

        impl Scheme for $name {
            type Hash = digest::$hash;
            type ScalarBytes = [u8; $len];
        }

        impl Operations<[u8; $len]> for $name {
            type Curve = $curve;
            type Hasher = hash::$hash;
            type Encoding = $encoding;

            fn decompress<'a>(point: &[u8], output: &'a mut [u8]) -> Result<&'a [u8], Error> {
                $mid::PublicKey::decompress(point, output)
            }

            fn scalar(key: &ecdsa::SigningKey<$curve>) -> [u8; $len] {
                encode_scalar(key)
            }
        }

        // Aeneas cannot translate unwind-safety supertraits. Check the
        // fields covered by the generic impls for every sealed scheme.
        const _: () = {
            const fn unwind_safe<T: UnwindSafe + RefUnwindSafe>() {}
            unwind_safe::<ecdsa::SigningKey<$curve>>();
            unwind_safe::<ecdsa::VerifyingKey<$curve>>();
            unwind_safe::<EncodedPoint>();
            unwind_safe::<<$name as Scheme>::ScalarBytes>();
            assert!($len == <$mid::Scalar as crate::high::curve::Scalar>::LEN_BYTES);
        };
    };
}

scheme!(P256Sha256Asn1, P256, p256, 32, Sha256, Asn1);
scheme!(P256Sha256Fixed, P256, p256, 32, Sha256, Fixed);
scheme!(P256Sha384Asn1, P256, p256, 32, Sha384, Asn1);
scheme!(P256Sha384Fixed, P256, p256, 32, Sha384, Fixed);
scheme!(P256Sha512Asn1, P256, p256, 32, Sha512, Asn1);
scheme!(P256Sha512Fixed, P256, p256, 32, Sha512, Fixed);
scheme!(P384Sha256Asn1, P384, p384, 48, Sha256, Asn1);
scheme!(P384Sha256Fixed, P384, p384, 48, Sha256, Fixed);
scheme!(P384Sha384Asn1, P384, p384, 48, Sha384, Asn1);
scheme!(P384Sha384Fixed, P384, p384, 48, Sha384, Fixed);
scheme!(P384Sha512Asn1, P384, p384, 48, Sha512, Asn1);
scheme!(P384Sha512Fixed, P384, p384, 48, Sha512, Fixed);
scheme!(P521Sha256Asn1, P521, p521, 66, Sha256, Asn1);
scheme!(P521Sha256Fixed, P521, p521, 66, Sha256, Fixed);
scheme!(P521Sha384Asn1, P521, p521, 66, Sha384, Asn1);
scheme!(P521Sha384Fixed, P521, p521, 66, Sha384, Fixed);
scheme!(P521Sha512Asn1, P521, p521, 66, Sha512, Asn1);
scheme!(P521Sha512Fixed, P521, p521, 66, Sha512, Fixed);

/// An ECDSA signature encoding.
trait Encoding {
    fn verify<C: Curve, H: SignatureHash>(
        key: &ecdsa::VerifyingKey<C>,
        signature: &[u8],
        message: &[u8],
    ) -> Result<(), Error>;

    fn sign<'a, C: Curve, H: SignatureHash>(
        key: &ecdsa::SigningKey<C>,
        output: &'a mut [u8],
        message: &[u8],
    ) -> Result<&'a [u8], Error>;

    fn verify_digest<C: Curve>(
        key: &ecdsa::VerifyingKey<C>,
        signature: &[u8],
        digest: &[u8],
    ) -> Result<(), Error>;

    /// Signs `digest`, drawing the nonce through `H`.
    fn sign_digest<'a, C: Curve, H: SignatureHash>(
        key: &ecdsa::SigningKey<C>,
        output: &'a mut [u8],
        digest: &[u8],
    ) -> Result<&'a [u8], Error>;
}

/// DER Ecdsa-Sig-Value.
struct Asn1;

impl Encoding for Asn1 {
    fn verify<C: Curve, H: SignatureHash>(
        key: &ecdsa::VerifyingKey<C>,
        signature: &[u8],
        message: &[u8],
    ) -> Result<(), Error> {
        key.verify_asn1::<H>(message, signature)
    }

    fn sign<'a, C: Curve, H: SignatureHash>(
        key: &ecdsa::SigningKey<C>,
        output: &'a mut [u8],
        message: &[u8],
    ) -> Result<&'a [u8], Error> {
        key.sign_asn1::<H>(message, output)
    }

    fn verify_digest<C: Curve>(
        key: &ecdsa::VerifyingKey<C>,
        signature: &[u8],
        digest: &[u8],
    ) -> Result<(), Error> {
        key.verify_asn1_digest(digest, signature)
    }

    fn sign_digest<'a, C: Curve, H: SignatureHash>(
        key: &ecdsa::SigningKey<C>,
        output: &'a mut [u8],
        digest: &[u8],
    ) -> Result<&'a [u8], Error> {
        key.sign_asn1_digest::<H>(digest, output)
    }
}

/// Fixed-width r || s.
struct Fixed;

impl Encoding for Fixed {
    fn verify<C: Curve, H: SignatureHash>(
        key: &ecdsa::VerifyingKey<C>,
        signature: &[u8],
        message: &[u8],
    ) -> Result<(), Error> {
        key.verify::<H>(message, signature)
    }

    fn sign<'a, C: Curve, H: SignatureHash>(
        key: &ecdsa::SigningKey<C>,
        output: &'a mut [u8],
        message: &[u8],
    ) -> Result<&'a [u8], Error> {
        key.sign::<H>(message, output)
    }

    fn verify_digest<C: Curve>(
        key: &ecdsa::VerifyingKey<C>,
        signature: &[u8],
        digest: &[u8],
    ) -> Result<(), Error> {
        key.verify_digest(digest, signature)
    }

    fn sign_digest<'a, C: Curve, H: SignatureHash>(
        key: &ecdsa::SigningKey<C>,
        output: &'a mut [u8],
        digest: &[u8],
    ) -> Result<&'a [u8], Error> {
        key.sign_digest::<H>(digest, output)
    }
}

/// An ECDSA public key bound to one scheme. Its bytes are the X9.62
/// uncompressed point.
pub struct PublicKey<S: Scheme> {
    key: ecdsa::VerifyingKey<S::Curve>,
    point: EncodedPoint,
}

impl<S: Scheme> Clone for PublicKey<S> {
    fn clone(&self) -> Self {
        Self {
            key: self.key.clone(),
            point: self.point,
        }
    }
}

impl<S: Scheme> UnwindSafe for PublicKey<S> {}
impl<S: Scheme> RefUnwindSafe for PublicKey<S> {}

impl<S: Scheme> PublicKey<S> {
    /// Parses an uncompressed, compressed or hybrid X9.62 point. A hybrid
    /// point must agree with the parity of its y coordinate.
    pub fn new(point: &[u8]) -> Result<Self, Error> {
        let mut decompressed = [0; MAX_UNCOMPRESSED_PUBLIC_KEY_LEN];
        let point = match point.first() {
            Some(0x04) => point,
            Some(0x02 | 0x03) => S::decompress(point, &mut decompressed)?,
            Some(0x06 | 0x07) => sec1::hybrid(point, &mut decompressed)?,
            Some(_) => return Err(KeyFormatError::PointEncoding.into()),
            None => return Err(KeyFormatError::WrongLength.into()),
        };
        Self::from_uncompressed(point)
    }

    fn from_uncompressed(point: &[u8]) -> Result<Self, Error> {
        Ok(Self {
            key: ecdsa::VerifyingKey::from_x962_uncompressed(point)?,
            point: EncodedPoint::copy_from(point)?,
        })
    }

    /// Parses a `SubjectPublicKeyInfo` naming `id-ecPublicKey` and this
    /// scheme's curve. The point is read as [`Self::new`] reads one.
    pub fn from_spki(der: &[u8]) -> Result<Self, Error> {
        Self::new(spki::decode_ec_point(der, S::Curve::oid())?)
    }

    /// Encodes the public key as a `SubjectPublicKeyInfo`: `id-ecPublicKey`
    /// on its curve, with its uncompressed point.
    #[cfg(feature = "alloc")]
    pub fn to_spki(&self) -> Spki {
        let curve = Some(asn1::Any::ObjectId(S::Curve::oid()));
        Spki::encoded(spki::encode(
            self.as_ref(),
            &asn1::oid::id_ecPublicKey,
            curve,
            &mut [0; MAX_CURVE_SPKI_LEN],
        ))
    }

    /// Verifies `signature` over `message`, refusing a malformed signature.
    ///
    /// ECDSA signatures are malleable: `(r, s)` and `(r, n - s)` both verify,
    /// so don't identify a message by its signature's bytes.
    pub fn verify(&self, message: &[u8], signature: &[u8]) -> Result<(), Error> {
        S::Encoding::verify::<S::Curve, S::Hasher>(&self.key, signature, message)
    }

    /// Verifies `signature` over the message `digest` hashes.
    ///
    /// ```compile_fail,E0308
    /// use rind::{digest, ecdsa};
    /// fn wrong(key: &ecdsa::PublicKey<ecdsa::P256Sha256Asn1>, sig: &[u8]) {
    ///     let hash = digest::digest::<digest::Sha384>(b"message");
    ///     let _ = key.verify_digest(&hash, sig);
    /// }
    /// ```
    pub fn verify_digest(&self, digest: &Digest<S::Hash>, signature: &[u8]) -> Result<(), Error> {
        S::Encoding::verify_digest::<S::Curve>(&self.key, signature, digest.as_ref())
    }
}

impl<S: Scheme> AsRef<[u8]> for PublicKey<S> {
    fn as_ref(&self) -> &[u8] {
        self.point.as_ref()
    }
}

impl<S: Scheme> fmt::Debug for PublicKey<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PublicKey")
            .field("scheme", &core::any::type_name::<S>())
            .field("bytes", &self.as_ref())
            .finish()
    }
}

/// An ECDSA signature: DER for an `Asn1` algorithm, `r || s` for a `Fixed`
/// one.
#[must_use]
#[derive(Clone, Copy)]
pub struct Signature(Buffer<SIGNATURE_MAX_LEN>);

// A DER `SEQUENCE`, whose length takes two bytes, of two P-521 `INTEGER`s,
// each with a sign byte, which is longer than `r || s`.
const SIGNATURE_MAX_LEN: usize = 3 + 2 * (2 + MAX_SCALAR_LEN + 1);

impl AsRef<[u8]> for Signature {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

impl fmt::Debug for Signature {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Signature").field(&self.as_ref()).finish()
    }
}

/// A private scalar in big-endian order, wiped on drop.
pub struct Scalar<S: Scheme>(S::ScalarBytes);

impl<S: Scheme> Scalar<S> {
    /// Borrows the curve's fixed-size scalar.
    pub fn as_bytes(&self) -> &S::ScalarBytes {
        &self.0
    }
}

impl<S: Scheme> UnwindSafe for Scalar<S> {}
impl<S: Scheme> RefUnwindSafe for Scalar<S> {}

// SAFETY: every sealed scheme's scalar is a byte array.
zeroable!(unsafe impl<S: Scheme> Zeroable for Scalar<S>);

impl<S: Scheme> AsRef<[u8]> for Scalar<S> {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

impl<S: Scheme> fmt::Debug for Scalar<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Scalar").finish_non_exhaustive()
    }
}

impl<S: Scheme> Drop for Scalar<S> {
    fn drop(&mut self) {
        low::zeroise_value(self);
    }
}

#[expect(
    clippy::expect_used,
    reason = "each scheme asserts N equals its curve's scalar length"
)]
fn encode_scalar<C: Curve, const N: usize>(key: &ecdsa::SigningKey<C>) -> [u8; N] {
    let mut bytes = [0; N];
    key.to_scalar(&mut bytes).expect("curve's scalar width");
    bytes
}

/// An ECDSA signing key and the public key that verifies its signatures.
pub struct KeyPair<S: Scheme> {
    key: ecdsa::SigningKey<S::Curve>,
    public: PublicKey<S>,
}

impl<S: Scheme> UnwindSafe for KeyPair<S> {}
impl<S: Scheme> RefUnwindSafe for KeyPair<S> {}

impl<S: Scheme> KeyPair<S> {
    /// Generates a key pair from the system random source.
    pub fn generate() -> Result<Self, Error> {
        Self::load(ecdsa::SigningKey::generate()?)
    }

    /// Loads a PKCS#8 v1 `ECPrivateKey` on this scheme's curve.
    pub fn from_pkcs8(der: &[u8]) -> Result<Self, Error> {
        Self::load(ecdsa::SigningKey::from_pkcs8_der(der)?)
    }

    /// Loads a SEC1 (RFC 5915) `ECPrivateKey` on this scheme's curve.
    pub fn from_sec1(der: &[u8]) -> Result<Self, Error> {
        Self::load(ecdsa::SigningKey::from_sec1_der(der)?)
    }

    /// Loads a big-endian scalar, checking it against the supplied public key.
    ///
    /// ```compile_fail,E0308
    /// use rind::ecdsa::{KeyPair, P256Sha256Asn1, PublicKey};
    /// fn swapped(public: &PublicKey<P256Sha256Asn1>, scalar: &[u8; 32]) {
    ///     let _ = KeyPair::<P256Sha256Asn1>::from_scalar_and_public_key(public, scalar);
    /// }
    /// ```
    ///
    /// ```compile_fail,E0308
    /// use rind::ecdsa::{KeyPair, P256Sha256Asn1, P384Sha384Asn1, PublicKey};
    /// fn mixed(public: &PublicKey<P384Sha384Asn1>, scalar: &[u8; 32]) {
    ///     let _ = KeyPair::<P256Sha256Asn1>::from_scalar_and_public_key(scalar, public);
    /// }
    /// ```
    ///
    /// ```compile_fail,E0308
    /// use rind::ecdsa::{KeyPair, P256Sha256Asn1, PublicKey};
    /// fn short(public: &PublicKey<P256Sha256Asn1>, scalar: &[u8; 31]) {
    ///     let _ = KeyPair::<P256Sha256Asn1>::from_scalar_and_public_key(scalar, public);
    /// }
    /// ```
    pub fn from_scalar_and_public_key(
        scalar: &S::ScalarBytes,
        public_key: &PublicKey<S>,
    ) -> Result<Self, Error> {
        let key = ecdsa::SigningKey::from_private_key_and_public_key(
            scalar.as_ref(),
            public_key.as_ref(),
        )?;
        Ok(Self {
            key,
            public: public_key.clone(),
        })
    }

    fn load(key: ecdsa::SigningKey<S::Curve>) -> Result<Self, Error> {
        let point = key.public_key_uncompressed();
        let public = PublicKey {
            key: ecdsa::VerifyingKey::from_x962_uncompressed(point.as_ref())?,
            point,
        };
        Ok(Self { key, public })
    }

    /// Returns the public key, which verifies what this key pair signs.
    pub fn public_key(&self) -> &PublicKey<S> {
        &self.public
    }

    /// Signs `message` with a fresh nonce.
    ///
    /// The nonce is RFC 6979's, with 16 random bytes mixed in, so signing one
    /// message twice gives two signatures, and signing fails if the random
    /// source does.
    pub fn sign(&self, message: &[u8]) -> Result<Signature, Error> {
        let mut output = [0; SIGNATURE_MAX_LEN];
        let signature = S::Encoding::sign::<S::Curve, S::Hasher>(&self.key, &mut output, message)?;
        Ok(Signature(Buffer::from_slice(signature)))
    }

    /// Signs the message `digest` hashes, with a fresh nonce.
    ///
    /// ```compile_fail,E0308
    /// use rind::{digest, ecdsa};
    /// fn wrong(key: &ecdsa::KeyPair<ecdsa::P256Sha256Asn1>) {
    ///     let hash = digest::digest::<digest::Sha384>(b"message");
    ///     let _ = key.sign_digest(&hash);
    /// }
    /// ```
    pub fn sign_digest(&self, digest: &Digest<S::Hash>) -> Result<Signature, Error> {
        let mut output = [0; SIGNATURE_MAX_LEN];
        let signature = S::Encoding::sign_digest::<S::Curve, S::Hasher>(
            &self.key,
            &mut output,
            digest.as_ref(),
        )?;
        Ok(Signature(Buffer::from_slice(signature)))
    }

    /// Encodes the private key as PKCS#8.
    #[cfg(feature = "alloc")]
    pub fn to_pkcs8(&self) -> Pkcs8 {
        Pkcs8::encoded(self.key.to_pkcs8_der(&mut [0; MAX_CURVE_PKCS8_LEN]))
    }

    /// Exports the private scalar, as a JWK's `d` or SEC1's `privateKey`.
    pub fn to_scalar(&self) -> Scalar<S> {
        let _entry = low::Entry::new_secret();
        Scalar(S::scalar(&self.key))
    }

    /// Encodes a SEC1 (RFC 5915) `ECPrivateKey` with curve and public key.
    pub fn to_sec1(&self) -> Sec1 {
        let _entry = low::Entry::new_secret();
        let scalar = self.to_scalar();
        Sec1(Buffer::encoded(sec1::encode(
            scalar.as_ref(),
            self.public.as_ref(),
            Some(S::Curve::oid()),
            &mut [0; sec1::MAX_LEN],
        )))
    }

    #[cfg(test)]
    pub(crate) fn curve_oid() -> asn1::ObjectId {
        S::Curve::oid()
    }
}

impl<S: Scheme> fmt::Debug for KeyPair<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("KeyPair")
            .field("scheme", &core::any::type_name::<S>())
            .field("public_key", &self.public.as_ref())
            .finish_non_exhaustive()
    }
}

// SAFETY: the sealed curves store plain words, a cache empty at zero,
// and an encoded point containing only bytes and a length.
zeroable!(unsafe impl<S: Scheme> Zeroable for KeyPair<S>);

impl<S: Scheme> Drop for KeyPair<S> {
    fn drop(&mut self) {
        low::zeroise_value(self);
    }
}
