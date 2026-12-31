// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::fmt;
use core::panic::{RefUnwindSafe, UnwindSafe};

use super::asn1;
use super::curve::{self, Curve};
use super::pkcs8;
use super::sec1;
#[cfg(feature = "alloc")]
use super::signature::{MAX_CURVE_PKCS8_LEN, MAX_CURVE_SPKI_LEN, Pkcs8, Spki};
use super::spki;
use crate::error::{Error, KeyFormatError};
use crate::low;
use crate::mid::{p256, p384, p521, x25519};

/// X25519, with 32-byte public keys.
///
/// See [RFC7748](https://datatracker.ietf.org/doc/html/rfc7748).
#[derive(Debug)]
pub enum X25519 {}

/// ECDH on P-256, with X9.62 uncompressed public keys.
///
/// [`PublicKey::new`] also takes compressed and hybrid ones.
///
/// P-256 is also known as "NISTP256", "prime256v1", or "secp256r1".
#[derive(Debug)]
pub enum EcdhP256 {}

/// ECDH on P-384, with X9.62 uncompressed public keys.
///
/// [`PublicKey::new`] also takes compressed and hybrid ones.
///
/// P-384 is also known as "NISTP384", or "secp384r1".
#[derive(Debug)]
pub enum EcdhP384 {}

/// ECDH on P-521, with X9.62 uncompressed public keys.
///
/// [`PublicKey::new`] also takes compressed and hybrid ones.
///
/// P-521 is also known as "NISTP521", or "secp521r1".
#[derive(Debug)]
pub enum EcdhP521 {}

mod sealed {
    pub trait Sealed {}
    impl Sealed for super::X25519 {}
    impl Sealed for super::EcdhP256 {}
    impl Sealed for super::EcdhP384 {}
    impl Sealed for super::EcdhP521 {}
}

/// A key agreement algorithm, a curve and its public key encoding: [`X25519`],
/// [`EcdhP256`], [`EcdhP384`], or [`EcdhP521`].
///
/// Each key and secret names its algorithm, so a program links only the
/// curves it names, and a peer's key on another curve fails to compile:
///
/// ```compile_fail,E0308
/// use rind::agreement::{EcdhP256, PrivateKey, X25519};
/// let ours = PrivateKey::<X25519>::generate().unwrap();
/// let peer = PrivateKey::<EcdhP256>::generate().unwrap();
/// ours.agree(peer.public_key());
/// ```
///
/// The key, scalar and shared secret wrappers implement [`UnwindSafe`] and
/// [`RefUnwindSafe`] for any `A: Algorithm`. The trait itself imposes neither
/// bound on `A`.
pub trait Algorithm: sealed::Sealed + fmt::Debug + Sized + Plain {
    /// A private key.
    #[doc(hidden)]
    type Private: Plain;
    /// A public key, parsed, and its encoding.
    #[doc(hidden)]
    type Public: Plain + Clone + AsRef<[u8]>;
    /// A shared secret.
    #[doc(hidden)]
    type Secret: Plain + AsRef<[u8]>;
    /// A private key's scalar, encoded.
    #[doc(hidden)]
    type ScalarBytes: Plain + AsRef<[u8]>;

    // The operations, each taking an `Internal`, which only rind can make, so
    // that no other crate calls them. Each algorithm's compile in rind, not in
    // each generic caller.
    #[doc(hidden)]
    fn generate(_: Internal) -> Result<Self::Private, Error>;
    #[doc(hidden)]
    fn from_scalar(_: Internal, scalar: &[u8]) -> Result<Self::Private, Error>;
    /// Loads a key and its public key, checked against any public key the
    /// encoding carries.
    #[doc(hidden)]
    fn from_pkcs8(_: Internal, der: &[u8]) -> Result<Pair<Self>, Error>;
    #[doc(hidden)]
    fn public_key(_: Internal, key: &Self::Private) -> Self::Public;
    #[doc(hidden)]
    fn agree(_: Internal, key: &Self::Private, peer: &Self::Public) -> Result<Self::Secret, Error>;
    /// `public` is `key`'s own.
    #[doc(hidden)]
    #[cfg(feature = "alloc")]
    fn to_pkcs8(_: Internal, key: &Self::Private, public: &Self::Public) -> Pkcs8;
    #[doc(hidden)]
    fn to_scalar(_: Internal, key: &Self::Private) -> Self::ScalarBytes;
    #[doc(hidden)]
    fn parse_public_key(_: Internal, bytes: &[u8]) -> Result<Self::Public, Error>;
    /// Decodes a `SubjectPublicKeyInfo` that names this algorithm to the
    /// public key it holds, still to be parsed.
    #[doc(hidden)]
    fn decode_spki(_: Internal, der: &[u8]) -> Result<&[u8], Error>;
    #[doc(hidden)]
    #[cfg(feature = "alloc")]
    fn to_spki(_: Internal, public: &Self::Public) -> Spki;
}

/// A private key and its public key.
type Pair<A> = (<A as Algorithm>::Private, <A as Algorithm>::Public);

/// ECDH on a NIST curve, [`EcdhP256`], [`EcdhP384`], or [`EcdhP521`]: the
/// algorithms with SEC1's private key encoding, which X25519 lacks.
pub trait NistCurve: Algorithm {
    /// As [`Algorithm::from_pkcs8`].
    #[doc(hidden)]
    fn from_sec1(_: Internal, der: &[u8]) -> Result<Pair<Self>, Error>;
}

/// The auto traits every key and secret has, which a generic caller may rely
/// on. The types below add `UnwindSafe` and `RefUnwindSafe` themselves: see
/// UPSTREAM.md, "Aeneas cannot translate an auto trait's built-in impl".
#[doc(hidden)]
pub trait Plain: Send + Sync + Unpin + 'static {}

impl<T: Send + Sync + Unpin + 'static> Plain for T {}

/// Proof that a call to an [`Algorithm`] method comes from rind: no other
/// crate can make one, though a generic caller can name the methods.
#[doc(hidden)]
#[derive(Clone, Copy)]
pub struct Internal(());

// RFC 7748 key agreement with RFC 8410 key encodings.
impl Algorithm for X25519 {
    type Private = x25519::PrivateKey;
    // Every 32 bytes are a public key, so its encoding is its parsed form.
    type Public = [u8; 32];
    type Secret = [u8; 32];
    type ScalarBytes = [u8; 32];

    fn generate(_: Internal) -> Result<Self::Private, Error> {
        x25519::PrivateKey::new_random()
    }

    fn from_scalar(_: Internal, scalar: &[u8]) -> Result<Self::Private, Error> {
        x25519::PrivateKey::from_bytes(scalar)
    }

    // RFC 8410 wraps the scalar in a second OCTET STRING.
    fn from_pkcs8(_: Internal, der: &[u8]) -> Result<Pair<Self>, Error> {
        let _entry = low::Entry::new_secret();
        let (scalar, supplied) = pkcs8::decode_curve(der, &asn1::oid::id_X25519)?;
        let key = x25519::PrivateKey::from_bytes(scalar)?;
        let public = key.public_key().as_bytes();
        match supplied {
            Some(public_key) if public_key != public.as_slice() => {
                Err(KeyFormatError::MismatchedPkcs8PublicKey.into())
            }
            _ => Ok((key, public)),
        }
    }

    fn public_key(_: Internal, key: &Self::Private) -> Self::Public {
        key.public_key().as_bytes()
    }

    fn agree(_: Internal, key: &Self::Private, peer: &Self::Public) -> Result<Self::Secret, Error> {
        Ok(key.diffie_hellman(&x25519::PublicKey::from_array(peer))?.0)
    }

    // PKCS#8 v1 omits the public key.
    #[cfg(feature = "alloc")]
    fn to_pkcs8(_: Internal, key: &Self::Private, _: &Self::Public) -> Pkcs8 {
        let mut output = [0; MAX_CURVE_PKCS8_LEN];
        Pkcs8::encoded(x25519_to_pkcs8(key, &mut output))
    }

    fn to_scalar(_: Internal, key: &Self::Private) -> Self::ScalarBytes {
        key.secret_bytes()
    }

    fn parse_public_key(_: Internal, bytes: &[u8]) -> Result<Self::Public, Error> {
        Ok(x25519::PublicKey::try_from_slice(bytes)?.as_bytes())
    }

    fn decode_spki(_: Internal, der: &[u8]) -> Result<&[u8], Error> {
        spki::decode(der, &[&asn1::oid::id_X25519], None)
    }

    #[cfg(feature = "alloc")]
    fn to_spki(_: Internal, public: &Self::Public) -> Spki {
        Spki::encoded(spki::encode(
            public,
            &asn1::oid::id_X25519,
            None,
            &mut [0; MAX_CURVE_SPKI_LEN],
        ))
    }
}

fn x25519_to_pkcs8<'a>(key: &x25519::PrivateKey, output: &'a mut [u8]) -> Result<&'a [u8], Error> {
    let _entry = low::Entry::new_secret();
    let encoded = pkcs8::encode_curve(&key.secret_bytes(), None, &asn1::oid::id_X25519, output)?;
    // The caller owns the encoding, as with the key's scalar.
    low::ct::public_slice(encoded);
    Ok(encoded)
}

/// A NIST curve's point, checked to be on the curve, and its X9.62
/// uncompressed encoding.
#[doc(hidden)]
#[derive(Clone)]
pub struct Point<P, const N: usize> {
    point: P,
    encoded: [u8; N],
}

impl<P, const N: usize> AsRef<[u8]> for Point<P, N> {
    fn as_ref(&self) -> &[u8] {
        &self.encoded
    }
}

/// Implements [`Algorithm`] and [`NistCurve`] for a NIST curve.
macro_rules! nist_curve {
    ($algorithm:ident, $curve:ident, $curve_type:ty, $point:ident, $decoded:ident) => {
        impl Algorithm for $algorithm {
            type Private = $curve::PrivateKey;
            type Public = Point<$curve::PublicKey, { $curve::PublicKey::BYTES }>;
            type Secret = [u8; $curve::Scalar::BYTES];
            type ScalarBytes = [u8; $curve::Scalar::BYTES];

            fn generate(_: Internal) -> Result<Self::Private, Error> {
                $curve::PrivateKey::new_random()
            }

            fn from_scalar(_: Internal, scalar: &[u8]) -> Result<Self::Private, Error> {
                let _entry = low::Entry::new_secret();
                if scalar.len() != $curve::Scalar::BYTES {
                    return Err(KeyFormatError::WrongLength.into());
                }
                $curve::PrivateKey::from_bytes(scalar)
            }

            fn from_pkcs8(_: Internal, der: &[u8]) -> Result<Pair<Self>, Error> {
                let _entry = low::Entry::new_secret();
                $decoded(sec1::decode_pkcs8(der, &<$curve_type>::oid())?)
            }

            fn public_key(_: Internal, key: &Self::Private) -> Self::Public {
                $point(key.public_key())
            }

            fn agree(
                _: Internal,
                key: &Self::Private,
                peer: &Self::Public,
            ) -> Result<Self::Secret, Error> {
                Ok(key.diffie_hellman(&peer.point)?.0)
            }

            #[cfg(feature = "alloc")]
            fn to_pkcs8(_: Internal, key: &Self::Private, public: &Self::Public) -> Pkcs8 {
                let _entry = low::Entry::new_secret();
                Pkcs8::encoded(sec1::encode_pkcs8(
                    &key.secret_bytes(),
                    &public.encoded,
                    <$curve_type>::oid(),
                    &mut [0; MAX_CURVE_PKCS8_LEN],
                ))
            }

            fn to_scalar(_: Internal, key: &Self::Private) -> Self::ScalarBytes {
                key.secret_bytes()
            }

            // Takes an X9.62 point, uncompressed, compressed, or hybrid.
            fn parse_public_key(_: Internal, bytes: &[u8]) -> Result<Self::Public, Error> {
                let mut decompressed = [0; $curve::PublicKey::BYTES];
                let point = match bytes.first() {
                    Some(0x04) => bytes,
                    Some(0x02 | 0x03) => $curve::PublicKey::decompress(bytes, &mut decompressed)?,
                    Some(0x06 | 0x07) => sec1::hybrid(bytes, &mut decompressed)?,
                    Some(_) => return Err(KeyFormatError::PointEncoding.into()),
                    None => return Err(KeyFormatError::WrongLength.into()),
                };
                Ok($point($curve::PublicKey::from_x962_uncompressed(point)?))
            }

            fn decode_spki(_: Internal, der: &[u8]) -> Result<&[u8], Error> {
                spki::decode(
                    der,
                    &[&asn1::oid::id_ecPublicKey, &asn1::oid::id_ecDH],
                    Some(asn1::Any::ObjectId(<$curve_type>::oid())),
                )
            }

            #[cfg(feature = "alloc")]
            fn to_spki(_: Internal, public: &Self::Public) -> Spki {
                Spki::encoded(spki::encode(
                    &public.encoded,
                    &asn1::oid::id_ecPublicKey,
                    Some(asn1::Any::ObjectId(<$curve_type>::oid())),
                    &mut [0; MAX_CURVE_SPKI_LEN],
                ))
            }
        }

        impl NistCurve for $algorithm {
            fn from_sec1(_: Internal, der: &[u8]) -> Result<Pair<Self>, Error> {
                let _entry = low::Entry::new_secret();
                $decoded(sec1::decode(der, &<$curve_type>::oid())?)
            }
        }

        /// The point with its encoding, which only this makes, so the two
        /// always agree.
        fn $point(point: $curve::PublicKey) -> <$algorithm as Algorithm>::Public {
            Point {
                encoded: point.as_bytes_uncompressed(),
                point,
            }
        }

        /// The key a SEC1 `ECPrivateKey` holds, checked against any public
        /// key it carries.
        fn $decoded(decoded: sec1::Decoded<'_>) -> Result<Pair<$algorithm>, Error> {
            let key = $curve::PrivateKey::from_bytes(decoded.private_key)?;
            let public = $point(key.public_key());
            match decoded.public_key {
                Some(encoded) if !sec1::is_public_key(&public.encoded, encoded) => {
                    Err(KeyFormatError::MismatchedSec1PublicKey.into())
                }
                _ => Ok((key, public)),
            }
        }
    };
}

nist_curve!(EcdhP256, p256, curve::P256, p256_point, p256_decoded);
nist_curve!(EcdhP384, p384, curve::P384, p384_point, p384_decoded);
nist_curve!(EcdhP521, p521, curve::P521, p521_point, p521_decoded);

/// A private key, which agrees with any number of peers, wiped on drop.
///
/// It keeps its public key, computed once when it is generated or loaded.
pub struct PrivateKey<A: Algorithm> {
    private: A::Private,
    public: PublicKey<A>,
}

// SAFETY: every `Algorithm`'s `Private` is words, and a `PublicKey` is `Zeroable`.
low::zeroable!(unsafe impl<A: Algorithm> Zeroable for PrivateKey<A>);

impl<A: Algorithm> PrivateKey<A> {
    /// Generates a private key from the system random source.
    pub fn generate() -> Result<Self, Error> {
        Ok(Self::from_private(A::generate(Internal(()))?))
    }

    /// Loads a private key from its scalar: any 32 bytes for X25519, or a
    /// NIST curve's big-endian scalar, exactly the curve's length and refused
    /// unless it is from 1 to n - 1.
    ///
    /// This suits a JWK's `d`; prefer [`Self::from_pkcs8`] for stored keys.
    pub fn from_scalar(scalar: &[u8]) -> Result<Self, Error> {
        Ok(Self::from_private(A::from_scalar(Internal(()), scalar)?))
    }

    /// Loads a PKCS#8 private key.
    ///
    /// X25519 takes RFC 8410 v1 or v2 and checks a v2 public key against
    /// the private key. A NIST curve takes v1 `ECPrivateKey` on its curve, as
    /// [`ecdsa::KeyPair::from_pkcs8`](crate::ecdsa::KeyPair::from_pkcs8)
    /// does.
    pub fn from_pkcs8(der: &[u8]) -> Result<Self, Error> {
        Ok(Self::from_pair(A::from_pkcs8(Internal(()), der)?))
    }

    fn from_private(private: A::Private) -> Self {
        let public = A::public_key(Internal(()), &private);
        Self::from_pair((private, public))
    }

    fn from_pair((private, public): Pair<A>) -> Self {
        Self {
            private,
            public: PublicKey(public),
        }
    }

    /// Returns the public key to send to the peer.
    pub fn public_key(&self) -> &PublicKey<A> {
        &self.public
    }

    /// Agrees on a secret with the peer's public key.
    ///
    /// X25519 rejects all-zero output from small-order points
    /// ([RFC 7748 section 6](https://datatracker.ietf.org/doc/html/rfc7748#section-6)).
    pub fn agree(&self, peer: &PublicKey<A>) -> Result<SharedSecret<A>, Error> {
        Ok(SharedSecret(A::agree(
            Internal(()),
            &self.private,
            &peer.0,
        )?))
    }

    /// Encodes the private key as PKCS#8: v1 for X25519, and for a NIST
    /// curve as [`ecdsa::KeyPair::to_pkcs8`](crate::ecdsa::KeyPair::to_pkcs8)
    /// does, with its public key.
    #[cfg(feature = "alloc")]
    pub fn to_pkcs8(&self) -> Pkcs8 {
        A::to_pkcs8(Internal(()), &self.private, &self.public.0)
    }

    /// Encodes the private key as the scalar [`Self::from_scalar`] loads.
    pub fn to_scalar(&self) -> Scalar<A> {
        let _entry = low::Entry::new_secret();
        low::Entry::assert_secret_held();
        Scalar(A::to_scalar(Internal(()), &self.private))
    }
}

// SEC1's encoding, which only the NIST curves have.
impl<A: NistCurve> PrivateKey<A> {
    /// Loads a SEC1 (RFC 5915) `ECPrivateKey` on the curve, as
    /// [`ecdsa::KeyPair::from_sec1`](crate::ecdsa::KeyPair::from_sec1)
    /// does.
    ///
    /// X25519 has no SEC1 encoding:
    ///
    /// ```compile_fail,E0599
    /// use rind::agreement::{PrivateKey, X25519};
    /// PrivateKey::<X25519>::from_sec1(&[]);
    /// ```
    pub fn from_sec1(der: &[u8]) -> Result<Self, Error> {
        Ok(Self::from_pair(A::from_sec1(Internal(()), der)?))
    }
}

impl<A: Algorithm> Drop for PrivateKey<A> {
    fn drop(&mut self) {
        // The public key is not secret, but a key type wipes its whole value.
        low::zeroise_value(self);
    }
}

impl<A: Algorithm> fmt::Debug for PrivateKey<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PrivateKey").finish_non_exhaustive()
    }
}

/// A private key as its scalar, which [`PrivateKey::from_scalar`]
/// loads, wiped on drop.
pub struct Scalar<A: Algorithm>(A::ScalarBytes);

// SAFETY: every `Algorithm`'s `ScalarBytes` is a byte array.
low::zeroable!(unsafe impl<A: Algorithm> Zeroable for Scalar<A>);

impl<A: Algorithm> AsRef<[u8]> for Scalar<A> {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

impl<A: Algorithm> fmt::Debug for Scalar<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Scalar").finish_non_exhaustive()
    }
}

impl<A: Algorithm> Drop for Scalar<A> {
    fn drop(&mut self) {
        low::zeroise_value(self);
    }
}

/// A public key: 32 bytes for X25519, or an X9.62 uncompressed point.
///
/// It holds its point parsed, checked once when it is built, for
/// [`PrivateKey::agree`].
pub struct PublicKey<A: Algorithm>(A::Public);

// SAFETY: every `Algorithm`'s `Public` is words and bytes.
low::zeroable!(unsafe impl<A: Algorithm> Zeroable for PublicKey<A>);

impl<A: Algorithm> PublicKey<A> {
    /// Parses a peer's public key: any 32 bytes for X25519, or a NIST curve's
    /// X9.62 point, uncompressed, compressed, or hybrid (prefix `0x06` or
    /// `0x07`, then both coordinates, as aws-lc-rs takes it), refused off the
    /// curve.
    ///
    /// Its bytes are then a NIST curve's point uncompressed.
    pub fn new(bytes: &[u8]) -> Result<Self, Error> {
        Ok(Self(A::parse_public_key(Internal(()), bytes)?))
    }

    /// Parses a public key from its `SubjectPublicKeyInfo` DER, as
    /// [`Self::new`] parses the key it holds.
    ///
    /// A NIST curve's key names `id-ecPublicKey` and the curve, or, as
    /// WebCrypto also takes for ECDH, `id-ecDH`.
    pub fn from_spki(der: &[u8]) -> Result<Self, Error> {
        Self::new(A::decode_spki(Internal(()), der)?)
    }

    /// Encodes the public key as a `SubjectPublicKeyInfo`: RFC 8410, or
    /// `id-ecPublicKey` on the key's curve.
    #[cfg(feature = "alloc")]
    pub fn to_spki(&self) -> Spki {
        A::to_spki(Internal(()), &self.0)
    }
}

impl<A: Algorithm> Clone for PublicKey<A> {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl<A: Algorithm> AsRef<[u8]> for PublicKey<A> {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

impl<A: Algorithm> fmt::Debug for PublicKey<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("PublicKey").field(&self.as_ref()).finish()
    }
}

/// The secret both parties agree on, wiped on drop.
#[must_use]
pub struct SharedSecret<A: Algorithm>(A::Secret);

// SAFETY: every `Algorithm`'s `Secret` is a byte array.
low::zeroable!(unsafe impl<A: Algorithm> Zeroable for SharedSecret<A>);

impl<A: Algorithm> AsRef<[u8]> for SharedSecret<A> {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

impl<A: Algorithm> Drop for SharedSecret<A> {
    fn drop(&mut self) {
        low::zeroise_value(self);
    }
}

impl<A: Algorithm> fmt::Debug for SharedSecret<A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("SharedSecret").finish_non_exhaustive()
    }
}

// Every algorithm's keys and secrets hold only owned data, with no interior
// mutability, so a panic leaves none half-changed behind a shared borrow.
// `Plain` cannot say so for a generic caller, since Aeneas translates no
// supertrait that is one of these two.
macro_rules! unwind_safe {
    ($($type:ident),*) => {$(
        impl<A: Algorithm> UnwindSafe for $type<A> {}
        impl<A: Algorithm> RefUnwindSafe for $type<A> {}
    )*};
}
unwind_safe!(PrivateKey, PublicKey, Scalar, SharedSecret);

// What the impls above claim holds of each algorithm's own types, which carry no
// such impl.
const _: () = {
    const fn unwind_safe<T: UnwindSafe + RefUnwindSafe>() {}
    macro_rules! held {
        ($($a:ty),*) => {$(
            unwind_safe::<<$a as Algorithm>::Private>();
            unwind_safe::<<$a as Algorithm>::Public>();
            unwind_safe::<<$a as Algorithm>::Secret>();
            unwind_safe::<<$a as Algorithm>::ScalarBytes>();
        )*};
    }
    held!(X25519, EcdhP256, EcdhP384, EcdhP521);
};

// A key holds its own curve's and no more.
const _: () = {
    assert!(size_of::<PublicKey<X25519>>() == 32);
    assert!(size_of::<PrivateKey<X25519>>() == 64);
};

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use serde::Deserialize;

    use super::*;
    use crate::ecdsa::{KeyPair as EcdsaKeyPair, sign};
    use crate::test::{ExpectedResult, sharded, wycheproof};

    /// What the tests need of each NIST curve.
    trait Nist: NistCurve {
        /// A scalar's length, and a coordinate's.
        const LEN: usize;

        fn oid() -> asn1::ObjectId;
    }

    macro_rules! nist {
        ($($algorithm:ident: $curve:ident, $len:literal;)*) => {$(
            impl Nist for $algorithm {
                const LEN: usize = $len;

                fn oid() -> asn1::ObjectId {
                    curve::$curve::oid()
                }
            }
        )*};
    }
    nist! {
        EcdhP256: P256, 32;
        EcdhP384: P384, 48;
        EcdhP521: P521, 66;
    }

    /// Runs the generic test `f` for every NIST curve.
    macro_rules! each_nist {
        ($f:ident) => {
            $f::<EcdhP256>();
            $f::<EcdhP384>();
            $f::<EcdhP521>();
        };
    }

    /// Runs the generic test `f` for every algorithm.
    macro_rules! each {
        ($f:ident) => {
            $f::<X25519>();
            each_nist!($f);
        };
    }

    fn generate<A: Algorithm>() -> PrivateKey<A> {
        PrivateKey::generate().unwrap()
    }

    /// CAVP's ECC CDH primitive vectors, as no ACVP sample set holds a curve
    /// rind offers.
    #[test]
    fn cavp_ecdh() {
        use crate::test::{CavpSink, Value, process_cavp};

        #[derive(Default)]
        struct State {
            curve: Option<Curve>,
            peer: Vec<u8>,
            private: Vec<u8>,
            public: Vec<u8>,
            tests: usize,
        }

        /// A curve's scalar length, and its check of a vector's peer,
        /// private key, public key, and shared secret.
        type Curve = (usize, fn(&[u8], &[u8], &[u8], &[u8]));

        fn check<A: Algorithm>(peer: &[u8], scalar: &[u8], ours: &[u8], shared: &[u8]) {
            let key = PrivateKey::<A>::from_scalar(scalar).unwrap();
            assert_eq!(key.public_key().as_ref(), ours);
            let peer = PublicKey::new(peer).unwrap();
            assert_eq!(public(&key.agree(&peer).unwrap()), shared);
        }

        // CAVP writes some P-521 values with a leading zero byte too many.
        fn fixed(value: &Value<'_>, len: usize) -> Vec<u8> {
            let value = value.bytes();
            let value = &value[value.len().saturating_sub(len)..];
            [&vec![0; len - value.len()][..], value].concat()
        }

        impl CavpSink for State {
            fn on_meta(&mut self, meta: &str) {
                self.curve = match meta {
                    "P-256" => Some((32, check::<EcdhP256>)),
                    "P-384" => Some((48, check::<EcdhP384>)),
                    "P-521" => Some((66, check::<EcdhP521>)),
                    _ => None,
                };
            }

            fn on_value(&mut self, name: &str, value: Value<'_>) {
                let Some((len, check)) = self.curve else {
                    return;
                };
                match name {
                    "COUNT" => {}
                    "QCAVSx" => self.peer = [vec![0x04], fixed(&value, len)].concat(),
                    "QCAVSy" => self.peer.extend(fixed(&value, len)),
                    "dIUT" => self.private = fixed(&value, len),
                    "QIUTx" => self.public = [vec![0x04], fixed(&value, len)].concat(),
                    "QIUTy" => self.public.extend(fixed(&value, len)),
                    "ZIUT" => {
                        let shared = fixed(&value, len);
                        check(&self.peer, &self.private, &self.public, &shared);
                        self.tests += 1;
                    }
                    _ => panic!("unexpected value {name}"),
                }
            }
        }

        let mut state = State::default();
        process_cavp(
            "vectors/cavp/ecdh/KAS_ECC_CDH_PrimitiveTest.txt",
            &mut state,
        );
        assert_eq!(state.tests, 75);
    }

    fn public<A: Algorithm>(secret: &SharedSecret<A>) -> Vec<u8> {
        let mut secret = secret.as_ref().to_vec();
        low::ct::public_slice(&mut secret);
        secret
    }

    /// Each loader, with the scalar inside its encoding marked secret, so
    /// that ctgrind checks parsing it branches on nothing secret.
    #[test]
    fn loads_in_constant_time() {
        type Load<A> = fn(&[u8]) -> Result<PrivateKey<A>, Error>;

        fn scalar_of<A: Algorithm>(key: &PrivateKey<A>) -> Vec<u8> {
            low::ct::public_bytes(key.to_scalar().as_ref()).into_vec()
        }

        fn check<A: Algorithm>(key: &PrivateKey<A>, load: Load<A>, mut encoding: Vec<u8>) {
            let scalar = scalar_of(key);
            let peer = generate::<A>();
            let at = encoding
                .windows(scalar.len())
                .position(|w| w == scalar)
                .unwrap();
            low::ct::secret_slice(&mut encoding[at..at + scalar.len()]);
            let loaded = load(&encoding).unwrap();
            public(&loaded.agree(peer.public_key()).unwrap());
        }

        fn every<A: Algorithm>() {
            let key = generate::<A>();
            check(&key, PrivateKey::from_scalar, scalar_of(&key));
            check(
                &key,
                PrivateKey::from_pkcs8,
                key.to_pkcs8().as_ref().to_vec(),
            );
        }
        each!(every);

        fn sec1<A: Nist>() {
            let key = generate::<A>();
            let mut sec1 = [0; 256];
            let sec1 = sec1::encode(
                &scalar_of(&key),
                key.public_key().as_ref(),
                Some(A::oid()),
                &mut sec1,
            );
            check(&key, PrivateKey::from_sec1, sec1.unwrap().to_vec());
        }
        each_nist!(sec1);
    }

    #[test]
    fn loads_ecdsa_keys() {
        fn check<A: Nist>(
            signing: &'static crate::ecdsa::SigningAlgorithm,
            pkcs8: &[u8],
            sec1: &[u8],
        ) {
            let ecdsa = EcdsaKeyPair::from_pkcs8(signing, pkcs8).unwrap();
            let from_pkcs8 = PrivateKey::<A>::from_pkcs8(pkcs8).unwrap();
            let from_sec1 = PrivateKey::<A>::from_sec1(sec1).unwrap();
            for key in [&from_pkcs8, &from_sec1] {
                assert_eq!(key.public_key().as_ref(), ecdsa.public_key().as_ref());
                assert_eq!(key.to_pkcs8().as_ref(), ecdsa.to_pkcs8().as_ref());
            }
            // Reject keys for a different curve or algorithm.
            refuses::<A, EcdhP256>(pkcs8, sec1);
            refuses::<A, EcdhP384>(pkcs8, sec1);
            refuses::<A, EcdhP521>(pkcs8, sec1);
            assert_eq!(
                PrivateKey::<X25519>::from_pkcs8(pkcs8).err(),
                Some(KeyFormatError::MismatchedPkcs8Algorithm.into())
            );
        }

        /// `B` refuses `A`'s keys, unless it is `A`.
        fn refuses<A: Nist, B: Nist>(pkcs8: &[u8], sec1: &[u8]) {
            if A::LEN != B::LEN {
                assert_eq!(
                    PrivateKey::<B>::from_pkcs8(pkcs8).err(),
                    Some(KeyFormatError::MismatchedPkcs8Parameters.into())
                );
                assert_eq!(
                    PrivateKey::<B>::from_sec1(sec1).err(),
                    Some(KeyFormatError::MismatchedSec1Curve.into())
                );
            }
        }

        check::<EcdhP256>(
            &sign::P256_SHA256_ASN1,
            include_bytes!("ecdsa/secp256r1.pkcs8.der"),
            include_bytes!("ecdsa/secp256r1.der"),
        );
        check::<EcdhP384>(
            &sign::P384_SHA384_ASN1,
            include_bytes!("ecdsa/secp384r1.pkcs8.der"),
            include_bytes!("ecdsa/secp384r1.der"),
        );
        check::<EcdhP521>(
            &sign::P521_SHA512_ASN1,
            include_bytes!("ecdsa/secp521r1.pkcs8.der"),
            include_bytes!("ecdsa/secp521r1.der"),
        );
        assert_eq!(
            PrivateKey::<EcdhP256>::from_sec1(include_bytes!(
                "ecdsa/secp256r1.wrong-public-key.der"
            ))
            .err(),
            Some(KeyFormatError::MismatchedSec1PublicKey.into())
        );
    }

    #[test]
    fn refuses_scalars() {
        fn lengths<A: Algorithm>() {
            let len = generate::<A>().to_scalar().as_ref().len();
            for wrong in [0, len - 1, len + 1] {
                assert_eq!(
                    PrivateKey::<A>::from_scalar(&vec![1; wrong]).err(),
                    Some(KeyFormatError::WrongLength.into()),
                );
            }
        }
        each!(lengths);

        // Zero, and n, the smallest scalar not below it.
        fn range<A: Algorithm>(n: &str) {
            let n = hex::decode(n).unwrap();
            for scalar in [vec![0; n.len()], n] {
                assert_eq!(
                    PrivateKey::<A>::from_scalar(&scalar).err(),
                    Some(KeyFormatError::ScalarOutOfRange.into()),
                );
            }
        }
        range::<EcdhP256>("ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551");
        range::<EcdhP384>(
            "ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973",
        );
        range::<EcdhP521>(
            "01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409",
        );
    }

    #[test]
    fn montgomery_pkcs8() {
        let key = generate::<X25519>();
        let scalar = low::ct::public_bytes(key.to_scalar().as_ref());
        // RFC 8410 OneAsymmetricKey, with the public BIT STRING
        // implicitly tagged [1].
        let v2 = |public: &PublicKey<X25519>| {
            [
                &[
                    0x30, 0x51, 2, 1, 1, 0x30, 5, 6, 3, 0x2b, 0x65, 110, 4, 34, 4, 32,
                ][..],
                &scalar,
                &[0x81, 33, 0],
                public.as_ref(),
            ]
            .concat()
        };
        let loaded = PrivateKey::<X25519>::from_pkcs8(&v2(key.public_key())).unwrap();
        assert_eq!(loaded.public_key().as_ref(), key.public_key().as_ref());
        assert_eq!(loaded.to_pkcs8().as_ref(), key.to_pkcs8().as_ref());
        let other = generate::<X25519>();
        assert_eq!(
            PrivateKey::<X25519>::from_pkcs8(&v2(other.public_key())).err(),
            Some(KeyFormatError::MismatchedPkcs8PublicKey.into())
        );
        assert_eq!(
            PrivateKey::<X25519>::from_pkcs8(include_bytes!("asn1/testdata/ed25519-p8v1.bin"))
                .err(),
            Some(KeyFormatError::MismatchedPkcs8Algorithm.into())
        );
        assert_eq!(
            PrivateKey::<EcdhP256>::from_pkcs8(key.to_pkcs8().as_ref()).err(),
            Some(KeyFormatError::MismatchedPkcs8Algorithm.into())
        );
    }

    #[derive(Clone, Deserialize, Debug)]
    struct EcdhTest {
        #[serde(rename = "tcId")]
        id: usize,
        flags: Vec<String>,
        #[serde(with = "hex::serde")]
        public: Vec<u8>,
        #[serde(with = "hex::serde")]
        private: Vec<u8>,
        #[serde(with = "hex::serde")]
        shared: Vec<u8>,
        result: ExpectedResult,
    }

    impl EcdhTest {
        fn has_flag(&self, flag: &str) -> bool {
            self.flags.iter().any(|f| f == flag)
        }
    }

    /// Wycheproof's private key, an integer that may have a sign byte or
    /// fewer bytes than the curve's scalar, at the scalar's length.
    fn fixed_scalar(private: &[u8], len: usize) -> Vec<u8> {
        let start = private
            .iter()
            .position(|b| *b != 0)
            .unwrap_or(private.len());
        let digits = &private[start..];
        [vec![0; len - digits.len()], digits.to_vec()].concat()
    }

    /// Wycheproof's X9.62 points, uncompressed and compressed. The tests give
    /// a few private keys many peers, so each key is loaded once.
    fn check_nist_ecdh<A: Nist>(tests: impl IntoIterator<Item = EcdhTest>) {
        let mut keys = HashMap::new();
        for test in tests {
            let private = keys
                .entry(fixed_scalar(&test.private, A::LEN))
                .or_insert_with_key(|scalar| PrivateKey::<A>::from_scalar(scalar).unwrap());
            let result = PublicKey::new(&test.public)
                .and_then(|peer| private.agree(&peer))
                .map(|shared| public(&shared));
            let compressed = test.has_flag("CompressedPoint");

            match (test.result, &result) {
                (ExpectedResult::Valid, Ok(shared)) => {
                    assert_eq!(shared, &test.shared, "{}", test.id)
                }
                (ExpectedResult::Acceptable, Ok(shared)) if compressed => {
                    assert_eq!(shared, &test.shared, "{}", test.id)
                }
                (ExpectedResult::Invalid, Err(e))
                    if (test.has_flag("InvalidCurveAttack")
                        || test.has_flag("InvalidCompressedPublic"))
                        && *e == KeyFormatError::NotOnCurve.into() => {}
                (ExpectedResult::Invalid, Err(e))
                    if test.has_flag("InvalidEncoding")
                        && *e == KeyFormatError::WrongLength.into() => {}
                // A point on the twist, compressed, names no point on the
                // curve; another curve's is the wrong length.
                (ExpectedResult::Invalid, Err(e))
                    if test.has_flag("WrongCurve")
                        && [KeyFormatError::NotOnCurve, KeyFormatError::WrongLength]
                            .map(Error::from)
                            .contains(e) => {}
                _ => panic!("{}: expected {:?} got {:?}", test.id, test.result, result),
            }
        }
    }

    /// Wycheproof's public keys as `SubjectPublicKeyInfo`, many naming
    /// curves by their parameters, which rind refuses. Loads each private key
    /// once, as [`check_nist_ecdh`] does.
    fn check_nist_ecdh_spki<A: Nist>(tests: impl IntoIterator<Item = EcdhTest>) {
        let mut keys = HashMap::new();
        for test in tests {
            let private = keys
                .entry(fixed_scalar(&test.private, A::LEN))
                .or_insert_with_key(|scalar| PrivateKey::<A>::from_scalar(scalar).unwrap());
            let peer = PublicKey::from_spki(&test.public);
            let result = peer
                .as_ref()
                .map_err(|e| *e)
                .and_then(|peer| private.agree(peer))
                .map(|shared| public(&shared));
            match (test.result, &result) {
                (ExpectedResult::Valid, Ok(shared)) => {
                    assert_eq!(shared, &test.shared, "{}", test.id)
                }
                (ExpectedResult::Acceptable, Ok(shared)) => {
                    assert_eq!(shared, &test.shared, "{}", test.id)
                }
                (ExpectedResult::Invalid | ExpectedResult::Acceptable, Err(_)) => {}
                _ => panic!("{}: expected {:?} got {:?}", test.id, test.result, result),
            }
            // A key that parsed encodes back to Wycheproof's SPKI, but for
            // a compressed point, which it decompresses.
            if let Ok(peer) = peer
                && !test.has_flag("CompressedPublic")
            {
                assert_eq!(peer.to_spki().as_ref(), &test.public[..], "{}", test.id);
            }
        }
    }

    #[test]
    fn wycheproof_p256() {
        let ecpoint = wycheproof("ecdh_secp256r1_ecpoint_test.json");
        check_nist_ecdh::<EcdhP256>(ecpoint);
        let spki = wycheproof("ecdh_secp256r1_test.json");
        check_nist_ecdh_spki::<EcdhP256>(spki);
    }

    #[test]
    fn wycheproof_p384() {
        let ecpoint = wycheproof("ecdh_secp384r1_ecpoint_test.json");
        check_nist_ecdh::<EcdhP384>(ecpoint);
        let spki = wycheproof("ecdh_secp384r1_test.json");
        check_nist_ecdh_spki::<EcdhP384>(spki);
    }

    const P521_ECPOINTS: usize = 661;
    const P521_SPKIS: usize = 916;

    mod wycheproof_p521 {
        mod ecpoint {
            use super::super::*;
            sharded! {
                P521_ECPOINTS, wycheproof_p521_ecpoint;
                #[test] fn shard_0(0);
                #[test] fn shard_1(1);
                #[test] fn shard_2(2);
                #[test] fn shard_3(3);
            }
        }

        mod spki {
            use super::super::*;
            sharded! {
                P521_SPKIS, wycheproof_p521_spki;
                #[test] fn shard_0(0);
                #[test] fn shard_1(1);
                #[test] fn shard_2(2);
                #[test] fn shard_3(3);
            }
        }
    }

    fn wycheproof_p521_ecpoint(cases: impl Iterator<Item = usize>, _test_name: &str) {
        let tests = wycheproof::<EcdhTest>("ecdh_secp521r1_ecpoint_test.json");
        assert_eq!(tests.len(), P521_ECPOINTS);
        check_nist_ecdh::<EcdhP521>(cases.map(|case| tests[case].clone()));
    }

    fn wycheproof_p521_spki(cases: impl Iterator<Item = usize>, _test_name: &str) {
        let tests = wycheproof::<EcdhTest>("ecdh_secp521r1_test.json");
        assert_eq!(tests.len(), P521_SPKIS);
        check_nist_ecdh_spki::<EcdhP521>(cases.map(|case| tests[case].clone()));
    }

    fn check_montgomery(test: &EcdhTest, result: Result<Vec<u8>, Error>) {
        match (test.result, &result) {
            (ExpectedResult::Invalid, Err(e))
                if test.has_flag("PublicKeyTooLong")
                    && *e == KeyFormatError::WrongLength.into() => {}
            (ExpectedResult::Acceptable, Err(e))
                if test.has_flag("ZeroSharedSecret") && *e == KeyFormatError::SmallOrder.into() => {
            }
            (ExpectedResult::Invalid, Err(_))
                if test.has_flag("InvalidPublic") || test.has_flag("MissingOctetString") => {}
            // A zero shared secret must be refused, never returned.
            (ExpectedResult::Valid | ExpectedResult::Acceptable, Ok(shared))
                if !test.has_flag("ZeroSharedSecret") =>
            {
                assert_eq!(shared, &test.shared, "{}", test.id)
            }
            _ => panic!("{}: expected {:?} got {:?}", test.id, test.result, result),
        }
    }

    #[test]
    fn wycheproof_montgomery() {
        for test in wycheproof::<EcdhTest>("x25519_test.json") {
            let private = PrivateKey::<X25519>::from_scalar(&test.private).unwrap();
            let result = PublicKey::new(&test.public)
                .and_then(|peer| private.agree(&peer))
                .map(|s| public(&s));
            check_montgomery(&test, result);
        }
    }

    /// Private keys in PKCS#8, and public keys in SPKI.
    #[test]
    fn wycheproof_montgomery_pkcs8() {
        for test in wycheproof::<EcdhTest>("x25519_asn_test.json") {
            let peer = PublicKey::<X25519>::from_spki(&test.public);
            if let Ok(peer) = &peer {
                assert_eq!(peer.to_spki().as_ref(), &test.public[..], "{}", test.id);
            }
            let result = PrivateKey::<X25519>::from_pkcs8(&test.private)
                .and_then(|private| private.agree(&peer?).map(|s| public(&s)));
            check_montgomery(&test, result);
        }
    }

    /// The point `uncompressed`, compressed.
    fn compress(uncompressed: &[u8]) -> Vec<u8> {
        let (x, y) = uncompressed[1..].split_at(uncompressed.len() / 2);
        [&[2 | (y[y.len() - 1] & 1)][..], x].concat()
    }

    #[test]
    fn public_keys_round_trip() {
        fn check<A: Algorithm>() {
            let ours = generate::<A>().public_key().clone();
            let parsed = PublicKey::<A>::new(ours.as_ref()).unwrap();
            assert_eq!(parsed.as_ref(), ours.as_ref());
            let spki = ours.to_spki();
            let parsed = PublicKey::<A>::from_spki(spki.as_ref()).unwrap();
            assert_eq!(parsed.as_ref(), ours.as_ref());

            refuses::<X25519>(ours.as_ref(), spki.as_ref());
            refuses::<EcdhP256>(ours.as_ref(), spki.as_ref());
            refuses::<EcdhP384>(ours.as_ref(), spki.as_ref());
            refuses::<EcdhP521>(ours.as_ref(), spki.as_ref());
        }

        /// `B` refuses another algorithm's key, raw and in SPKI.
        fn refuses<B: Algorithm>(raw: &[u8], spki: &[u8]) {
            if generate::<B>().public_key().as_ref().len() != raw.len() {
                assert!(PublicKey::<B>::new(raw).is_err());
                assert_eq!(
                    PublicKey::<B>::from_spki(spki).err(),
                    Some(KeyFormatError::MismatchedSpkiAlgorithm.into())
                );
            }
        }
        each!(check);
    }

    #[test]
    fn decompresses_points() {
        each_nist!(check_decompresses);
    }

    fn check_decompresses<A: Nist>() {
        // What a peer agrees on with a key, however the key was encoded.
        let peer = generate::<A>();
        let agreed = |key: &PublicKey<A>| public(&peer.agree(key).unwrap());

        for _ in 0..16 {
            let private = generate::<A>();
            let ours = private.public_key();
            let compressed = compress(ours.as_ref());
            let parsed = PublicKey::<A>::new(&compressed).unwrap();
            assert_eq!(parsed.as_ref(), ours.as_ref());
            assert_eq!(agreed(&parsed), agreed(ours));

            // The other root of `x`.
            let mut negated = compressed.clone();
            negated[0] ^= 1;
            let other = PublicKey::<A>::new(&negated).unwrap();
            assert_ne!(other.as_ref(), ours.as_ref());
            assert_eq!(other.as_ref()[1..compressed.len()], compressed[1..]);

            // An SPKI's point may be compressed too, under
            // `id-ecPublicKey` or `id-ecDH`.
            for oid in [&asn1::oid::id_ecPublicKey, &asn1::oid::id_ecDH] {
                let mut der = [0; 256];
                let parameters = Some(asn1::Any::ObjectId(A::oid()));
                let der = spki::encode(&compressed, oid, parameters, &mut der).unwrap();
                let parsed = PublicKey::<A>::from_spki(der).unwrap();
                assert_eq!(parsed.as_ref(), ours.as_ref());
            }
        }

        let ours = generate::<A>().public_key().clone();

        // A hybrid point is taken, uncompressed once parsed, when its
        // prefix gives `y`'s parity and refused when it gives the other.
        let mut hybrid = ours.as_ref().to_vec();
        hybrid[0] = 6 | (hybrid[hybrid.len() - 1] & 1);
        let parsed = PublicKey::<A>::new(&hybrid).unwrap();
        assert_eq!(parsed.as_ref(), ours.as_ref());
        assert_eq!(agreed(&parsed), agreed(&ours));
        let mut other_y = hybrid.clone();
        other_y[0] ^= 1;

        // An unknown tag, an empty key, the wrong length, and `x` at or
        // above p are refused too.
        let compressed = compress(ours.as_ref());
        let mut short = hybrid.clone();
        short.pop();
        short[0] = 6 | (short[short.len() - 1] & 1);
        let refusals: [(&[u8], KeyFormatError); 7] = [
            (&other_y, KeyFormatError::PointEncoding),
            (&short, KeyFormatError::WrongLength),
            (
                &[&[5][..], &compressed[1..]].concat(),
                KeyFormatError::PointEncoding,
            ),
            (&[], KeyFormatError::WrongLength),
            (
                &compressed[..compressed.len() - 1],
                KeyFormatError::WrongLength,
            ),
            (
                &[&[2][..], &vec![0xff; compressed.len() - 1]].concat(),
                KeyFormatError::NotOnCurve,
            ),
            (&[0x06], KeyFormatError::PointEncoding),
        ];
        for (bytes, error) in refusals {
            assert_eq!(PublicKey::<A>::new(bytes).err(), Some(error.into()));
        }
    }
}
