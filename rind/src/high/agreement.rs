// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use core::fmt;

use super::asn1::{self, Type};
use super::curve::{self, Curve, MAX_SCALAR_LEN};
use super::pkcs8;
use super::sec1;
use super::signature::{Buffer, MAX_CURVE_PKCS8_LEN, MAX_CURVE_SPKI_LEN, Pkcs8, Spki};
use super::spki;
use crate::error::{Error, KeyFormatError};
use crate::low;
use crate::mid::{p256, p384, p521, x25519};

/// A key agreement algorithm: a curve and its public key encoding.
#[derive(PartialEq, Eq)]
pub struct Algorithm {
    id: AlgorithmId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum AlgorithmId {
    X25519,
    EcdhP256,
    EcdhP384,
    EcdhP521,
}

/// Runs `$body` with `$C` naming the curve type of `$algorithm`.
///
/// Its callers are `#[inline]` and the algorithms `const`, so a binary links
/// only the curves whose algorithms it names.
macro_rules! with_curve {
    ($algorithm:expr, |$C:ident| $body:expr) => {
        match $algorithm.id {
            AlgorithmId::X25519 => {
                type $C = X25519Curve;
                $body
            }
            AlgorithmId::EcdhP256 => {
                type $C = curve::P256;
                $body
            }
            AlgorithmId::EcdhP384 => {
                type $C = curve::P384;
                $body
            }
            AlgorithmId::EcdhP521 => {
                type $C = curve::P521;
                $body
            }
        }
    };
}

impl fmt::Debug for Algorithm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.id.fmt(f)
    }
}

impl Algorithm {
    /// Decodes a `SubjectPublicKeyInfo` that names this algorithm to the
    /// public key it holds, still to be parsed.
    fn decode_spki<'a>(&self, der: &'a [u8]) -> Result<&'a [u8], Error> {
        let ec = [&asn1::oid::id_ecPublicKey, &asn1::oid::id_ecDH];
        let curve = |oid: asn1::ObjectId| Some(asn1::Any::ObjectId(oid));
        match self.id {
            AlgorithmId::X25519 => spki::decode(der, &[&asn1::oid::id_X25519], None),
            AlgorithmId::EcdhP256 => spki::decode(der, &ec, curve(curve::P256::oid())),
            AlgorithmId::EcdhP384 => spki::decode(der, &ec, curve(curve::P384::oid())),
            AlgorithmId::EcdhP521 => spki::decode(der, &ec, curve(curve::P521::oid())),
        }
    }
}

/// X25519, with 32-byte public keys.
///
/// See [RFC7748](https://datatracker.ietf.org/doc/html/rfc7748).
pub const X25519: Algorithm = Algorithm {
    id: AlgorithmId::X25519,
};

/// ECDH on P-256, with X9.62 uncompressed public keys.
///
/// [`PublicKey::new`] also takes compressed and hybrid ones.
///
/// P-256 is also known as "NISTP256", "prime256v1", or "secp256r1".
pub const ECDH_P256: Algorithm = Algorithm {
    id: AlgorithmId::EcdhP256,
};

/// ECDH on P-384, with X9.62 uncompressed public keys.
///
/// [`PublicKey::new`] also takes compressed and hybrid ones.
///
/// P-384 is also known as "NISTP384", or "secp384r1".
pub const ECDH_P384: Algorithm = Algorithm {
    id: AlgorithmId::EcdhP384,
};

/// ECDH on P-521, with X9.62 uncompressed public keys.
///
/// [`PublicKey::new`] also takes compressed and hybrid ones.
///
/// P-521 is also known as "NISTP521", or "secp521r1".
pub const ECDH_P521: Algorithm = Algorithm {
    id: AlgorithmId::EcdhP521,
};

/// A private key, which agrees with any number of peers, wiped on drop.
///
/// It keeps its public key, computed once when it is generated or loaded.
pub struct PrivateKey {
    private: Private,
    public: PublicKey,
}

// `repr(u8)` puts `X25519` at tag zero, and every variant's key is plain
// words, so all-bits-zero is a valid value and `Drop` can wipe the tag and any
// unused tail along with the key.
#[repr(u8)]
enum Private {
    X25519(x25519::PrivateKey),
    P256(p256::PrivateKey),
    P384(p384::PrivateKey),
    P521(p521::PrivateKey),
}

/// Runs `$body` with `$key` bound to the curve's key that `$private` holds,
/// and `$C` naming the curve type.
macro_rules! on_private {
    ($private:expr, |$C:ident, $key:ident| $body:expr) => {
        match &$private {
            Private::X25519($key) => {
                type $C = X25519Curve;
                $body
            }
            Private::P256($key) => {
                type $C = curve::P256;
                $body
            }
            Private::P384($key) => {
                type $C = curve::P384;
                $body
            }
            Private::P521($key) => {
                type $C = curve::P521;
                $body
            }
        }
    };
}

// SAFETY: all-zero is the `X25519` variant, as `Private` says.
low::zeroable!(unsafe impl Zeroable for Private);

// SAFETY: a `Private` and a `PublicKey`, both `Zeroable`.
low::zeroable!(unsafe impl Zeroable for PrivateKey);

/// An encoded private key, as one of [`PrivateKey`]'s loaders takes it.
enum Source<'a> {
    Scalar(&'a [u8]),
    Pkcs8(&'a [u8]),
    Sec1(&'a [u8]),
}

impl PrivateKey {
    /// Generates a private key for `algorithm` from the system random source.
    #[inline]
    pub fn generate(algorithm: &'static Algorithm) -> Result<Self, Error> {
        with_curve!(algorithm, |C| Self::generate_on::<C>(algorithm))
    }

    /// Loads a private key for `algorithm` from its scalar: any 32 bytes
    /// for X25519, or a NIST curve's big-endian scalar, exactly the curve's
    /// length and refused unless it is from 1 to n - 1.
    ///
    /// This suits a JWK's `d`; prefer [`Self::from_pkcs8`] for stored keys.
    #[inline]
    pub fn from_scalar(algorithm: &'static Algorithm, scalar: &[u8]) -> Result<Self, Error> {
        Self::load(algorithm, Source::Scalar(scalar))
    }

    /// Loads a PKCS#8 private key for `algorithm`.
    ///
    /// X25519 takes RFC 8410 v1 or v2 and checks a v2 public key against
    /// the private key. A NIST curve takes v1 `ECPrivateKey` on its curve, as
    /// [`ecdsa::KeyPair::from_pkcs8`](crate::ecdsa::KeyPair::from_pkcs8)
    /// does.
    #[inline]
    pub fn from_pkcs8(algorithm: &'static Algorithm, der: &[u8]) -> Result<Self, Error> {
        Self::load(algorithm, Source::Pkcs8(der))
    }

    /// Loads a SEC1 (RFC 5915) `ECPrivateKey` on `algorithm`'s curve, as
    /// [`ecdsa::KeyPair::from_sec1`](crate::ecdsa::KeyPair::from_sec1)
    /// does.
    ///
    /// X25519 has no SEC1 encoding and refuses every key.
    #[inline]
    pub fn from_sec1(algorithm: &'static Algorithm, der: &[u8]) -> Result<Self, Error> {
        Self::load(algorithm, Source::Sec1(der))
    }

    #[inline]
    fn load(algorithm: &'static Algorithm, source: Source<'_>) -> Result<Self, Error> {
        with_curve!(algorithm, |C| Self::load_on::<C>(algorithm, source))
    }

    fn generate_on<C: Agree>(algorithm: &'static Algorithm) -> Result<Self, Error> {
        let key = C::random()?;
        let public = C::encode_public(&key, algorithm);
        Ok(Self {
            private: C::wrap(key),
            public,
        })
    }

    fn load_on<C: Agree>(algorithm: &'static Algorithm, source: Source<'_>) -> Result<Self, Error> {
        let (key, public) = C::load(algorithm, source)?;
        Ok(Self {
            private: C::wrap(key),
            public,
        })
    }

    /// Returns the public key to send to the peer.
    pub fn public_key(&self) -> &PublicKey {
        &self.public
    }

    /// Returns the key's algorithm.
    pub fn algorithm(&self) -> &'static Algorithm {
        self.public.algorithm()
    }

    /// Agrees on a secret with the peer's public key, refused with
    /// [`Error::Unsupported`] unless it is for this key's algorithm.
    ///
    /// X25519 rejects all-zero output from small-order points
    /// ([RFC 7748 section 6](https://datatracker.ietf.org/doc/html/rfc7748#section-6)).
    #[inline]
    pub fn agree(&self, peer: &PublicKey) -> Result<SharedSecret, Error> {
        let secret = on_private!(self.private, |C, key| C::agree(key, peer))?;
        Ok(SharedSecret(secret))
    }

    /// Encodes the private key as PKCS#8: v1 for X25519, and for a NIST
    /// curve as [`ecdsa::KeyPair::to_pkcs8`](crate::ecdsa::KeyPair::to_pkcs8)
    /// does, with its public key.
    pub fn to_pkcs8(&self) -> Pkcs8 {
        let public = self.public.as_ref();
        let mut output = [0; MAX_CURVE_PKCS8_LEN];
        Pkcs8::encoded(on_private!(self.private, |C, key| C::encode_pkcs8(
            key,
            public,
            &mut output
        )))
    }

    /// Encodes the private key as the scalar [`Self::from_scalar`] loads.
    pub fn to_scalar(&self) -> Scalar {
        let _entry = low::Entry::new_secret();
        low::Entry::assert_secret_held();
        let mut output = [0; MAX_SCALAR_LEN];
        Scalar(Buffer::encoded(on_private!(self.private, |C, key| {
            C::encode_scalar(key, &mut output)
        })))
    }
}

impl Drop for PrivateKey {
    fn drop(&mut self) {
        // The public key is not secret, but a key type wipes its whole value.
        low::zeroise_value(self);
    }
}

impl fmt::Debug for PrivateKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PrivateKey")
            .field("algorithm", self.algorithm())
            .finish_non_exhaustive()
    }
}

/// A private key as its scalar, which [`PrivateKey::from_scalar`]
/// loads, wiped on drop.
pub struct Scalar(Buffer<MAX_SCALAR_LEN>);

impl AsRef<[u8]> for Scalar {
    fn as_ref(&self) -> &[u8] {
        self.0.as_ref()
    }
}

impl fmt::Debug for Scalar {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Scalar").finish_non_exhaustive()
    }
}

impl Drop for Scalar {
    fn drop(&mut self) {
        low::zeroise_value(&mut self.0);
    }
}

/// A curve's key agreement operations and private key type.
trait Agree: Sized + 'static {
    type Key: 'static;

    fn random() -> Result<Self::Key, Error>;

    /// Loads a key and its public key, checked against any public key the
    /// encoding carries.
    fn load(
        algorithm: &'static Algorithm,
        source: Source<'_>,
    ) -> Result<(Self::Key, PublicKey), Error>;

    fn wrap(key: Self::Key) -> Private;

    fn encode_public(key: &Self::Key, algorithm: &'static Algorithm) -> PublicKey;

    /// Fails with [`Error::Unsupported`] unless `peer` is on this curve.
    fn agree(key: &Self::Key, peer: &PublicKey) -> Result<Secret, Error>;

    fn encode_pkcs8<'a>(
        key: &Self::Key,
        public: &[u8],
        output: &'a mut [u8],
    ) -> Result<&'a [u8], Error>;

    fn encode_scalar<'a>(key: &Self::Key, output: &'a mut [u8]) -> Result<&'a [u8], Error>;

    /// Parses a peer's public key as [`PublicKey::new`] does.
    fn parse_public(algorithm: &'static Algorithm, bytes: &[u8]) -> Result<PublicKey, Error>;
}

/// RFC 7748 key agreement with RFC 8410 key encodings.
macro_rules! montgomery_curve {
    ($curve:ident, $variant:ident, $curve_type:ident, $len:literal, $oid:ident,
     $load:ident, $encode:ident) => {
        enum $curve_type {}

        impl Agree for $curve_type {
            type Key = $curve::PrivateKey;

            fn random() -> Result<Self::Key, Error> {
                $curve::PrivateKey::new_random()
            }

            fn load(
                algorithm: &'static Algorithm,
                source: Source<'_>,
            ) -> Result<(Self::Key, PublicKey), Error> {
                let key = match source {
                    Source::Scalar(scalar) => $curve::PrivateKey::from_bytes(scalar)?,
                    Source::Pkcs8(der) => return $load(algorithm, der),
                    Source::Sec1(_) => return Err(KeyFormatError::MismatchedSec1Curve.into()),
                };
                let public = Self::encode_public(&key, algorithm);
                Ok((key, public))
            }

            fn wrap(key: Self::Key) -> Private {
                Private::$variant(key)
            }

            fn encode_public(key: &Self::Key, algorithm: &'static Algorithm) -> PublicKey {
                let public = key.public_key();
                PublicKey::from_encoding(algorithm, &public.as_bytes(), Point::$variant(public))
            }

            fn agree(key: &Self::Key, peer: &PublicKey) -> Result<Secret, Error> {
                match &peer.point {
                    Point::$variant(peer) => Ok(Secret::$variant(key.diffie_hellman(peer)?)),
                    _ => Err(Error::Unsupported),
                }
            }

            fn encode_pkcs8<'a>(
                key: &Self::Key,
                _: &[u8],
                output: &'a mut [u8],
            ) -> Result<&'a [u8], Error> {
                $encode(key, output)
            }

            fn encode_scalar<'a>(key: &Self::Key, output: &'a mut [u8]) -> Result<&'a [u8], Error> {
                let Some(output) = output.get_mut(..$len) else {
                    return Err(Error::WrongLength);
                };
                output.copy_from_slice(&key.secret_bytes());
                Ok(output)
            }

            fn parse_public(
                algorithm: &'static Algorithm,
                bytes: &[u8],
            ) -> Result<PublicKey, Error> {
                let point = $curve::PublicKey::try_from_slice(bytes)?;
                Ok(PublicKey::from_encoding(
                    algorithm,
                    bytes,
                    Point::$variant(point),
                ))
            }
        }

        // RFC 8410 wraps the scalar in a second OCTET STRING.
        fn $load(
            algorithm: &'static Algorithm,
            der: &[u8],
        ) -> Result<($curve::PrivateKey, PublicKey), Error> {
            let _entry = low::Entry::new_secret();
            let (scalar, supplied) = pkcs8::decode_curve(der, &asn1::oid::$oid)?;
            let key = $curve::PrivateKey::from_bytes(scalar)?;
            let public = $curve_type::encode_public(&key, algorithm);
            match supplied {
                Some(public_key) if public_key != public.as_ref() => {
                    Err(KeyFormatError::MismatchedPkcs8PublicKey.into())
                }
                _ => Ok((key, public)),
            }
        }

        // PKCS#8 v1 omits the public key.
        fn $encode<'a>(key: &$curve::PrivateKey, output: &'a mut [u8]) -> Result<&'a [u8], Error> {
            let _entry = low::Entry::new_secret();
            let mut private_key = [0u8; $len + 2];
            let len = asn1::OctetString::new(&key.secret_bytes())
                .encode(&mut private_key, 0)
                .map_err(|_| Error::WrongLength)?;
            let encoded = pkcs8::Key::construct(
                #[expect(
                    clippy::indexing_slicing,
                    reason = "encode returns the bytes it wrote into private_key, so len fits"
                )]
                &private_key[..len],
                None,
                asn1::oid::$oid.clone(),
                None,
            )
            .encode(output)?;
            // The caller owns the encoding, as with the key's scalar.
            low::ct::public_slice(encoded);
            Ok(encoded)
        }
    };
}

montgomery_curve!(
    x25519,
    X25519,
    X25519Curve,
    32,
    id_X25519,
    x25519_from_pkcs8,
    x25519_to_pkcs8
);

/// Implements [`Agree`] for a NIST curve, whose `parse_public` takes an X9.62
/// point, uncompressed, compressed, or hybrid, as its uncompressed encoding.
macro_rules! nist_curve {
    ($curve:ident, $variant:ident, $curve_type:ty) => {
        impl Agree for $curve_type {
            type Key = $curve::PrivateKey;

            fn random() -> Result<Self::Key, Error> {
                $curve::PrivateKey::new_random()
            }

            fn load(
                algorithm: &'static Algorithm,
                source: Source<'_>,
            ) -> Result<(Self::Key, PublicKey), Error> {
                let _entry = low::Entry::new_secret();
                let decoded = match source {
                    Source::Scalar(scalar) if scalar.len() == $curve::Scalar::BYTES => {
                        let key = $curve::PrivateKey::from_bytes(scalar)?;
                        let public = Self::encode_public(&key, algorithm);
                        return Ok((key, public));
                    }
                    Source::Scalar(_) => return Err(KeyFormatError::WrongLength.into()),
                    Source::Pkcs8(der) => sec1::decode_pkcs8(der, &<$curve_type>::oid())?,
                    Source::Sec1(der) => sec1::decode(der, &<$curve_type>::oid())?,
                };
                let key = $curve::PrivateKey::from_bytes(decoded.private_key)?;
                let public = Self::encode_public(&key, algorithm);
                match decoded.public_key {
                    Some(encoded) if !sec1::is_public_key(public.as_ref(), encoded) => {
                        Err(KeyFormatError::MismatchedSec1PublicKey.into())
                    }
                    _ => Ok((key, public)),
                }
            }

            fn wrap(key: Self::Key) -> Private {
                Private::$variant(key)
            }

            fn encode_public(key: &Self::Key, algorithm: &'static Algorithm) -> PublicKey {
                let public = key.public_key();
                PublicKey::from_encoding(
                    algorithm,
                    &public.as_bytes_uncompressed(),
                    Point::$variant(public),
                )
            }

            fn agree(key: &Self::Key, peer: &PublicKey) -> Result<Secret, Error> {
                match &peer.point {
                    Point::$variant(peer) => Ok(Secret::$variant(key.diffie_hellman(peer)?)),
                    _ => Err(Error::Unsupported),
                }
            }

            fn encode_pkcs8<'a>(
                key: &Self::Key,
                public: &[u8],
                output: &'a mut [u8],
            ) -> Result<&'a [u8], Error> {
                let _entry = low::Entry::new_secret();
                sec1::encode_pkcs8(&key.secret_bytes(), public, <$curve_type>::oid(), output)
            }

            fn encode_scalar<'a>(key: &Self::Key, output: &'a mut [u8]) -> Result<&'a [u8], Error> {
                let Some(output) = output.get_mut(..$curve::Scalar::BYTES) else {
                    return Err(Error::WrongLength);
                };
                output.copy_from_slice(&key.secret_bytes());
                Ok(output)
            }

            fn parse_public(
                algorithm: &'static Algorithm,
                bytes: &[u8],
            ) -> Result<PublicKey, Error> {
                let mut decompressed = [0; $curve::PublicKey::BYTES];
                let point = match bytes.first() {
                    Some(0x04) => bytes,
                    Some(0x02 | 0x03) => $curve::PublicKey::decompress(bytes, &mut decompressed)?,
                    Some(0x06 | 0x07) => sec1::hybrid(bytes, &mut decompressed)?,
                    Some(_) => return Err(KeyFormatError::PointEncoding.into()),
                    None => return Err(KeyFormatError::WrongLength.into()),
                };
                let parsed = $curve::PublicKey::from_x962_uncompressed(point)?;
                Ok(PublicKey::from_encoding(
                    algorithm,
                    point,
                    Point::$variant(parsed),
                ))
            }
        }
    };
}

nist_curve!(p256, P256, curve::P256);
nist_curve!(p384, P384, curve::P384);
nist_curve!(p521, P521, curve::P521);

/// A public key: 32 bytes for X25519, or an X9.62 uncompressed point.
///
/// It holds its point parsed, checked once when it is built, for
/// [`PrivateKey::agree`].
#[derive(Clone)]
pub struct PublicKey {
    algorithm: low::ZeroableRef<Algorithm>,
    bytes: [u8; Self::MAX_LEN],
    len: usize,
    point: Point,
}

// As `Private`: all-bits-zero is a valid `X25519` point, so `PrivateKey`'s
// drop can wipe its public key.
#[derive(Clone)]
#[repr(u8)]
enum Point {
    X25519(x25519::PublicKey),
    P256(p256::PublicKey),
    P384(p384::PublicKey),
    P521(p521::PublicKey),
}

// SAFETY: all-zero is the `X25519` variant of an all-zero point.
low::zeroable!(unsafe impl Zeroable for Point);

impl PublicKey {
    // P-521's uncompressed point.
    const MAX_LEN: usize = p521::PublicKey::BYTES;

    /// Parses a peer's public key for `algorithm`: any 32 bytes for X25519,
    /// or a NIST curve's X9.62 point, uncompressed, compressed, or hybrid
    /// (prefix `0x06` or `0x07`, then both coordinates, as aws-lc-rs takes
    /// it), refused off the curve.
    ///
    /// Its bytes are then a NIST curve's point uncompressed.
    #[inline]
    pub fn new(algorithm: &'static Algorithm, bytes: &[u8]) -> Result<Self, Error> {
        with_curve!(algorithm, |C| C::parse_public(algorithm, bytes))
    }

    /// Parses a public key for `algorithm` from its `SubjectPublicKeyInfo`
    /// DER, as [`Self::new`] parses the key it holds.
    ///
    /// A NIST curve's key names `id-ecPublicKey` and the curve, or, as
    /// WebCrypto also takes for ECDH, `id-ecDH`.
    #[inline]
    pub fn from_spki(algorithm: &'static Algorithm, der: &[u8]) -> Result<Self, Error> {
        Self::new(algorithm, algorithm.decode_spki(der)?)
    }

    /// Returns the key's algorithm.
    pub fn algorithm(&self) -> &'static Algorithm {
        self.algorithm.get()
    }

    /// Encodes the public key as a `SubjectPublicKeyInfo`: RFC 8410, or
    /// `id-ecPublicKey` on the key's curve.
    pub fn to_spki(&self) -> Spki {
        let ec = &asn1::oid::id_ecPublicKey;
        let (algorithm, curve) = match self.algorithm().id {
            AlgorithmId::X25519 => (&asn1::oid::id_X25519, None),
            AlgorithmId::EcdhP256 => (ec, Some(curve::P256::oid())),
            AlgorithmId::EcdhP384 => (ec, Some(curve::P384::oid())),
            AlgorithmId::EcdhP521 => (ec, Some(curve::P521::oid())),
        };
        Spki::encoded(spki::encode(
            self.as_ref(),
            algorithm,
            curve.map(asn1::Any::ObjectId),
            &mut [0; MAX_CURVE_SPKI_LEN],
        ))
    }

    #[expect(
        clippy::indexing_slicing,
        reason = "callers pass checked encodings of at most P-521 public key size, MAX_LEN"
    )]
    fn from_encoding(algorithm: &'static Algorithm, encoded: &[u8], point: Point) -> Self {
        let mut public = Self {
            algorithm: low::ZeroableRef::new(algorithm),
            bytes: [0; Self::MAX_LEN],
            len: encoded.len(),
            point,
        };
        public.bytes[..encoded.len()].copy_from_slice(encoded);
        public
    }
}

// SAFETY: a `ZeroableRef`, bytes, a length, and a `Zeroable` point.
low::zeroable!(unsafe impl Zeroable for PublicKey);

impl AsRef<[u8]> for PublicKey {
    #[expect(
        clippy::indexing_slicing,
        reason = "len is an encoding length that from_encoding fit in bytes, so len <= MAX_LEN"
    )]
    fn as_ref(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}

impl fmt::Debug for PublicKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("PublicKey").field(&self.as_ref()).finish()
    }
}

/// The secret both parties agree on, wiped on drop.
pub struct SharedSecret(Secret);

// As `Private`: all-bits-zero is a valid `X25519` secret.
#[repr(u8)]
enum Secret {
    X25519(x25519::SharedSecret),
    P256(p256::SharedSecret),
    P384(p384::SharedSecret),
    P521(p521::SharedSecret),
}

impl AsRef<[u8]> for SharedSecret {
    fn as_ref(&self) -> &[u8] {
        match &self.0 {
            Secret::X25519(secret) => &secret.0,
            Secret::P256(secret) => &secret.0,
            Secret::P384(secret) => &secret.0,
            Secret::P521(secret) => &secret.0,
        }
    }
}

// SAFETY: all-zero is the `X25519` variant of an all-zero secret.
low::zeroable!(unsafe impl Zeroable for Secret);

impl Drop for SharedSecret {
    fn drop(&mut self) {
        low::zeroise_value(&mut self.0);
    }
}

impl fmt::Debug for SharedSecret {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("SharedSecret").finish_non_exhaustive()
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use serde::Deserialize;

    use super::*;
    use crate::ecdsa::{KeyPair as EcdsaKeyPair, sign};
    use crate::test::{ExpectedResult, sharded, wycheproof};

    /// CAVP's ECC CDH primitive vectors, as no ACVP sample set holds a curve
    /// rind offers.
    #[test]
    fn cavp_ecdh() {
        use crate::test::{CavpSink, Value, process_cavp};

        #[derive(Default)]
        struct State {
            algorithm: Option<&'static Algorithm>,
            peer: Vec<u8>,
            private: Vec<u8>,
            public: Vec<u8>,
            tests: usize,
        }

        // CAVP writes some P-521 values with a leading zero byte too many.
        fn fixed(value: &Value<'_>, len: usize) -> Vec<u8> {
            let value = value.bytes();
            let value = &value[value.len().saturating_sub(len)..];
            [&vec![0; len - value.len()][..], value].concat()
        }

        impl CavpSink for State {
            fn on_meta(&mut self, meta: &str) {
                self.algorithm = match meta {
                    "P-256" => Some(&ECDH_P256),
                    "P-384" => Some(&ECDH_P384),
                    "P-521" => Some(&ECDH_P521),
                    _ => None,
                };
            }

            fn on_value(&mut self, name: &str, value: Value<'_>) {
                let Some(algorithm) = self.algorithm else {
                    return;
                };
                let len = match algorithm.id {
                    AlgorithmId::EcdhP256 => 32,
                    AlgorithmId::EcdhP384 => 48,
                    _ => 66,
                };
                match name {
                    "COUNT" => {}
                    "QCAVSx" => self.peer = [vec![0x04], fixed(&value, len)].concat(),
                    "QCAVSy" => self.peer.extend(fixed(&value, len)),
                    "dIUT" => self.private = fixed(&value, len),
                    "QIUTx" => self.public = [vec![0x04], fixed(&value, len)].concat(),
                    "QIUTy" => self.public.extend(fixed(&value, len)),
                    "ZIUT" => {
                        let key = PrivateKey::from_scalar(algorithm, &self.private).unwrap();
                        assert_eq!(key.public_key().as_ref(), self.public);
                        let peer = PublicKey::new(algorithm, &self.peer).unwrap();
                        let shared = public(&key.agree(&peer).unwrap());
                        assert_eq!(shared, fixed(&value, len));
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

    const ALGORITHMS: [&Algorithm; 4] = [&X25519, &ECDH_P256, &ECDH_P384, &ECDH_P521];

    fn public(secret: &SharedSecret) -> Vec<u8> {
        let mut secret = secret.as_ref().to_vec();
        low::ct::public_slice(&mut secret);
        secret
    }

    #[test]
    fn refuses_other_algorithms_keys() {
        for algorithm in ALGORITHMS {
            let key = PrivateKey::generate(algorithm).unwrap();
            for other in ALGORITHMS.into_iter().filter(|a| a.id != algorithm.id) {
                let peer = PrivateKey::generate(other).unwrap();
                assert_eq!(key.agree(peer.public_key()).err(), Some(Error::Unsupported));
            }
        }
    }

    /// Each loader, with the scalar inside its encoding marked secret, so
    /// that ctgrind checks parsing it branches on nothing secret.
    #[test]
    fn loads_in_constant_time() {
        type Load = fn(&'static Algorithm, &[u8]) -> Result<PrivateKey, Error>;
        for algorithm in ALGORITHMS {
            let key = PrivateKey::generate(algorithm).unwrap();
            let peer = PrivateKey::generate(algorithm)
                .unwrap()
                .public_key()
                .clone();
            let mut scalar = key.to_scalar().as_ref().to_vec();
            low::ct::public_slice(&mut scalar);
            let mut encodings: Vec<(Load, Vec<u8>)> = vec![
                (PrivateKey::from_scalar, scalar.clone()),
                (PrivateKey::from_pkcs8, key.to_pkcs8().as_ref().to_vec()),
            ];
            let curve = match algorithm.id {
                AlgorithmId::X25519 => None,
                AlgorithmId::EcdhP256 => Some(curve::P256::oid()),
                AlgorithmId::EcdhP384 => Some(curve::P384::oid()),
                AlgorithmId::EcdhP521 => Some(curve::P521::oid()),
            };
            if let Some(curve) = curve {
                let mut sec1 = [0; 256];
                let sec1 = sec1::encode(&scalar, key.public_key().as_ref(), Some(curve), &mut sec1);
                encodings.push((PrivateKey::from_sec1, sec1.unwrap().to_vec()));
            }

            for (load, mut encoding) in encodings {
                let at = encoding
                    .windows(scalar.len())
                    .position(|w| w == scalar)
                    .unwrap();
                low::ct::secret_slice(&mut encoding[at..at + scalar.len()]);
                let loaded = load(algorithm, &encoding).unwrap();
                public(&loaded.agree(&peer).unwrap());
            }
        }
    }

    #[test]
    fn loads_ecdsa_keys() {
        for (algorithm, signing, pkcs8, sec1) in [
            (
                &ECDH_P256,
                &sign::P256_SHA256_ASN1,
                &include_bytes!("ecdsa/secp256r1.pkcs8.der")[..],
                &include_bytes!("ecdsa/secp256r1.der")[..],
            ),
            (
                &ECDH_P384,
                &sign::P384_SHA384_ASN1,
                &include_bytes!("ecdsa/secp384r1.pkcs8.der")[..],
                &include_bytes!("ecdsa/secp384r1.der")[..],
            ),
            (
                &ECDH_P521,
                &sign::P521_SHA512_ASN1,
                &include_bytes!("ecdsa/secp521r1.pkcs8.der")[..],
                &include_bytes!("ecdsa/secp521r1.der")[..],
            ),
        ] {
            let ecdsa = EcdsaKeyPair::from_pkcs8(signing, pkcs8).unwrap();
            let from_pkcs8 = PrivateKey::from_pkcs8(algorithm, pkcs8).unwrap();
            let from_sec1 = PrivateKey::from_sec1(algorithm, sec1).unwrap();
            for key in [&from_pkcs8, &from_sec1] {
                assert_eq!(key.public_key().as_ref(), ecdsa.public_key().as_ref());
                assert_eq!(key.to_pkcs8().as_ref(), ecdsa.to_pkcs8().as_ref());
            }
            // Reject keys for a different curve or algorithm.
            for other in [&ECDH_P256, &ECDH_P384, &ECDH_P521] {
                if other != algorithm {
                    assert_eq!(
                        PrivateKey::from_pkcs8(other, pkcs8).err(),
                        Some(KeyFormatError::MismatchedPkcs8Parameters.into())
                    );
                    assert_eq!(
                        PrivateKey::from_sec1(other, sec1).err(),
                        Some(KeyFormatError::MismatchedSec1Curve.into())
                    );
                }
            }
            assert_eq!(
                PrivateKey::from_pkcs8(&X25519, pkcs8).err(),
                Some(KeyFormatError::MismatchedPkcs8Algorithm.into())
            );
            assert_eq!(
                PrivateKey::from_sec1(&X25519, sec1).err(),
                Some(KeyFormatError::MismatchedSec1Curve.into())
            );
        }
        assert_eq!(
            PrivateKey::from_sec1(
                &ECDH_P256,
                include_bytes!("ecdsa/secp256r1.wrong-public-key.der")
            )
            .err(),
            Some(KeyFormatError::MismatchedSec1PublicKey.into())
        );
    }

    #[test]
    fn refuses_scalars() {
        for (algorithm, len) in [
            (&X25519, 32),
            (&ECDH_P256, 32),
            (&ECDH_P384, 48),
            (&ECDH_P521, 66),
        ] {
            for wrong in [0, len - 1, len + 1] {
                assert_eq!(
                    PrivateKey::from_scalar(algorithm, &vec![1; wrong]).err(),
                    Some(KeyFormatError::WrongLength.into()),
                );
            }
        }
        // Zero, and n, the smallest scalar not below it.
        let n = |hex: &str| hex::decode(hex).unwrap();
        for (algorithm, n) in [
            (
                &ECDH_P256,
                n("ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551"),
            ),
            (
                &ECDH_P384,
                n(
                    "ffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973",
                ),
            ),
            (
                &ECDH_P521,
                n(
                    "01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409",
                ),
            ),
        ] {
            for scalar in [vec![0; n.len()], n] {
                assert_eq!(
                    PrivateKey::from_scalar(algorithm, &scalar).err(),
                    Some(KeyFormatError::ScalarOutOfRange.into()),
                );
            }
        }
    }

    #[test]
    fn montgomery_pkcs8() {
        let key = PrivateKey::generate(&X25519).unwrap();
        let scalar = low::ct::public_bytes(key.to_scalar().as_ref());
        // RFC 8410 OneAsymmetricKey, with the public BIT STRING
        // implicitly tagged [1].
        let v2 = |public: &PublicKey| {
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
        let loaded = PrivateKey::from_pkcs8(&X25519, &v2(key.public_key())).unwrap();
        assert_eq!(loaded.public_key().as_ref(), key.public_key().as_ref());
        assert_eq!(loaded.to_pkcs8().as_ref(), key.to_pkcs8().as_ref());
        let other = PrivateKey::generate(&X25519).unwrap();
        assert_eq!(
            PrivateKey::from_pkcs8(&X25519, &v2(other.public_key())).err(),
            Some(KeyFormatError::MismatchedPkcs8PublicKey.into())
        );
        assert_eq!(
            PrivateKey::from_pkcs8(&X25519, include_bytes!("asn1/testdata/ed25519-p8v1.bin")).err(),
            Some(KeyFormatError::MismatchedPkcs8Algorithm.into())
        );
        assert_eq!(
            PrivateKey::from_pkcs8(&ECDH_P256, key.to_pkcs8().as_ref()).err(),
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
    fn check_nist_ecdh(
        tests: impl IntoIterator<Item = EcdhTest>,
        algorithm: &'static Algorithm,
        len: usize,
    ) {
        let mut keys = HashMap::new();
        for test in tests {
            let private = keys
                .entry(fixed_scalar(&test.private, len))
                .or_insert_with_key(|scalar| PrivateKey::from_scalar(algorithm, scalar).unwrap());
            let result = PublicKey::new(algorithm, &test.public)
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
    fn check_nist_ecdh_spki(
        tests: impl IntoIterator<Item = EcdhTest>,
        algorithm: &'static Algorithm,
        len: usize,
    ) {
        let mut keys = HashMap::new();
        for test in tests {
            let private = keys
                .entry(fixed_scalar(&test.private, len))
                .or_insert_with_key(|scalar| PrivateKey::from_scalar(algorithm, scalar).unwrap());
            let peer = PublicKey::from_spki(algorithm, &test.public);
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
        check_nist_ecdh(ecpoint, &ECDH_P256, 32);
        let spki = wycheproof("ecdh_secp256r1_test.json");
        check_nist_ecdh_spki(spki, &ECDH_P256, 32);
    }

    #[test]
    fn wycheproof_p384() {
        let ecpoint = wycheproof("ecdh_secp384r1_ecpoint_test.json");
        check_nist_ecdh(ecpoint, &ECDH_P384, 48);
        let spki = wycheproof("ecdh_secp384r1_test.json");
        check_nist_ecdh_spki(spki, &ECDH_P384, 48);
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
        check_nist_ecdh(cases.map(|case| tests[case].clone()), &ECDH_P521, 66);
    }

    fn wycheproof_p521_spki(cases: impl Iterator<Item = usize>, _test_name: &str) {
        let tests = wycheproof::<EcdhTest>("ecdh_secp521r1_test.json");
        assert_eq!(tests.len(), P521_SPKIS);
        check_nist_ecdh_spki(cases.map(|case| tests[case].clone()), &ECDH_P521, 66);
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
            let private = PrivateKey::from_scalar(&X25519, &test.private).unwrap();
            let result = PublicKey::new(&X25519, &test.public)
                .and_then(|peer| private.agree(&peer))
                .map(|s| public(&s));
            check_montgomery(&test, result);
        }
    }

    /// Private keys in PKCS#8, and public keys in SPKI.
    #[test]
    fn wycheproof_montgomery_pkcs8() {
        for test in wycheproof::<EcdhTest>("x25519_asn_test.json") {
            let peer = PublicKey::from_spki(&X25519, &test.public);
            if let Ok(peer) = &peer {
                assert_eq!(peer.to_spki().as_ref(), &test.public[..], "{}", test.id);
            }
            let result = PrivateKey::from_pkcs8(&X25519, &test.private)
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
        for algorithm in ALGORITHMS {
            let ours = PrivateKey::generate(algorithm)
                .unwrap()
                .public_key()
                .clone();
            let parsed = PublicKey::new(algorithm, ours.as_ref()).unwrap();
            assert_eq!(parsed.as_ref(), ours.as_ref());
            let spki = ours.to_spki();
            let parsed = PublicKey::from_spki(algorithm, spki.as_ref()).unwrap();
            assert_eq!(parsed.as_ref(), ours.as_ref());

            // Another algorithm's key is refused, raw and in SPKI.
            for other in ALGORITHMS.into_iter().filter(|a| a.id != algorithm.id) {
                assert!(PublicKey::new(other, ours.as_ref()).is_err());
                assert_eq!(
                    PublicKey::from_spki(other, spki.as_ref()).err(),
                    Some(KeyFormatError::MismatchedSpkiAlgorithm.into())
                );
            }
        }
    }

    #[test]
    fn decompresses_points() {
        for algorithm in [&ECDH_P256, &ECDH_P384, &ECDH_P521] {
            for _ in 0..16 {
                let private = PrivateKey::generate(algorithm).unwrap();
                let ours = private.public_key();
                let compressed = compress(ours.as_ref());
                let parsed = PublicKey::new(algorithm, &compressed).unwrap();
                assert_eq!(parsed.as_ref(), ours.as_ref());

                // The other root of `x`.
                let mut negated = compressed.clone();
                negated[0] ^= 1;
                let other = PublicKey::new(algorithm, &negated).unwrap();
                assert_ne!(other.as_ref(), ours.as_ref());
                assert_eq!(other.as_ref()[1..compressed.len()], compressed[1..]);

                // A peer's compressed point agrees as its uncompressed one.
                let peer = PrivateKey::generate(algorithm).unwrap();
                let want = public(&peer.agree(ours).unwrap());
                assert_eq!(public(&peer.agree(&parsed).unwrap()), want);

                // An SPKI's point may be compressed too, under
                // `id-ecPublicKey` or `id-ecDH`.
                let curve = match algorithm.id {
                    AlgorithmId::EcdhP256 => curve::P256::oid(),
                    AlgorithmId::EcdhP384 => curve::P384::oid(),
                    _ => curve::P521::oid(),
                };
                for oid in [&asn1::oid::id_ecPublicKey, &asn1::oid::id_ecDH] {
                    let mut der = [0; 256];
                    let parameters = Some(asn1::Any::ObjectId(curve.clone()));
                    let der = spki::encode(&compressed, oid, parameters, &mut der).unwrap();
                    let parsed = PublicKey::from_spki(algorithm, der).unwrap();
                    assert_eq!(parsed.as_ref(), ours.as_ref());
                }
            }

            let ours = PrivateKey::generate(algorithm)
                .unwrap()
                .public_key()
                .clone();

            // A hybrid point is taken, uncompressed once parsed, when its
            // prefix gives `y`'s parity and refused when it gives the other.
            let mut hybrid = ours.as_ref().to_vec();
            hybrid[0] = 6 | (hybrid[hybrid.len() - 1] & 1);
            let parsed = PublicKey::new(algorithm, &hybrid).unwrap();
            assert_eq!(parsed.as_ref(), ours.as_ref());
            let peer = PrivateKey::generate(algorithm).unwrap();
            assert_eq!(
                public(&peer.agree(&parsed).unwrap()),
                public(&peer.agree(&ours).unwrap())
            );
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
                assert_eq!(PublicKey::new(algorithm, bytes).err(), Some(error.into()));
            }
        }
    }
}
