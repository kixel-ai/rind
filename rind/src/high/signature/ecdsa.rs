// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! ECDSA's public API: key pairs, public keys, and the algorithms each is
//! bound to.

use core::fmt;

use super::{
    Buffer, HashId, MAX_CURVE_PKCS8_LEN, MAX_CURVE_SPKI_LEN, Pkcs8, Sec1, Spki, with_hash,
};
use crate::error::{Error, KeyFormatError};
use crate::high::asn1;
use crate::high::curve::{
    Curve, MAX_SCALAR_LEN, MAX_UNCOMPRESSED_PUBLIC_KEY_LEN, P256, P384, P521,
};
use crate::high::digest::{Digest, Id};
use crate::high::ecdsa::{self, EncodedPoint};
use crate::high::hash::SignatureHash;
use crate::high::{sec1, spki};
use crate::low::{self, zeroable};
use crate::mid::{p256, p384, p521};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
enum CurveId {
    P256,
    P384,
    P521,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
enum EcdsaEncoding {
    /// A DER `Ecdsa-Sig-Value`, as X.509 and TLS use.
    Asn1,
    /// `r || s`, each the curve's scalar length, as JWS uses.
    Fixed,
}

/// A curve, a hash, and a signature encoding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Ecdsa {
    curve: CurveId,
    hash: HashId,
    encoding: EcdsaEncoding,
}

/// Runs `$body` with `$C` naming the curve type for `$curve`.
macro_rules! with_curve {
    ($curve:expr, |$C:ident| $body:expr) => {
        match $curve {
            CurveId::P256 => {
                type $C = P256;
                $body
            }
            CurveId::P384 => {
                type $C = P384;
                $body
            }
            CurveId::P521 => {
                type $C = P521;
                $body
            }
        }
    };
}

/// A curve's place in [`EcdsaPublicKey`] and [`EcdsaKey`], and its decompression.
trait EcdsaCurve: Curve<PublicKey: Clone> + Sized + 'static {
    /// Writes the compressed `point` to `output` as an uncompressed one.
    fn decompress<'a>(point: &[u8], output: &'a mut [u8]) -> Result<&'a [u8], Error>;

    fn key(key: ecdsa::VerifyingKey<Self>) -> EcdsaPublicKey;

    fn pair(pair: ecdsa::SigningKey<Self>) -> EcdsaKey;
}

macro_rules! ecdsa_curve {
    ($curve:ident, $module:ident) => {
        impl EcdsaCurve for $curve {
            fn decompress<'a>(point: &[u8], output: &'a mut [u8]) -> Result<&'a [u8], Error> {
                $module::PublicKey::decompress(point, output)
            }

            fn key(key: ecdsa::VerifyingKey<Self>) -> EcdsaPublicKey {
                EcdsaPublicKey::$curve(key)
            }

            fn pair(pair: ecdsa::SigningKey<Self>) -> EcdsaKey {
                EcdsaKey::$curve(pair)
            }
        }
    };
}

ecdsa_curve!(P256, p256);
ecdsa_curve!(P384, p384);
ecdsa_curve!(P521, p521);

/// A parsed public key on whichever curve its algorithm names.
// `repr(u8)` puts `P256` at tag zero, and every key is plain words beside a
// `ZeroableRef`, so all-bits-zero is a valid value, as a key pair's wipe
// needs.
#[allow(
    clippy::large_enum_variant,
    reason = "a boxed key would allocate, and the wipe needs the key inline"
)]
#[repr(u8)]
enum EcdsaPublicKey {
    P256(ecdsa::VerifyingKey<P256>),
    P384(ecdsa::VerifyingKey<P384>),
    P521(ecdsa::VerifyingKey<P521>),
}

impl Clone for EcdsaPublicKey {
    fn clone(&self) -> Self {
        match self {
            Self::P256(key) => Self::P256(key.clone()),
            Self::P384(key) => Self::P384(key.clone()),
            Self::P521(key) => Self::P521(key.clone()),
        }
    }
}

/// Runs `$body` with `$key` bound to whichever curve's [`ecdsa::VerifyingKey`]
/// `$key_enum` holds.
macro_rules! on_key {
    ($key_enum:expr, |$key:ident| $body:expr) => {
        match $key_enum {
            EcdsaPublicKey::P256($key) => $body,
            EcdsaPublicKey::P384($key) => $body,
            EcdsaPublicKey::P521($key) => $body,
        }
    };
}

/// An ECDSA verification algorithm: a curve, a hash, and a signature
/// encoding, which a [`PublicKey`] is bound to.
pub struct VerificationAlgorithm {
    ecdsa: Ecdsa,
}

impl fmt::Debug for VerificationAlgorithm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("VerificationAlgorithm")
            .field(&self.ecdsa)
            .finish()
    }
}

impl PartialEq for VerificationAlgorithm {
    fn eq(&self, other: &Self) -> bool {
        self.ecdsa == other.ecdsa
    }
}

impl Eq for VerificationAlgorithm {}

/// A [`VerificationAlgorithm`] as a literal: Aeneas types a constant a `const
/// fn` builds as one that may fail.
macro_rules! ecdsa_verification {
    ($curve:ident, $hash:ident, $encoding:ident) => {
        VerificationAlgorithm {
            ecdsa: Ecdsa {
                curve: CurveId::$curve,
                hash: HashId::$hash,
                encoding: EcdsaEncoding::$encoding,
            },
        }
    };
}

/// The OID naming `curve`.
fn curve_oid(curve: CurveId) -> asn1::ObjectId {
    match curve {
        CurveId::P256 => P256::oid(),
        CurveId::P384 => P384::oid(),
        CurveId::P521 => P521::oid(),
    }
}

/// An ECDSA public key, bound to the one algorithm it verifies signatures
/// with.
///
/// Its bytes are its X9.62 uncompressed point.
#[derive(Clone)]
pub struct PublicKey {
    key: EcdsaPublicKey,
    algorithm: low::ZeroableRef<VerificationAlgorithm>,
    point: EncodedPoint,
}

// SAFETY: an `EcdsaPublicKey`, a `ZeroableRef`, and bytes and a length.
zeroable!(unsafe impl Zeroable for PublicKey);

impl PublicKey {
    /// Parses an X9.62 point for `algorithm`, uncompressed, compressed, or
    /// hybrid, refusing a malformed key before any signature arrives.
    ///
    /// A compressed or hybrid point is decompressed: the key's bytes are
    /// always the uncompressed point. A hybrid point whose prefix disagrees
    /// with the parity of its y is refused.
    #[inline]
    pub fn new(algorithm: &'static VerificationAlgorithm, point: &[u8]) -> Result<Self, Error> {
        with_curve!(algorithm.ecdsa.curve, |C| Self::new_on::<C>(
            algorithm, point
        ))
    }

    fn new_on<C: EcdsaCurve>(
        algorithm: &'static VerificationAlgorithm,
        point: &[u8],
    ) -> Result<Self, Error> {
        let mut decompressed = [0; MAX_UNCOMPRESSED_PUBLIC_KEY_LEN];
        let point = match point.first() {
            Some(0x04) => point,
            Some(0x02 | 0x03) => C::decompress(point, &mut decompressed)?,
            Some(0x06 | 0x07) => sec1::hybrid(point, &mut decompressed)?,
            Some(_) => return Err(KeyFormatError::PointEncoding.into()),
            None => return Err(KeyFormatError::WrongLength.into()),
        };
        Self::from_uncompressed::<C>(algorithm, point)
    }

    fn from_uncompressed<C: EcdsaCurve>(
        algorithm: &'static VerificationAlgorithm,
        point: &[u8],
    ) -> Result<Self, Error> {
        Ok(Self {
            key: C::key(ecdsa::VerifyingKey::from_x962_uncompressed(point)?),
            algorithm: low::ZeroableRef::new(algorithm),
            point: EncodedPoint::copy_from(point)?,
        })
    }

    /// Parses a public key for `algorithm` from its `SubjectPublicKeyInfo`
    /// DER, refusing one that names another algorithm or curve.
    ///
    /// It names `id-ecPublicKey` and the algorithm's curve, and its point
    /// is read as [`Self::new`] reads one: it may be compressed (RFC 5480)
    /// or hybrid.
    pub fn from_spki(algorithm: &'static VerificationAlgorithm, der: &[u8]) -> Result<Self, Error> {
        let curve = curve_oid(algorithm.ecdsa.curve);
        Self::new(algorithm, spki::decode_ec_point(der, curve)?)
    }

    /// Encodes the public key as a `SubjectPublicKeyInfo`: `id-ecPublicKey`
    /// on its curve, with its uncompressed point.
    pub fn to_spki(&self) -> Spki {
        let curve = Some(asn1::Any::ObjectId(curve_oid(
            self.algorithm.get().ecdsa.curve,
        )));
        Spki::encoded(spki::encode(
            self.as_ref(),
            &asn1::oid::id_ecPublicKey,
            curve,
            &mut [0; MAX_CURVE_SPKI_LEN],
        ))
    }

    /// The algorithm this key verifies with.
    pub fn algorithm(&self) -> &'static VerificationAlgorithm {
        self.algorithm.get()
    }

    /// Verifies `signature` over `message`, refusing a malformed signature.
    ///
    /// ECDSA signatures are malleable: `(r, s)` and `(r, n - s)` both verify,
    /// so don't identify a message by its signature's bytes.
    #[inline]
    pub fn verify(&self, message: &[u8], signature: &[u8]) -> Result<(), Error> {
        let algorithm = self.algorithm().ecdsa;
        with_hash!(algorithm.hash, |H| on_key!(
            &self.key,
            |key| match algorithm.encoding {
                EcdsaEncoding::Asn1 => key.verify_asn1::<H>(message, signature),
                EcdsaEncoding::Fixed => key.verify::<H>(message, signature),
            }
        ))
    }

    /// Verifies `signature` over the message `digest` hashes.
    ///
    /// Returns [`Error::Unsupported`] if the digest's hash differs from the key's.
    #[inline]
    pub fn verify_digest(&self, digest: &Digest, signature: &[u8]) -> Result<(), Error> {
        let digest = self.check_digest(digest)?;
        on_key!(&self.key, |key| match self.algorithm().ecdsa.encoding {
            EcdsaEncoding::Asn1 => key.verify_asn1_digest(digest, signature),
            EcdsaEncoding::Fixed => key.verify_digest(digest, signature),
        })
    }

    fn check_digest<'a>(&self, digest: &'a Digest) -> Result<&'a [u8], Error> {
        match (self.algorithm.get().ecdsa.hash, digest.id()) {
            (HashId::Sha256, Id::Sha256)
            | (HashId::Sha384, Id::Sha384)
            | (HashId::Sha512, Id::Sha512) => Ok(digest.as_ref()),
            _ => Err(Error::Unsupported),
        }
    }
}

impl AsRef<[u8]> for PublicKey {
    fn as_ref(&self) -> &[u8] {
        self.point.as_ref()
    }
}

impl fmt::Debug for PublicKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PublicKey")
            .field("algorithm", &self.algorithm.get().ecdsa)
            .field("bytes", &self.as_ref())
            .finish()
    }
}

/// An ECDSA signature: DER for an `ASN1` algorithm, `r || s` for a `FIXED`
/// one.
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

/// An ECDSA private key as a big-endian scalar exactly the curve's length,
/// wiped on drop.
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

/// An ECDSA signing algorithm, which a [`KeyPair`] is bound to.
pub struct SigningAlgorithm {
    verification: &'static VerificationAlgorithm,
}

impl fmt::Debug for SigningAlgorithm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("SigningAlgorithm")
            .field(&self.verification.ecdsa)
            .finish()
    }
}

impl PartialEq for SigningAlgorithm {
    fn eq(&self, other: &Self) -> bool {
        self.verification == other.verification
    }
}

impl Eq for SigningAlgorithm {}

/// Where a [`KeyPair`]'s private key comes from.
enum EcdsaSource<'a> {
    Generate,
    Pkcs8(&'a [u8]),
    Sec1(&'a [u8]),
    Scalar {
        scalar: &'a [u8],
        public_key: &'a [u8],
    },
}

/// An ECDSA private key and its public key, bound to one signing algorithm.
pub struct KeyPair {
    key: EcdsaKey,
    algorithm: low::ZeroableRef<SigningAlgorithm>,
    public: PublicKey,
}

// `repr(u8)` puts `P256` at tag zero, and every key is plain words beside a
// `ZeroableRef`, so all-bits-zero is a valid value.
#[allow(
    clippy::large_enum_variant,
    reason = "a boxed key would allocate, and the wipe needs the key inline"
)]
#[repr(u8)]
enum EcdsaKey {
    P256(ecdsa::SigningKey<P256>),
    P384(ecdsa::SigningKey<P384>),
    P521(ecdsa::SigningKey<P521>),
}

macro_rules! on_ecdsa {
    ($key_pair:expr, |$pair:ident| $body:expr) => {
        match &$key_pair.key {
            EcdsaKey::P256($pair) => $body,
            EcdsaKey::P384($pair) => $body,
            EcdsaKey::P521($pair) => $body,
        }
    };
}

impl KeyPair {
    /// Generates a key pair for `algorithm` from the system random source.
    #[inline]
    pub fn generate(algorithm: &'static SigningAlgorithm) -> Result<Self, Error> {
        Self::load(algorithm, EcdsaSource::Generate)
    }

    /// Loads a PKCS#8 v1 `ECPrivateKey` on `algorithm`'s curve.
    #[inline]
    pub fn from_pkcs8(algorithm: &'static SigningAlgorithm, der: &[u8]) -> Result<Self, Error> {
        Self::load(algorithm, EcdsaSource::Pkcs8(der))
    }

    /// Loads a SEC1 (RFC 5915) `ECPrivateKey` on `algorithm`'s curve.
    ///
    /// This refuses PKCS#8, which [`Self::from_pkcs8`] takes: a caller always
    /// knows which of the two it holds.
    #[inline]
    pub fn from_sec1(algorithm: &'static SigningAlgorithm, der: &[u8]) -> Result<Self, Error> {
        Self::load(algorithm, EcdsaSource::Sec1(der))
    }

    /// Loads a fixed-length big-endian private scalar, refused unless
    /// `public_key`, an X9.62 uncompressed, compressed, or hybrid point, is
    /// its public key.
    ///
    /// This suits a JWK's `d` and `x`/`y`; prefer [`Self::from_pkcs8`] for
    /// stored keys.
    #[inline]
    pub fn from_scalar_and_public_key(
        algorithm: &'static SigningAlgorithm,
        scalar: &[u8],
        public_key: &[u8],
    ) -> Result<Self, Error> {
        let source = EcdsaSource::Scalar { scalar, public_key };
        Self::load(algorithm, source)
    }

    #[inline]
    fn load(algorithm: &'static SigningAlgorithm, source: EcdsaSource<'_>) -> Result<Self, Error> {
        with_curve!(
            algorithm.verification.ecdsa.curve,
            |C| Self::load_curve::<C>(algorithm, source)
        )
    }

    fn load_curve<C: EcdsaCurve>(
        algorithm: &'static SigningAlgorithm,
        source: EcdsaSource<'_>,
    ) -> Result<Self, Error> {
        let signing = match source {
            EcdsaSource::Generate => ecdsa::SigningKey::<C>::generate(),
            EcdsaSource::Pkcs8(der) => ecdsa::SigningKey::from_pkcs8_der(der),
            EcdsaSource::Sec1(der) => ecdsa::SigningKey::from_sec1_der(der),
            EcdsaSource::Scalar { scalar, public_key } => {
                ecdsa::SigningKey::from_private_key_and_public_key(scalar, public_key)
            }
        }?;
        // A loader that checked a given public key kept it, so only a key
        // without one costs a scalar multiplication here.
        let point = signing.public_key_uncompressed();
        let public = PublicKey {
            key: C::key(ecdsa::VerifyingKey::from_x962_uncompressed(point.as_ref())?),
            algorithm: low::ZeroableRef::new(algorithm.verification),
            point,
        };
        Ok(Self {
            key: C::pair(signing),
            algorithm: low::ZeroableRef::new(algorithm),
            public,
        })
    }

    /// The algorithm this key pair signs with.
    pub fn algorithm(&self) -> &'static SigningAlgorithm {
        self.algorithm.get()
    }

    /// Returns the public key, which verifies what this key pair signs.
    pub fn public_key(&self) -> &PublicKey {
        &self.public
    }

    /// Signs `message` with a fresh nonce.
    ///
    /// The nonce is RFC 6979's, with 16 random bytes mixed in, so signing one
    /// message twice gives two signatures, and signing fails if the random
    /// source does.
    #[inline]
    pub fn sign(&self, message: &[u8]) -> Result<Signature, Error> {
        let ecdsa = self.algorithm().verification.ecdsa;
        with_hash!(ecdsa.hash, |H| on_ecdsa!(self, |key| sign_with::<_, H>(
            key,
            ecdsa.encoding,
            message
        )))
    }

    /// Signs the message `digest` hashes, with a fresh nonce.
    ///
    /// Returns [`Error::Unsupported`] if the digest's hash differs from the key's.
    #[inline]
    pub fn sign_digest(&self, digest: &Digest) -> Result<Signature, Error> {
        let digest = self.public.check_digest(digest)?;
        let ecdsa = self.algorithm().verification.ecdsa;
        with_hash!(ecdsa.hash, |H| on_ecdsa!(self, |key| {
            match ecdsa.encoding {
                EcdsaEncoding::Asn1 => Ok(Signature(Buffer::from_slice(
                    key.sign_asn1_digest::<H>(digest, &mut [0; SIGNATURE_MAX_LEN])?,
                ))),
                EcdsaEncoding::Fixed => Ok(Signature(Buffer::from_slice(
                    key.sign_digest::<H>(digest, &mut [0; SIGNATURE_MAX_LEN])?,
                ))),
            }
        }))
    }

    /// Encodes the private key as PKCS#8.
    pub fn to_pkcs8(&self) -> Pkcs8 {
        let mut output = [0; MAX_CURVE_PKCS8_LEN];
        Pkcs8::encoded(on_ecdsa!(self, |pair| pair.to_pkcs8_der(&mut output)))
    }

    /// Encodes the private key as a big-endian scalar exactly the curve's
    /// length, as a JWK's `d` and SEC1's `privateKey` hold it.
    ///
    /// This is what [`Self::from_scalar_and_public_key`] loads; prefer
    /// [`Self::to_pkcs8`] for stored keys.
    pub fn to_scalar(&self) -> Scalar {
        let _entry = low::Entry::new_secret();
        let mut output = [0; MAX_SCALAR_LEN];
        Scalar(Buffer::encoded(
            on_ecdsa!(self, |pair| pair.to_scalar(&mut output))
        ))
    }

    /// Encodes the private key as a SEC1 (RFC 5915) `ECPrivateKey` naming
    /// its curve and holding its public key, as OpenSSL writes it.
    ///
    /// This is what [`Self::from_sec1`] loads; [`Self::to_pkcs8`] holds the
    /// same `ECPrivateKey` without its curve, which PKCS#8 names instead.
    pub fn to_sec1(&self) -> Sec1 {
        let _entry = low::Entry::new_secret();
        let mut output = [0; MAX_SCALAR_LEN];
        let scalar =
            on_ecdsa!(self, |pair| pair.to_scalar(&mut output)).expect("sized for the largest key");
        let curve = curve_oid(self.public.algorithm.get().ecdsa.curve);
        Sec1(Buffer::encoded(sec1::encode(
            scalar,
            self.public.as_ref(),
            Some(curve),
            &mut [0; sec1::MAX_LEN],
        )))
    }
}

fn sign_with<C: Curve, H: SignatureHash>(
    key: &ecdsa::SigningKey<C>,
    encoding: EcdsaEncoding,
    message: &[u8],
) -> Result<Signature, Error> {
    let mut output = [0; SIGNATURE_MAX_LEN];
    match encoding {
        EcdsaEncoding::Asn1 => Ok(Signature(Buffer::from_slice(
            key.sign_asn1::<H>(message, &mut output)?,
        ))),
        EcdsaEncoding::Fixed => Ok(Signature(Buffer::from_slice(
            key.sign::<H>(message, &mut output)?,
        ))),
    }
}

impl fmt::Debug for KeyPair {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("KeyPair")
            .field("algorithm", &self.public.algorithm.get().ecdsa)
            .field("public_key", &self.public.as_ref())
            .finish_non_exhaustive()
    }
}

// SAFETY: every field is plain words, a `ZeroableRef`, or a `repr(u8)` enum
// with a variant at zero.
zeroable!(unsafe impl Zeroable for KeyPair);

impl Drop for KeyPair {
    fn drop(&mut self) {
        // Wipes the scalar, which the curve's key leaves to its owner. Wiping
        // the rest, which is not secret, lets `tests/zeroing.rs` check every byte.
        low::zeroise_value(self);
    }
}

/// Algorithms a key pair signs with.
pub(crate) mod sign {
    use super::*;

    /// ECDSA on P-256 with SHA-256, ASN.1 signatures.
    pub const P256_SHA256_ASN1: SigningAlgorithm = SigningAlgorithm {
        verification: &verify::P256_SHA256_ASN1,
    };

    /// ECDSA on P-256 with SHA-384, ASN.1 signatures.
    pub const P256_SHA384_ASN1: SigningAlgorithm = SigningAlgorithm {
        verification: &verify::P256_SHA384_ASN1,
    };

    /// ECDSA on P-256 with SHA-512, ASN.1 signatures.
    pub const P256_SHA512_ASN1: SigningAlgorithm = SigningAlgorithm {
        verification: &verify::P256_SHA512_ASN1,
    };

    /// ECDSA on P-384 with SHA-256, ASN.1 signatures.
    pub const P384_SHA256_ASN1: SigningAlgorithm = SigningAlgorithm {
        verification: &verify::P384_SHA256_ASN1,
    };

    /// ECDSA on P-384 with SHA-384, ASN.1 signatures.
    pub const P384_SHA384_ASN1: SigningAlgorithm = SigningAlgorithm {
        verification: &verify::P384_SHA384_ASN1,
    };

    /// ECDSA on P-384 with SHA-512, ASN.1 signatures.
    pub const P384_SHA512_ASN1: SigningAlgorithm = SigningAlgorithm {
        verification: &verify::P384_SHA512_ASN1,
    };

    /// ECDSA on P-521 with SHA-256, ASN.1 signatures.
    pub const P521_SHA256_ASN1: SigningAlgorithm = SigningAlgorithm {
        verification: &verify::P521_SHA256_ASN1,
    };

    /// ECDSA on P-521 with SHA-384, ASN.1 signatures.
    pub const P521_SHA384_ASN1: SigningAlgorithm = SigningAlgorithm {
        verification: &verify::P521_SHA384_ASN1,
    };

    /// ECDSA on P-521 with SHA-512, ASN.1 signatures.
    pub const P521_SHA512_ASN1: SigningAlgorithm = SigningAlgorithm {
        verification: &verify::P521_SHA512_ASN1,
    };

    /// ECDSA on P-256 with SHA-256, fixed-length `r || s` signatures (JWS's ES256).
    pub const P256_SHA256_FIXED: SigningAlgorithm = SigningAlgorithm {
        verification: &verify::P256_SHA256_FIXED,
    };

    /// ECDSA on P-256 with SHA-384, fixed-length `r || s` signatures.
    pub const P256_SHA384_FIXED: SigningAlgorithm = SigningAlgorithm {
        verification: &verify::P256_SHA384_FIXED,
    };

    /// ECDSA on P-256 with SHA-512, fixed-length `r || s` signatures.
    pub const P256_SHA512_FIXED: SigningAlgorithm = SigningAlgorithm {
        verification: &verify::P256_SHA512_FIXED,
    };

    /// ECDSA on P-384 with SHA-256, fixed-length `r || s` signatures.
    pub const P384_SHA256_FIXED: SigningAlgorithm = SigningAlgorithm {
        verification: &verify::P384_SHA256_FIXED,
    };

    /// ECDSA on P-384 with SHA-384, fixed-length `r || s` signatures (JWS's ES384).
    pub const P384_SHA384_FIXED: SigningAlgorithm = SigningAlgorithm {
        verification: &verify::P384_SHA384_FIXED,
    };

    /// ECDSA on P-384 with SHA-512, fixed-length `r || s` signatures.
    pub const P384_SHA512_FIXED: SigningAlgorithm = SigningAlgorithm {
        verification: &verify::P384_SHA512_FIXED,
    };

    /// ECDSA on P-521 with SHA-256, fixed-length `r || s` signatures.
    pub const P521_SHA256_FIXED: SigningAlgorithm = SigningAlgorithm {
        verification: &verify::P521_SHA256_FIXED,
    };

    /// ECDSA on P-521 with SHA-384, fixed-length `r || s` signatures.
    pub const P521_SHA384_FIXED: SigningAlgorithm = SigningAlgorithm {
        verification: &verify::P521_SHA384_FIXED,
    };

    /// ECDSA on P-521 with SHA-512, fixed-length `r || s` signatures (JWS's ES512).
    pub const P521_SHA512_FIXED: SigningAlgorithm = SigningAlgorithm {
        verification: &verify::P521_SHA512_FIXED,
    };
}

/// Algorithms a public key verifies with.
pub(crate) mod verify {
    use super::*;

    /// ECDSA on P-256 with SHA-256, ASN.1 signatures.
    pub const P256_SHA256_ASN1: VerificationAlgorithm = ecdsa_verification!(P256, Sha256, Asn1);

    /// ECDSA on P-256 with SHA-384, ASN.1 signatures.
    pub const P256_SHA384_ASN1: VerificationAlgorithm = ecdsa_verification!(P256, Sha384, Asn1);

    /// ECDSA on P-256 with SHA-512, ASN.1 signatures.
    pub const P256_SHA512_ASN1: VerificationAlgorithm = ecdsa_verification!(P256, Sha512, Asn1);

    /// ECDSA on P-384 with SHA-256, ASN.1 signatures.
    pub const P384_SHA256_ASN1: VerificationAlgorithm = ecdsa_verification!(P384, Sha256, Asn1);

    /// ECDSA on P-384 with SHA-384, ASN.1 signatures.
    pub const P384_SHA384_ASN1: VerificationAlgorithm = ecdsa_verification!(P384, Sha384, Asn1);

    /// ECDSA on P-384 with SHA-512, ASN.1 signatures.
    pub const P384_SHA512_ASN1: VerificationAlgorithm = ecdsa_verification!(P384, Sha512, Asn1);

    /// ECDSA on P-521 with SHA-256, ASN.1 signatures.
    pub const P521_SHA256_ASN1: VerificationAlgorithm = ecdsa_verification!(P521, Sha256, Asn1);

    /// ECDSA on P-521 with SHA-384, ASN.1 signatures.
    pub const P521_SHA384_ASN1: VerificationAlgorithm = ecdsa_verification!(P521, Sha384, Asn1);

    /// ECDSA on P-521 with SHA-512, ASN.1 signatures.
    pub const P521_SHA512_ASN1: VerificationAlgorithm = ecdsa_verification!(P521, Sha512, Asn1);

    /// ECDSA on P-256 with SHA-256, fixed-length `r || s` signatures (JWS's ES256).
    pub const P256_SHA256_FIXED: VerificationAlgorithm = ecdsa_verification!(P256, Sha256, Fixed);

    /// ECDSA on P-256 with SHA-384, fixed-length `r || s` signatures.
    pub const P256_SHA384_FIXED: VerificationAlgorithm = ecdsa_verification!(P256, Sha384, Fixed);

    /// ECDSA on P-256 with SHA-512, fixed-length `r || s` signatures.
    pub const P256_SHA512_FIXED: VerificationAlgorithm = ecdsa_verification!(P256, Sha512, Fixed);

    /// ECDSA on P-384 with SHA-256, fixed-length `r || s` signatures.
    pub const P384_SHA256_FIXED: VerificationAlgorithm = ecdsa_verification!(P384, Sha256, Fixed);

    /// ECDSA on P-384 with SHA-384, fixed-length `r || s` signatures (JWS's ES384).
    pub const P384_SHA384_FIXED: VerificationAlgorithm = ecdsa_verification!(P384, Sha384, Fixed);

    /// ECDSA on P-384 with SHA-512, fixed-length `r || s` signatures.
    pub const P384_SHA512_FIXED: VerificationAlgorithm = ecdsa_verification!(P384, Sha512, Fixed);

    /// ECDSA on P-521 with SHA-256, fixed-length `r || s` signatures.
    pub const P521_SHA256_FIXED: VerificationAlgorithm = ecdsa_verification!(P521, Sha256, Fixed);

    /// ECDSA on P-521 with SHA-384, fixed-length `r || s` signatures.
    pub const P521_SHA384_FIXED: VerificationAlgorithm = ecdsa_verification!(P521, Sha384, Fixed);

    /// ECDSA on P-521 with SHA-512, fixed-length `r || s` signatures (JWS's ES512).
    pub const P521_SHA512_FIXED: VerificationAlgorithm = ecdsa_verification!(P521, Sha512, Fixed);
}

#[cfg(test)]
impl SigningAlgorithm {
    /// The length of the curve's scalar.
    pub(crate) fn scalar_len(&self) -> usize {
        match self.verification.ecdsa.curve {
            CurveId::P256 => 32,
            CurveId::P384 => 48,
            CurveId::P521 => 66,
        }
    }

    /// The OID of the curve.
    pub(crate) fn curve_oid(&self) -> asn1::ObjectId {
        curve_oid(self.verification.ecdsa.curve)
    }
}
