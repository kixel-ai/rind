//! A key agreement key, held in rind.

use alloc::boxed::Box;
use alloc::vec::Vec;

use rind::agreement::{EcdhP256, EcdhP384, EcdhP521, X25519};

use super::{Algorithm, AlgorithmId};
use crate::error::{KeyRejected, Unspecified, unspecified};
use crate::refused;
use crate::spki::Spki;
use crate::wipe::Wiped;

/// `$make`, which a typed key infers its curve from, as `Self`'s variant for
/// the algorithm `$alg`.
macro_rules! for_algorithm {
    ($alg:expr, $make:expr) => {
        match $alg.id {
            AlgorithmId::EcdhP256 => $make.map(Self::P256),
            AlgorithmId::EcdhP384 => $make.map(Self::P384),
            AlgorithmId::EcdhP521 => $make.map(Self::P521),
            AlgorithmId::X25519 => $make.map(Self::X25519),
        }
    };
}

/// Runs `$body` with `$key` bound to the typed key `$engine` holds.
macro_rules! with_key {
    ($engine:expr, |$key:ident| $body:expr) => {
        match $engine {
            Self::P256($key) => $body,
            Self::P384($key) => $body,
            Self::P521($key) => $body,
            Self::X25519($key) => $body,
        }
    };
}

/// A private key, wiped on drop.
///
/// Boxed, since moving an enum copies the bytes a shorter variant leaves
/// unused, which may hold a stale copy of a private key from the stack and
/// which no key's own wipe reaches.
pub(super) enum PrivateEngine {
    P256(Box<rind::agreement::PrivateKey<EcdhP256>>),
    P384(Box<rind::agreement::PrivateKey<EcdhP384>>),
    P521(Box<rind::agreement::PrivateKey<EcdhP521>>),
    X25519(Box<rind::agreement::PrivateKey<X25519>>),
}

impl PrivateEngine {
    pub(super) fn generate(alg: &Algorithm) -> Result<Self, Unspecified> {
        for_algorithm!(alg, rind::agreement::PrivateKey::generate().map(Box::new))
            .map_err(unspecified)
    }

    /// Loads a NIST curve's PKCS#8 or SEC1, refusing X25519.
    pub(super) fn from_der(alg: &Algorithm, der: &[u8]) -> Result<Self, KeyRejected> {
        fn load<A: rind::agreement::NistCurve>(
            der: &[u8],
        ) -> Result<Box<rind::agreement::PrivateKey<A>>, rind::Error> {
            rind::agreement::PrivateKey::from_pkcs8(der)
                .or_else(|_| rind::agreement::PrivateKey::from_sec1(der))
                .map(Box::new)
        }

        let Spki::Curve(curve) = alg.spki() else {
            return Err(KeyRejected::invalid_encoding());
        };
        match alg.id {
            AlgorithmId::EcdhP256 => load(der).map(Self::P256),
            AlgorithmId::EcdhP384 => load(der).map(Self::P384),
            AlgorithmId::EcdhP521 => load(der).map(Self::P521),
            AlgorithmId::X25519 => return Err(KeyRejected::invalid_encoding()),
        }
        .map_err(|error| refused::ec_private(curve, der).because(error))
    }

    pub(super) fn from_scalar(alg: &Algorithm, scalar: &[u8]) -> Result<Self, KeyRejected> {
        for_algorithm!(
            alg,
            rind::agreement::PrivateKey::from_scalar(scalar).map(Box::new)
        )
        .map_err(|error| KeyRejected::invalid_encoding().because(error))
    }

    pub(super) fn public_key(&self) -> PublicEngine {
        match self {
            Self::P256(key) => PublicEngine::P256(Box::new(key.public_key().clone())),
            Self::P384(key) => PublicEngine::P384(Box::new(key.public_key().clone())),
            Self::P521(key) => PublicEngine::P521(Box::new(key.public_key().clone())),
            Self::X25519(key) => PublicEngine::X25519(Box::new(key.public_key().clone())),
        }
    }

    /// Agrees with the peer's public key and returns `kdf` of the secret, or
    /// `None` if the agreement fails or the peer's key is on another curve.
    pub(super) fn agree<R>(&self, peer: &PublicEngine, kdf: impl FnOnce(&[u8]) -> R) -> Option<R> {
        match (self, peer) {
            (Self::P256(key), PublicEngine::P256(peer)) => {
                key.agree(peer).ok().map(|secret| kdf(secret.as_ref()))
            }
            (Self::P384(key), PublicEngine::P384(peer)) => {
                key.agree(peer).ok().map(|secret| kdf(secret.as_ref()))
            }
            (Self::P521(key), PublicEngine::P521(peer)) => {
                key.agree(peer).ok().map(|secret| kdf(secret.as_ref()))
            }
            (Self::X25519(key), PublicEngine::X25519(peer)) => {
                key.agree(peer).ok().map(|secret| kdf(secret.as_ref()))
            }
            _ => None,
        }
    }

    pub(super) fn to_pkcs8(&self) -> Vec<u8> {
        with_key!(self, |key| key.to_pkcs8().as_ref().to_vec())
    }

    pub(super) fn to_scalar(&self) -> Vec<u8> {
        with_key!(self, |key| key.to_scalar().as_ref().to_vec())
    }

    /// The key as a SEC1 `ECPrivateKey`, through the ECDSA key pair on its
    /// curve; refused for X25519.
    pub(super) fn to_sec1(&self) -> Result<Vec<u8>, Unspecified> {
        use rind::ecdsa::sign;
        let algorithm = match self {
            Self::P256(_) => &sign::P256_SHA256_ASN1,
            Self::P384(_) => &sign::P384_SHA384_ASN1,
            Self::P521(_) => &sign::P521_SHA512_ASN1,
            Self::X25519(_) => return Err(Unspecified),
        };
        let pkcs8 = Wiped::new(self.to_pkcs8());
        let pair = rind::ecdsa::KeyPair::from_pkcs8(algorithm, &pkcs8).map_err(unspecified)?;
        Ok(pair.to_sec1().as_ref().to_vec())
    }
}

/// A public key, boxed as [`PrivateEngine`]'s is.
#[derive(Clone)]
pub(super) enum PublicEngine {
    P256(Box<rind::agreement::PublicKey<EcdhP256>>),
    P384(Box<rind::agreement::PublicKey<EcdhP384>>),
    P521(Box<rind::agreement::PublicKey<EcdhP521>>),
    X25519(Box<rind::agreement::PublicKey<X25519>>),
}

impl PublicEngine {
    pub(super) fn new(alg: &Algorithm, bytes: &[u8]) -> Option<Self> {
        for_algorithm!(alg, rind::agreement::PublicKey::new(bytes).map(Box::new)).ok()
    }

    pub(super) fn to_spki(&self) -> Vec<u8> {
        with_key!(self, |key| key.to_spki().as_ref().to_vec())
    }
}

impl AsRef<[u8]> for PublicEngine {
    fn as_ref(&self) -> &[u8] {
        with_key!(self, |key| (**key).as_ref())
    }
}

impl core::fmt::Debug for PublicEngine {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        with_key!(self, |key| core::fmt::Debug::fmt(key, f))
    }
}
