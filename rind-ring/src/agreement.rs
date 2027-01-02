//! Ephemeral key agreement: X25519, and ECDH on P-256 and P-384.

use core::fmt;

use crate::{error, rand};

/// A key agreement algorithm, chosen by one of this module's statics.
pub struct Algorithm {
    curve: CurveId,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CurveId {
    Curve25519,
    P256,
    P384,
}

impl fmt::Debug for Algorithm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Algorithm")
            .field("curve", &self.curve)
            .finish()
    }
}

impl PartialEq for Algorithm {
    fn eq(&self, other: &Self) -> bool {
        self.curve == other.curve
    }
}

impl Eq for Algorithm {}

/// X25519 (RFC 7748).
pub static X25519: Algorithm = Algorithm {
    curve: CurveId::Curve25519,
};

/// ECDH on P-256, with uncompressed public keys.
pub static ECDH_P256: Algorithm = Algorithm {
    curve: CurveId::P256,
};

/// ECDH on P-384, with uncompressed public keys.
pub static ECDH_P384: Algorithm = Algorithm {
    curve: CurveId::P384,
};

/// One type of [`rind::agreement`], `$key`, for each [`CurveId`].
///
/// Moving an enum copies the bytes a shorter variant leaves unused, which may
/// hold a stale copy of a private key from the stack and which no key's own
/// wipe reaches. So zeros fill each variant to P-384's size.
macro_rules! per_curve {
    ($(#[$meta:meta])* enum $name:ident of $key:ident) => {
        $(#[$meta])*
        #[expect(
            dead_code,
            reason = "nothing reads the zeros, but moving the enum copies them"
        )]
        enum $name {
            Curve25519(
                rind::agreement::$key<rind::agreement::X25519>,
                [u8; size_of::<rind::agreement::$key<rind::agreement::EcdhP384>>()
                    .saturating_sub(size_of::<rind::agreement::$key<rind::agreement::X25519>>())],
            ),
            P256(
                rind::agreement::$key<rind::agreement::EcdhP256>,
                [u8; size_of::<rind::agreement::$key<rind::agreement::EcdhP384>>()
                    .saturating_sub(size_of::<rind::agreement::$key<rind::agreement::EcdhP256>>())],
            ),
            P384(rind::agreement::$key<rind::agreement::EcdhP384>),
        }

        // Only the tag's word lies outside the keys and the zeros.
        const _: () = assert!(
            size_of::<$name>()
                <= size_of::<rind::agreement::$key<rind::agreement::EcdhP384>>()
                    + align_of::<$name>()
        );
    };
}

per_curve! {
    /// A private key, wiped on drop.
    enum Private of PrivateKey
}

per_curve! {
    #[derive(Clone)]
    enum Public of PublicKey
}

impl Private {
    fn generate(curve: CurveId) -> Result<Self, rind::Error> {
        use rind::agreement::PrivateKey;

        Ok(match curve {
            CurveId::Curve25519 => Self::Curve25519(PrivateKey::generate()?, [0; _]),
            CurveId::P256 => Self::P256(PrivateKey::generate()?, [0; _]),
            CurveId::P384 => Self::P384(PrivateKey::generate()?),
        })
    }

    fn public_key(&self) -> Public {
        match self {
            Self::Curve25519(key, _) => Public::Curve25519(key.public_key().clone(), [0; _]),
            Self::P256(key, _) => Public::P256(key.public_key().clone(), [0; _]),
            Self::P384(key) => Public::P384(key.public_key().clone()),
        }
    }

    /// Agrees with the peer's encoded key and returns `kdf` of the secret.
    fn agree<R>(&self, peer: &[u8], kdf: impl FnOnce(&[u8]) -> R) -> Result<R, error::Unspecified> {
        use rind::agreement::{Algorithm, PrivateKey, PublicKey};

        fn agree<A: Algorithm, R>(
            key: &PrivateKey<A>,
            peer: &[u8],
            kdf: impl FnOnce(&[u8]) -> R,
        ) -> Result<R, error::Unspecified> {
            let secret = PublicKey::new(peer).and_then(|peer| key.agree(&peer));
            Ok(kdf(secret.map_err(|_| error::Unspecified)?.as_ref()))
        }

        // ring takes only an uncompressed point, where rind also parses
        // compressed and hybrid ones.
        let uncompressed = peer.first() == Some(&4);
        match self {
            Self::Curve25519(key, _) => agree(key, peer, kdf),
            Self::P256(key, _) if uncompressed => agree(key, peer, kdf),
            Self::P384(key) if uncompressed => agree(key, peer, kdf),
            Self::P256(..) | Self::P384(_) => Err(error::Unspecified),
        }
    }
}

impl AsRef<[u8]> for Public {
    fn as_ref(&self) -> &[u8] {
        match self {
            Self::Curve25519(key, _) => key.as_ref(),
            Self::P256(key, _) => key.as_ref(),
            Self::P384(key) => key.as_ref(),
        }
    }
}

/// A private key used for one key agreement; wiped on drop.
pub struct EphemeralPrivateKey {
    key: Private,
    algorithm: &'static Algorithm,
}

impl EphemeralPrivateKey {
    /// Generates a private key for `alg` from the system random source.
    ///
    /// rind draws from that source itself, which `rng`, the only
    /// [`rand::SecureRandom`], also is.
    pub fn generate(
        alg: &'static Algorithm,
        rng: &dyn rand::SecureRandom,
    ) -> Result<Self, error::Unspecified> {
        let _ = rng;
        Ok(Self {
            key: Private::generate(alg.curve).map_err(|_| error::Unspecified)?,
            algorithm: alg,
        })
    }

    /// Returns the public key to send to the peer.
    pub fn compute_public_key(&self) -> Result<PublicKey, error::Unspecified> {
        Ok(PublicKey {
            bytes: self.key.public_key(),
            algorithm: self.algorithm,
        })
    }

    /// The algorithm this key was made for.
    pub fn algorithm(&self) -> &'static Algorithm {
        self.algorithm
    }
}

impl fmt::Debug for EphemeralPrivateKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("EphemeralPrivateKey")
            .field("algorithm", self.algorithm)
            .finish()
    }
}

/// Our public key: 32 bytes for X25519, or an uncompressed point.
#[derive(Clone)]
pub struct PublicKey {
    bytes: Public,
    algorithm: &'static Algorithm,
}

impl PublicKey {
    /// The algorithm this key was made for.
    pub fn algorithm(&self) -> &'static Algorithm {
        self.algorithm
    }
}

impl AsRef<[u8]> for PublicKey {
    fn as_ref(&self) -> &[u8] {
        self.bytes.as_ref()
    }
}

impl fmt::Debug for PublicKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PublicKey")
            .field("algorithm", self.algorithm)
            .field("bytes", &crate::Hex(self.as_ref()))
            .finish()
    }
}

/// A peer's encoded public key, parsed only when [`agree_ephemeral`] uses it.
#[derive(Clone, Copy)]
pub struct UnparsedPublicKey<B> {
    algorithm: &'static Algorithm,
    bytes: B,
}

impl<B> UnparsedPublicKey<B> {
    /// Wraps the peer's encoded key for `algorithm`.
    pub fn new(algorithm: &'static Algorithm, bytes: B) -> Self {
        Self { algorithm, bytes }
    }

    /// The algorithm the key is for.
    pub fn algorithm(&self) -> &'static Algorithm {
        self.algorithm
    }

    /// The encoded key.
    pub fn bytes(&self) -> &B {
        &self.bytes
    }
}

impl<B: AsRef<[u8]>> AsRef<[u8]> for UnparsedPublicKey<B> {
    fn as_ref(&self) -> &[u8] {
        self.bytes.as_ref()
    }
}

impl<B: AsRef<[u8]> + fmt::Debug> fmt::Debug for UnparsedPublicKey<B> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UnparsedPublicKey")
            .field("algorithm", self.algorithm)
            .field("bytes", &crate::Hex(self.bytes.as_ref()))
            .finish()
    }
}

/// Agrees on a secret with the peer's public key, consuming `my_private_key`, and returns `kdf` of it.
///
/// Fails if the peer's key is for another algorithm, malformed, or off the
/// curve, or if X25519 agrees on all zeros.
pub fn agree_ephemeral<B: AsRef<[u8]>, R>(
    my_private_key: EphemeralPrivateKey,
    peer_public_key: &UnparsedPublicKey<B>,
    kdf: impl FnOnce(&[u8]) -> R,
) -> Result<R, error::Unspecified> {
    if peer_public_key.algorithm != my_private_key.algorithm {
        return Err(error::Unspecified);
    }
    my_private_key.key.agree(peer_public_key.as_ref(), kdf)
}
