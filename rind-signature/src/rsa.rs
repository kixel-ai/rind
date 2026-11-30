//! RSA as `signature` 2's `Signer` and `Verifier`, under `rsa`'s module paths
//! (`rsa::pkcs1v15`, `rsa::pss`) with its key and signature types.
//!
//! Both schemes sign and verify through `Signer` and `Verifier`. PSS signing is
//! `Signer`, which draws on the system's random number generator in `rsa` as in
//! rind, and not `RandomizedSigner`, whose caller-chosen generator rind cannot
//! use. rind refuses a modulus under 2048 bits, which `rsa`
//! accepts.

use alloc::sync::Arc;
use alloc::vec::Vec;
use core::marker::PhantomData;

use ::rsa::pkcs1::EncodeRsaPublicKey;
use ::rsa::traits::{PrivateKeyParts, PublicKeyParts};
use ::signature::{Error, Keypair, Signer, Verifier};
use rind_digest::sha2::{Sha256, Sha384, Sha512};
use zeroize::{Zeroize, Zeroizing};

mod sealed {
    pub trait Sealed {}
}

/// A hash rind signs RSA with: [`Sha256`], [`Sha384`], and [`Sha512`].
pub trait Hash: sealed::Sealed {
    #[doc(hidden)]
    fn sign() -> &'static rind::rsa::SigningAlgorithm;
    #[doc(hidden)]
    fn sign_pss(salt: rind::rsa::PssSaltLength) -> rind::rsa::SigningAlgorithm;
    #[doc(hidden)]
    fn verify() -> &'static rind::rsa::VerificationAlgorithm;
    #[doc(hidden)]
    fn pss(salt: rind::rsa::PssSaltLength) -> rind::rsa::VerificationAlgorithm;
    #[doc(hidden)]
    fn pss_any_salt() -> &'static rind::rsa::VerificationAlgorithm;
    /// The hash's length, PSS's default salt length.
    #[doc(hidden)]
    const LEN: u16;
}

macro_rules! hash {
    ($($hash:ident: $pkcs1:ident, $pss:ident, $any:ident, $len:literal;)*) => {$(
        impl sealed::Sealed for $hash {}
        impl Hash for $hash {
            const LEN: u16 = $len;
            fn sign() -> &'static rind::rsa::SigningAlgorithm {
                &rind::rsa::sign::$pkcs1
            }
            fn sign_pss(salt: rind::rsa::PssSaltLength) -> rind::rsa::SigningAlgorithm {
                rind::rsa::SigningAlgorithm::$pss(salt)
            }
            fn verify() -> &'static rind::rsa::VerificationAlgorithm {
                &rind::rsa::verify::$pkcs1
            }
            fn pss(salt: rind::rsa::PssSaltLength) -> rind::rsa::VerificationAlgorithm {
                rind::rsa::VerificationAlgorithm::$pss(salt)
            }
            fn pss_any_salt() -> &'static rind::rsa::VerificationAlgorithm {
                &rind::rsa::verify::$any
            }
        }
    )*};
}

hash! {
    Sha256: PKCS1_SHA256, pss_sha256, PSS_SHA256_ANY_SALT, 32;
    Sha384: PKCS1_SHA384, pss_sha384, PSS_SHA384_ANY_SALT, 48;
    Sha512: PKCS1_SHA512, pss_sha512, PSS_SHA512_ANY_SALT, 64;
}

/// `signature`'s bytes, refused if it is the one `rsa` 0.9 cannot encode: the
/// signature made of an empty slice, whose `to_bytes` panics, as do its
/// own verifiers on it, where a malformed signature here is an error.
fn signature_bytes<S>(signature: &S) -> Result<S::Repr, Error>
where
    S: ::signature::SignatureEncoding + PartialEq + for<'a> TryFrom<&'a [u8]>,
{
    let none: &[u8] = &[];
    let empty = S::try_from(none).map_err(|_| Error::new())?;
    if *signature == empty {
        return Err(Error::new());
    }
    Ok(signature.to_bytes())
}

/// The key as rind holds it, parsed from its PKCS#1 `RSAPublicKey` DER. rind
/// verifies only under a modulus of 2048 to 8192 bits, which `rsa` does not
/// require, so this can fail where `rsa`'s own `VerifyingKey::new` cannot.
/// rind's parser takes a modulus from 1017 bits for legacy algorithms, so the
/// 2048-bit floor is checked here, rather than on every verification.
fn public_key_der(key: &::rsa::RsaPublicKey) -> Result<rind::rsa::PublicKey, Error> {
    if key.n().bits() < 2048 {
        return Err(Error::new());
    }
    let der = key.to_pkcs1_der().map_err(|_| Error::new())?;
    rind::rsa::PublicKey::new(der.as_bytes()).map_err(|_| Error::new())
}

/// `x` big-endian in a wiped buffer of `width` bytes, left-padded with zeros,
/// refused if it does not fit.
fn fixed(x: &::rsa::BigUint, width: usize) -> Result<Zeroizing<Vec<u8>>, Error> {
    let bytes = Zeroizing::new(x.to_bytes_be());
    let start = width.checked_sub(bytes.len()).ok_or_else(Error::new)?;
    let mut out = Zeroizing::new(alloc::vec![0u8; width]);
    out.get_mut(start..)
        .ok_or_else(Error::new)?
        .copy_from_slice(&bytes);
    Ok(out)
}

/// rind's key pair for `key`, loaded from its integers rather than DER.
///
/// `rsa` 0.9 holds each private integer as a `num-bigint-dig` `BigUint`, whose
/// arithmetic is variable time and whose digits carry no more than the
/// integer's own length, so the key is no better protected here than it is
/// inside `rsa`; the import adds no leak of its own beyond that. Each integer
/// is written big-endian into a buffer of the width its role fixes by the
/// public modulus, a half for the primes and CRT values, so that rind reads
/// them at one width, and every buffer and copy holding a private integer is
/// wiped on drop. The CRT values are the ones `rsa` precomputed when it built
/// the key.
///
/// A key whose precomputed values were cleared with
/// `rsa::RsaPrivateKey::clear_precomputed` is refused: call `precompute` first.
/// So is a modulus under 2048 bits, which rind's key pair would load but the
/// verifying key it hands out would refuse.
fn key_pair(key: &::rsa::RsaPrivateKey) -> Result<rind::rsa::KeyPair, Error> {
    if key.n().bits() < 2048 {
        return Err(Error::new());
    }
    let [p, q] = key.primes() else {
        return Err(Error::new());
    };
    let (Some(dp), Some(dq), Some(qinv)) = (key.dp(), key.dq(), key.qinv()) else {
        return Err(Error::new());
    };
    // Public, so trimmed of leading zeros, as rind requires, and left unwiped.
    let (n, e) = (key.n().to_bytes_be(), key.e().to_bytes_be());
    let (full, half) = (n.len(), n.len().div_ceil(2));
    let mut qi = qinv.to_biguint().ok_or_else(Error::new)?;
    let qi_bytes = fixed(&qi, half);
    qi.zeroize();
    let (d, p, q, dp, dq, qi) = (
        fixed(key.d(), full)?,
        fixed(p, half)?,
        fixed(q, half)?,
        fixed(dp, half)?,
        fixed(dq, half)?,
        qi_bytes?,
    );
    let components = rind::rsa::KeyPairComponents::<&[u8]> {
        public_key: rind::rsa::PublicKeyComponents { n: &n, e: &e },
        d: &d,
        p: &p,
        q: &q,
        dp: &dp,
        dq: &dq,
        qi: &qi,
    };
    rind::rsa::KeyPair::from_components(&components).map_err(|_| Error::new())
}

/// RSASSA-PKCS1-v1_5, as `rsa::pkcs1v15`.
pub mod pkcs1v15 {
    pub use ::rsa::pkcs1v15::Signature;

    use super::*;

    /// A public key that verifies PKCS#1 v1.5 signatures over `D`.
    pub struct VerifyingKey<D: Hash> {
        key: rind::rsa::PublicKey,
        hash: PhantomData<D>,
    }

    impl<D: Hash> Clone for VerifyingKey<D> {
        fn clone(&self) -> Self {
            Self {
                key: self.key.clone(),
                hash: PhantomData,
            }
        }
    }

    impl<D: Hash> VerifyingKey<D> {
        /// A verifying key for `key`, refused if rind does not take it.
        pub fn try_new(key: ::rsa::RsaPublicKey) -> Result<Self, Error> {
            Ok(Self {
                key: public_key_der(&key)?,
                hash: PhantomData,
            })
        }
    }

    impl<D: Hash> TryFrom<::rsa::RsaPublicKey> for VerifyingKey<D> {
        type Error = Error;

        fn try_from(key: ::rsa::RsaPublicKey) -> Result<Self, Error> {
            Self::try_new(key)
        }
    }

    impl<D: Hash> core::fmt::Debug for VerifyingKey<D> {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            f.write_str("VerifyingKey { .. }")
        }
    }

    impl<D: Hash> Verifier<Signature> for VerifyingKey<D> {
        fn verify(&self, msg: &[u8], signature: &Signature) -> Result<(), Error> {
            self.key
                .verify(D::verify(), msg, &signature_bytes(signature)?)
                .map_err(|_| Error::new())
        }
    }

    /// A private key that signs PKCS#1 v1.5 over `D`: rind's key pair, shared
    /// with the key's clones, which wipes its whole value, public key
    /// included, when the last of them drops. It holds no other copy of the
    /// key, and `rsa`'s key is read into rind as wiped buffers.
    #[repr(transparent)]
    pub struct SigningKey<D: Hash> {
        pair: Arc<rind::rsa::KeyPair>,
        hash: PhantomData<D>,
    }

    impl<D: Hash> SigningKey<D> {
        /// A signing key for `key`, which rind refuses if its modulus is under
        /// 2048 bits or it is otherwise not one it signs with.
        pub fn try_new(key: ::rsa::RsaPrivateKey) -> Result<Self, Error> {
            Ok(Self {
                pair: Arc::new(key_pair(&key)?),
                hash: PhantomData,
            })
        }

        /// The public key.
        pub fn verifying_key(&self) -> VerifyingKey<D> {
            VerifyingKey {
                key: self.pair.public_key().clone(),
                hash: PhantomData,
            }
        }
    }

    impl<D: Hash> TryFrom<::rsa::RsaPrivateKey> for SigningKey<D> {
        type Error = Error;

        fn try_from(key: ::rsa::RsaPrivateKey) -> Result<Self, Error> {
            Self::try_new(key)
        }
    }

    impl<D: Hash> Keypair for SigningKey<D> {
        type VerifyingKey = VerifyingKey<D>;

        fn verifying_key(&self) -> VerifyingKey<D> {
            SigningKey::verifying_key(self)
        }
    }

    // Clones share rind's key pair, which is not `Clone`: copying it out would
    // run its encoder over the private integers, which is not constant time.
    impl<D: Hash> Clone for SigningKey<D> {
        fn clone(&self) -> Self {
            Self {
                pair: Arc::clone(&self.pair),
                hash: PhantomData,
            }
        }
    }

    impl<D: Hash> core::fmt::Debug for SigningKey<D> {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            f.write_str("SigningKey { .. }")
        }
    }

    impl<D: Hash> Signer<Signature> for SigningKey<D> {
        fn try_sign(&self, msg: &[u8]) -> Result<Signature, Error> {
            let signature = self.pair.sign(D::sign(), msg).map_err(|_| Error::new())?;
            Signature::try_from(signature.as_ref())
        }
    }
}

/// RSASSA-PSS, with a salt as long as the hash unless a key names another
/// length, as `rsa::pss`.
pub mod pss {
    pub use ::rsa::pss::Signature;

    use super::*;

    /// A salt length as rind takes it, refused past `u16::MAX` bytes, which
    /// no modulus rind takes has room for.
    fn salt(len: usize) -> Result<u16, Error> {
        u16::try_from(len).map_err(|_| Error::new())
    }

    /// A public key that verifies PSS signatures over `D`.
    pub struct VerifyingKey<D: Hash> {
        key: rind::rsa::PublicKey,
        // `None` takes a salt of any length.
        salt: Option<u16>,
        hash: PhantomData<D>,
    }

    impl<D: Hash> Clone for VerifyingKey<D> {
        fn clone(&self) -> Self {
            Self {
                key: self.key.clone(),
                salt: self.salt,
                hash: PhantomData,
            }
        }
    }

    impl<D: Hash> VerifyingKey<D> {
        /// A verifying key whose signatures carry a salt as long as the hash,
        /// refused if rind does not take `key`.
        pub fn try_new(key: ::rsa::RsaPublicKey) -> Result<Self, Error> {
            Ok(Self {
                key: public_key_der(&key)?,
                salt: Some(D::LEN),
                hash: PhantomData,
            })
        }

        /// A verifying key whose signatures carry a salt of `salt_len` bytes,
        /// refused if rind does not take `key`. A modulus too short for the
        /// salt refuses every signature.
        pub fn try_new_with_salt_len(
            key: ::rsa::RsaPublicKey,
            salt_len: usize,
        ) -> Result<Self, Error> {
            Ok(Self {
                key: public_key_der(&key)?,
                salt: Some(salt(salt_len)?),
                hash: PhantomData,
            })
        }

        /// A verifying key that takes a signature's salt of any length,
        /// refused if rind does not take `key`.
        pub fn try_new_with_auto_salt_len(key: ::rsa::RsaPublicKey) -> Result<Self, Error> {
            Ok(Self {
                key: public_key_der(&key)?,
                salt: None,
                hash: PhantomData,
            })
        }

        /// The salt length signatures must carry, `None` for any.
        pub fn salt_len(&self) -> Option<usize> {
            self.salt.map(usize::from)
        }
    }

    impl<D: Hash> TryFrom<::rsa::RsaPublicKey> for VerifyingKey<D> {
        type Error = Error;

        fn try_from(key: ::rsa::RsaPublicKey) -> Result<Self, Error> {
            Self::try_new(key)
        }
    }

    impl<D: Hash> core::fmt::Debug for VerifyingKey<D> {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            f.write_str("VerifyingKey { .. }")
        }
    }

    impl<D: Hash> Verifier<Signature> for VerifyingKey<D> {
        fn verify(&self, msg: &[u8], signature: &Signature) -> Result<(), Error> {
            let signature = signature_bytes(signature)?;
            match self.salt {
                Some(len) => self.key.verify(
                    &D::pss(rind::rsa::PssSaltLength::Custom(len)),
                    msg,
                    &signature,
                ),
                None => self.key.verify(D::pss_any_salt(), msg, &signature),
            }
            .map_err(|_| Error::new())
        }
    }

    /// A private key that signs PSS over `D`: rind's key pair, shared with the
    /// key's clones and wiped when the last of them drops, and the salt
    /// length, as the PKCS#1 v1.5 key is but for the salt.
    pub struct SigningKey<D: Hash> {
        pair: Arc<rind::rsa::KeyPair>,
        salt: u16,
        hash: PhantomData<D>,
    }

    impl<D: Hash> SigningKey<D> {
        /// A signing key for `key` with a salt as long as the hash, refused as
        /// [`super::pkcs1v15::SigningKey::try_new`] does.
        pub fn try_new(key: ::rsa::RsaPrivateKey) -> Result<Self, Error> {
            Self::try_new_with_salt_len(key, D::LEN.into())
        }

        /// A signing key for `key` with a salt of `salt_len` bytes, refused as
        /// [`Self::try_new`] is. A modulus too short for the salt fails every
        /// signature.
        pub fn try_new_with_salt_len(
            key: ::rsa::RsaPrivateKey,
            salt_len: usize,
        ) -> Result<Self, Error> {
            let salt = salt(salt_len)?;
            Ok(Self {
                pair: Arc::new(key_pair(&key)?),
                salt,
                hash: PhantomData,
            })
        }

        /// The salt length the key signs with.
        pub fn salt_len(&self) -> usize {
            self.salt.into()
        }

        /// The public key, verifying the salt length this key signs with.
        pub fn verifying_key(&self) -> VerifyingKey<D> {
            VerifyingKey {
                key: self.pair.public_key().clone(),
                salt: Some(self.salt),
                hash: PhantomData,
            }
        }
    }

    impl<D: Hash> TryFrom<::rsa::RsaPrivateKey> for SigningKey<D> {
        type Error = Error;

        fn try_from(key: ::rsa::RsaPrivateKey) -> Result<Self, Error> {
            Self::try_new(key)
        }
    }

    impl<D: Hash> Keypair for SigningKey<D> {
        type VerifyingKey = VerifyingKey<D>;

        fn verifying_key(&self) -> VerifyingKey<D> {
            SigningKey::verifying_key(self)
        }
    }

    // Clones share rind's key pair, which is not `Clone`: copying it out would
    // run its encoder over the private integers, which is not constant time.
    impl<D: Hash> Clone for SigningKey<D> {
        fn clone(&self) -> Self {
            Self {
                pair: Arc::clone(&self.pair),
                salt: self.salt,
                hash: PhantomData,
            }
        }
    }

    impl<D: Hash> core::fmt::Debug for SigningKey<D> {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            f.write_str("SigningKey { .. }")
        }
    }

    impl<D: Hash> Signer<Signature> for SigningKey<D> {
        fn try_sign(&self, msg: &[u8]) -> Result<Signature, Error> {
            let signature = self
                .pair
                .sign(
                    &D::sign_pss(rind::rsa::PssSaltLength::Custom(self.salt)),
                    msg,
                )
                .map_err(|_| Error::new())?;
            Signature::try_from(signature.as_ref())
        }
    }
}
