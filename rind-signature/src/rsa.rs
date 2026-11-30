//! RSA verification as `signature` 2's `Verifier`, under `rsa`'s module paths
//! (`rsa::pkcs1v15`, `rsa::pss`) with its public key and signature types.
//!
//! This line has no signing key: reading a private key out of `rsa` 0.9 would
//! run in time that depends on the secret (see the README). rind refuses a
//! modulus under 2048 bits, which `rsa` accepts.

use core::marker::PhantomData;

use ::rsa::pkcs1::EncodeRsaPublicKey;
use ::rsa::traits::PublicKeyParts;
use ::signature::{Error, Verifier};
use rind_digest::sha2::{Sha256, Sha384, Sha512};

mod sealed {
    pub trait Sealed {}
}

/// A hash rind verifies RSA with: [`Sha256`], [`Sha384`], and [`Sha512`].
pub trait Hash: sealed::Sealed {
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
}
