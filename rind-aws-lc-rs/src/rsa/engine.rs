//! An RSA public key, which rind validates, holds, and verifies with.

use alloc::vec::Vec;

use super::{RsaParameters, RsaSignaturePadding};
use crate::digest::AlgorithmId;
use crate::error::{KeyRejected, Unspecified, unspecified};
use crate::refused::{self, Wanted};

/// A public key rind validated.
#[derive(Clone)]
pub(crate) struct PublicEngine {
    pub(super) rind: rind::rsa::PublicKey,
}

/// Whether `der` starts with a `SubjectPublicKeyInfo` sequence.
pub(super) const fn is_spki(der: &[u8]) -> bool {
    matches!(
        der,
        [0x30, 0x81, _, 0x30, ..] | [0x30, 0x82, _, _, 0x30, ..] | [0x30, 0x00..=0x7f, 0x30, ..]
    )
}

impl PublicEngine {
    /// Loads a PKCS#1 `RSAPublicKey` or an `rsaEncryption` `SubjectPublicKeyInfo`
    /// with a modulus of 1024 to 8192 bits, refusing what AWS-LC's
    /// `RSA_check_key` does, such as an even modulus or an exponent of 1.
    pub(crate) fn from_der(der: &[u8]) -> Result<Self, KeyRejected> {
        if is_spki(der) {
            Self::loaded(der, rind::rsa::legacy::public_key_from_spki_oaep(der))
        } else {
            Self::from_pkcs1(der)
        }
    }

    /// As [`Self::from_der`], from a PKCS#1 `RSAPublicKey` alone.
    pub(super) fn from_pkcs1(der: &[u8]) -> Result<Self, KeyRejected> {
        Self::loaded(der, rind::rsa::PublicKey::from_pkcs1(der))
    }

    fn loaded(
        der: &[u8],
        key: Result<rind::rsa::PublicKey, rind::Error>,
    ) -> Result<Self, KeyRejected> {
        key.map(|rind| Self { rind })
            .map_err(|error| refused::spki(Wanted::Rsa(1024), der).because(error))
    }

    pub(crate) fn from_components(n: &[u8], e: &[u8]) -> Result<Self, Unspecified> {
        rind::rsa::PublicKey::from_components(&rind::rsa::PublicKeyComponents { n, e })
            .map(|rind| Self { rind })
            .map_err(unspecified)
    }

    /// The key as a PKCS#1 `RSAPublicKey`.
    pub(crate) fn pkcs1(&self) -> &[u8] {
        self.rind.as_ref()
    }

    /// The key as a `SubjectPublicKeyInfo`.
    pub(crate) fn to_spki(&self) -> Vec<u8> {
        self.rind.to_spki().as_ref().to_vec()
    }

    /// The modulus's length in bits.
    pub(super) fn bits(&self) -> Result<u32, Unspecified> {
        Ok(u32::try_from(self.rind.modulus_bits())?)
    }

    /// Verifies `signature` over `message` with `params`, whose range the
    /// caller has checked the modulus against.
    pub(super) fn verify(
        &self,
        params: &RsaParameters,
        message: &[u8],
        signature: &[u8],
    ) -> Result<(), Unspecified> {
        use RsaSignaturePadding::{PKCS1, PSS};
        use rind::rsa::VerificationAlgorithm as Alg;
        use rind::rsa::verify::{self, legacy};
        // Below this, rind verifies only with its legacy algorithms.
        let short = params.min_modulus_bits < 2048;
        let with_salt;
        let algorithm = match (
            params.padding,
            params.digest.id,
            params.pss_salt_length.rind(),
        ) {
            (PKCS1, AlgorithmId::SHA1, _) if short => &legacy::PKCS1_1024_SHA1,
            (PKCS1, AlgorithmId::SHA256, _) if short => &legacy::PKCS1_1024_SHA256,
            (PKCS1, AlgorithmId::SHA512, _) if short => &legacy::PKCS1_1024_SHA512,
            (PKCS1, AlgorithmId::SHA1, _) => &legacy::PKCS1_SHA1,
            (PKCS1, AlgorithmId::SHA256, _) => &verify::PKCS1_SHA256,
            (PKCS1, AlgorithmId::SHA384, _) => &verify::PKCS1_SHA384,
            (PKCS1, AlgorithmId::SHA512, _) => &verify::PKCS1_SHA512,
            (PSS, AlgorithmId::SHA256, None) => &verify::PSS_SHA256,
            (PSS, AlgorithmId::SHA384, None) => &verify::PSS_SHA384,
            (PSS, AlgorithmId::SHA512, None) => &verify::PSS_SHA512,
            (PSS, id, Some(salt)) => {
                with_salt = match id {
                    AlgorithmId::SHA256 => Alg::pss_sha256(salt),
                    AlgorithmId::SHA384 => Alg::pss_sha384(salt),
                    AlgorithmId::SHA512 => Alg::pss_sha512(salt),
                    _ => return Err(Unspecified),
                };
                &with_salt
            }
            // No constant or lookup gives any other hash.
            _ => return Err(Unspecified),
        };
        self.rind
            .verify(algorithm, message, signature)
            .map_err(unspecified)
    }
}
