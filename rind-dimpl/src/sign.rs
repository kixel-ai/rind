use std::fmt;

use dimpl::crypto::{
    Buf, HashAlgorithm, KeyProvider, NamedGroup, SignatureAlgorithm, SignatureVerifier, SigningKey,
    check_verify_scheme,
};
use dimpl::{CryptoError, CryptoOperation};
use rind::ecdsa::{self, KeyPair, PublicKey};
use x509_cert::Certificate;
use x509_cert::der::Decode;
use x509_cert::spki::ObjectIdentifier;
use zeroize::Zeroizing;

const ID_EC_PUBLIC_KEY: ObjectIdentifier = ObjectIdentifier::new_unwrap("1.2.840.10045.2.1");
const SECP256R1: ObjectIdentifier = ObjectIdentifier::new_unwrap("1.2.840.10045.3.1.7");
const SECP384R1: ObjectIdentifier = ObjectIdentifier::new_unwrap("1.3.132.0.34");

#[derive(Debug)]
pub(crate) struct Keys;

pub(crate) static KEYS: Keys = Keys;

impl KeyProvider for Keys {
    fn load_private_key(&self, der: &[u8]) -> Result<Box<dyn SigningKey>, CryptoError> {
        fn p256(key: KeyPair<ecdsa::P256Sha256Asn1>) -> Box<dyn SigningKey> {
            Box::new(Key {
                key,
                group: NamedGroup::Secp256r1,
                hash: HashAlgorithm::SHA256,
            })
        }
        fn p384(key: KeyPair<ecdsa::P384Sha384Asn1>) -> Box<dyn SigningKey> {
            Box::new(Key {
                key,
                group: NamedGroup::Secp384r1,
                hash: HashAlgorithm::SHA384,
            })
        }
        let der_key = |der: &[u8]| match rind::KeyPair::from_pkcs8(der) {
            Ok(rind::KeyPair::EcdsaP256(key)) => Some(p256(key)),
            Ok(rind::KeyPair::EcdsaP384(key)) => Some(p384(key)),
            // SEC1 has no rind call that reads its curve, so this tries each.
            _ => KeyPair::from_sec1(der)
                .map(p256)
                .or_else(|_| KeyPair::from_sec1(der).map(p384))
                .ok(),
        };
        // dimpl's own providers also take a PEM-wrapped key, under any label.
        der_key(der)
            .or_else(|| der_key(&decode_pem(der)?))
            .ok_or(CryptoError::InvalidPrivateKey)
    }
}

/// Decodes the one PEM section in `pem`, under any label, as dimpl's own
/// providers do with pem-rfc7468, into a buffer wiped when dropped.
///
/// Input starting with the DER SEQUENCE tag is refused first, since a DER
/// key's later bytes are secret; pem-rfc7468 locates the boundaries without
/// branching on the base64 between them.
fn decode_pem(pem: &[u8]) -> Option<Zeroizing<Vec<u8>>> {
    const BEGIN: &[u8] = b"-----BEGIN ";
    const LINE_BEGIN: &[u8] = b"\n-----BEGIN ";
    if pem.first() == Some(&0x30) {
        return None;
    }
    // dimpl's providers take only UTF-8. pem-rfc7468 refuses any body byte
    // outside base64 and its boundaries, so only the preamble needs checking,
    // which stops at the first boundary, before any key byte.
    let preamble = if pem.starts_with(BEGIN) {
        0
    } else {
        pem.windows(LINE_BEGIN.len())
            .position(|w| w == LINE_BEGIN)?
    };
    str::from_utf8(pem.get(..preamble)?).ok()?;
    // The base64 body decodes to fewer bytes than the input holds.
    let mut der = Zeroizing::new(vec![0; pem.len()]);
    let len = pem_rfc7468::decode(pem, &mut der).ok()?.1.len();
    der.truncate(len);
    Some(der)
}

struct Key<S: ecdsa::Scheme> {
    key: KeyPair<S>,
    group: NamedGroup,
    hash: HashAlgorithm,
}

impl<S: ecdsa::Scheme> fmt::Debug for Key<S> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Key")
            .field("group", &self.group)
            .field("hash", &self.hash)
            .finish_non_exhaustive()
    }
}

impl<S: ecdsa::Scheme> SigningKey for Key<S> {
    fn sign(&mut self, data: &[u8], hash: HashAlgorithm, out: &mut Buf) -> Result<(), CryptoError> {
        if hash != self.hash {
            return Err(CryptoError::SigningKeyHashMismatch {
                key_hash: self.hash,
                requested: hash,
            });
        }
        let signature = self
            .key
            .sign(data)
            .or(Err(CryptoError::OperationFailed(CryptoOperation::Sign)))?;
        out.clear();
        out.extend_from_slice(signature.as_ref());
        Ok(())
    }

    fn algorithm(&self) -> SignatureAlgorithm {
        SignatureAlgorithm::ECDSA
    }

    fn hash_algorithm(&self) -> HashAlgorithm {
        self.hash
    }

    fn supported_hash_algorithms(&self) -> &[HashAlgorithm] {
        core::slice::from_ref(&self.hash)
    }
}

#[derive(Debug)]
pub(crate) struct Verifier;

pub(crate) static VERIFIER: Verifier = Verifier;

impl SignatureVerifier for Verifier {
    fn verify_signature(
        &self,
        cert_der: &[u8],
        data: &[u8],
        signature: &[u8],
        hash: HashAlgorithm,
        algorithm: SignatureAlgorithm,
    ) -> Result<(), CryptoError> {
        if algorithm != SignatureAlgorithm::ECDSA {
            return Err(CryptoError::UnsupportedSignatureAlgorithm(algorithm));
        }

        let cert =
            Certificate::from_der(cert_der).map_err(|_| CryptoError::CertificateParseFailed)?;
        let spki = cert.tbs_certificate().subject_public_key_info();
        if spki.algorithm.oid != ID_EC_PUBLIC_KEY {
            return Err(CryptoError::UnsupportedPublicKeyAlgorithm);
        }
        let curve: ObjectIdentifier = spki
            .algorithm
            .parameters
            .as_ref()
            .ok_or(CryptoError::MissingEcCurveParameter)?
            .decode_as()
            .map_err(|_| CryptoError::InvalidEcCurveParameter)?;
        let group = match curve {
            SECP256R1 => NamedGroup::Secp256r1,
            SECP384R1 => NamedGroup::Secp384r1,
            _ => return Err(CryptoError::UnsupportedEcCurve),
        };
        check_verify_scheme(algorithm, hash, group)?;

        // DTLS 1.2 may pair either curve with either hash.
        fn verify<S: ecdsa::Scheme>(
            point: &[u8],
            group: NamedGroup,
            data: &[u8],
            signature: &[u8],
        ) -> Result<Result<(), rind::Error>, CryptoError> {
            let key =
                PublicKey::<S>::new(point).map_err(|_| CryptoError::InvalidPublicKey(group))?;
            Ok(key.verify(data, signature))
        }
        let verification = match (group, hash) {
            (NamedGroup::Secp256r1, HashAlgorithm::SHA256) => verify::<ecdsa::P256Sha256Asn1>,
            (NamedGroup::Secp256r1, HashAlgorithm::SHA384) => verify::<ecdsa::P256Sha384Asn1>,
            (NamedGroup::Secp384r1, HashAlgorithm::SHA256) => verify::<ecdsa::P384Sha256Asn1>,
            (NamedGroup::Secp384r1, HashAlgorithm::SHA384) => verify::<ecdsa::P384Sha384Asn1>,
            _ => {
                return Err(CryptoError::UnsupportedSignatureVerification {
                    signature: algorithm,
                    hash,
                    group,
                });
            }
        };

        let point = spki
            .subject_public_key
            .as_bytes()
            .ok_or(CryptoError::InvalidSubjectPublicKey)?;
        verification(point, group, data, signature)?.map_err(|_| {
            CryptoError::SignatureVerificationFailed {
                signature: algorithm,
                hash,
                group,
            }
        })
    }
}
