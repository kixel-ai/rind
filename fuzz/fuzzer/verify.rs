#![no_main]

//! Signature verification under every algorithm against aws-lc-rs's, for any
//! public key, signature, and message.
//!
//! The first byte picks the algorithm, and the rest is the key and the
//! signature, each after a big-endian 16-bit length, then the message, which
//! an ML-DSA context and its one-byte length precede where the algorithm
//! takes one. rind must never accept a signature aws-lc-rs refuses, and refuses one it
//! accepts only for a key it refuses by design. RSA-PSS with any salt length
//! and ML-DSA under a context, which aws-lc-rs does not expose, are checked
//! against aws-lc's.
//!
//! An independent oracle must accept every signature rind accepts: this
//! tier's for Ed25519 and the NIST curves, and RustCrypto's `rsa` and
//! `ml-dsa`. Each is laxer than aws-lc-rs somewhere, so a signature only it
//! accepts is no finding.

use aws_lc_rs::digest;
use aws_lc_rs::signature::{self as theirs, UnparsedPublicKey};
use der::{spki, spki_parameters, trailing};
use libfuzzer_sys::fuzz_target;
use oracle::Nist;
use rind::digest::{Sha256, Sha384, Sha512, digest as our_digest};
use rind::ml_dsa::{MlDsa44, MlDsa65, MlDsa87, ParameterSet};
use rind::rsa::{PssSaltLength, VerificationAlgorithm as RsaVerificationAlgorithm};
use rind::{Error, ecdsa, ed25519, ml_dsa, rsa};

mod der;
mod oracle;

fuzz_target!(|data: &[u8]| {
    let Some((&selector, rest)) = data.split_first() else {
        return;
    };
    let Some((key, rest)) = split(rest) else {
        return;
    };
    let Some((signature, message)) = split(rest) else {
        return;
    };
    match selector {
        38 => ml_dsa_context::<MlDsa44, ::ml_dsa::MlDsa44>(
            aws_lc_sys::NID_MLDSA44,
            key,
            signature,
            message,
        ),
        39 => ml_dsa_context::<MlDsa65, ::ml_dsa::MlDsa65>(
            aws_lc_sys::NID_MLDSA65,
            key,
            signature,
            message,
        ),
        40 => ml_dsa_context::<MlDsa87, ::ml_dsa::MlDsa87>(
            aws_lc_sys::NID_MLDSA87,
            key,
            signature,
            message,
        ),
        _ => {}
    }
    let Some((ours, theirs)) = algorithm(selector) else {
        return;
    };

    let accepted = match theirs {
        Theirs::Rs(theirs) => UnparsedPublicKey::new(theirs, key)
            .verify(message, signature)
            .is_ok(),
        Theirs::Reencoded(theirs, len) => der::asn1(signature, len).is_some_and(|signature| {
            UnparsedPublicKey::new(theirs, key)
                .verify(message, &signature)
                .is_ok()
        }),
        Theirs::PssAnySalt(hash, md) => pss_any_salt(hash, md, key, message, signature),
    };
    match ours.verify(key, message, signature) {
        Ok(verified) => {
            assert_eq!(verified, accepted);
            if let Some(independent) = independent(selector).filter(|_| verified) {
                assert!(
                    independent(key, message, signature),
                    "the independent oracle refused a signature rind verifies"
                );
            }
        }
        Err(e) => assert!(
            !accepted || refused(ours, key),
            "refused a key aws-lc-rs verifies with: {e:?}"
        ),
    }
});

#[derive(Clone, Copy, PartialEq, Eq)]
enum Hash {
    Sha256,
    Sha384,
    Sha512,
}

/// rind's algorithm, in its module.
#[derive(Clone, Copy)]
enum Ours {
    /// An algorithm, and its hash.
    Ecdsa(&'static ecdsa::VerificationAlgorithm, Hash),
    Rsa(&'static RsaVerificationAlgorithm),
    Ed25519,
    MlDsa44,
    MlDsa65,
    MlDsa87,
}

impl Ours {
    /// Whether `signature` verifies over `message`, or an error if rind
    /// refuses `key`: as it loads it, or for RSA as it verifies, with a
    /// modulus below the algorithm's floor.
    fn verify(self, key: &[u8], message: &[u8], signature: &[u8]) -> Result<bool, Error> {
        let verified = match self {
            Self::Ecdsa(algorithm, own) => {
                let key = ecdsa::PublicKey::new(algorithm, key)?;
                let verified = key.verify(message, signature);
                // The digest under the algorithm's hash gives the same, and
                // one under either of the others is refused.
                let expected = |hash| match hash == own {
                    true => verified,
                    false => Err(Error::Unsupported),
                };
                assert_eq!(
                    key.verify_digest(&our_digest::<Sha256>(message), signature),
                    expected(Hash::Sha256)
                );
                assert_eq!(
                    key.verify_digest(&our_digest::<Sha384>(message), signature),
                    expected(Hash::Sha384)
                );
                assert_eq!(
                    key.verify_digest(&our_digest::<Sha512>(message), signature),
                    expected(Hash::Sha512)
                );
                verified
            }
            Self::Rsa(algorithm) => {
                // aws-lc-rs takes PKCS#1 or a `SubjectPublicKeyInfo`.
                let key =
                    rsa::PublicKey::from_pkcs1(key).or_else(|_| rsa::PublicKey::from_spki(key))?;
                match key.verify(algorithm, message, signature) {
                    Err(Error::KeyRejected(e)) => return Err(Error::KeyRejected(e)),
                    verified => verified,
                }
            }
            Self::Ed25519 => ed25519::PublicKey::new(key)?.verify(message, signature),
            Self::MlDsa44 => ml_dsa::PublicKey::<MlDsa44>::new(key)?.verify(
                ml_dsa::Context::EMPTY,
                message,
                signature,
            ),
            Self::MlDsa65 => ml_dsa::PublicKey::<MlDsa65>::new(key)?.verify(
                ml_dsa::Context::EMPTY,
                message,
                signature,
            ),
            Self::MlDsa87 => ml_dsa::PublicKey::<MlDsa87>::new(key)?.verify(
                ml_dsa::Context::EMPTY,
                message,
                signature,
            ),
        };
        Ok(verified.is_ok())
    }
}

/// Splits `input` after a leading big-endian 16-bit length.
fn split(input: &[u8]) -> Option<(&[u8], &[u8])> {
    let (len, rest) = input.split_first_chunk::<2>()?;
    rest.split_at_checked(usize::from(u16::from_be_bytes(*len)))
}

/// The reference each algorithm is checked against.
enum Theirs {
    /// aws-lc-rs's algorithm of the same name.
    Rs(&'static dyn theirs::VerificationAlgorithm),
    /// aws-lc-rs's algorithm of the same curve and hash, which takes the
    /// signature in DER, for a fixed-width one with integers this long.
    Reencoded(&'static dyn theirs::VerificationAlgorithm, usize),
    /// aws-lc's RSA-PSS with `RSA_PSS_SALTLEN_AUTO`, on this hash.
    PssAnySalt(
        &'static digest::Algorithm,
        unsafe extern "C" fn() -> *const aws_lc_sys::EVP_MD,
    ),
}

/// Whether aws-lc verifies `signature` with RSA-PSS and any salt length,
/// parsing the key and bounding its modulus as aws-lc-rs's
/// `RSA_PSS_2048_8192_*` do.
fn pss_any_salt(
    hash: &'static digest::Algorithm,
    md: unsafe extern "C" fn() -> *const aws_lc_sys::EVP_MD,
    key: &[u8],
    message: &[u8],
    signature: &[u8],
) -> bool {
    let digest = digest::digest(hash, message);
    let digest = digest.as_ref();
    // SAFETY: each pointer is valid for its length, and the key, which
    // `parse_rsa` allocates, is freed once.
    unsafe {
        let rsa = parse_rsa(key);
        if rsa.is_null() {
            return false;
        }
        let accepted = (2048..=8192).contains(&aws_lc_sys::RSA_bits(rsa))
            && aws_lc_sys::RSA_verify_pss_mgf1(
                rsa,
                digest.as_ptr(),
                digest.len(),
                md(),
                md(),
                aws_lc_sys::RSA_PSS_SALTLEN_AUTO,
                signature.as_ptr(),
                signature.len(),
            ) == 1;
        aws_lc_sys::RSA_free(rsa);
        accepted
    }
}

/// aws-lc-rs's `parse_rsa_public_key`: an `RSAPublicKey`, or else a
/// `SubjectPublicKeyInfo` of an RSA or RSA-PSS key; null if neither.
///
/// # Safety
///
/// The caller frees a key this returns with `RSA_free`.
unsafe fn parse_rsa(key: &[u8]) -> *mut aws_lc_sys::RSA {
    let rsa = aws_lc_sys::RSA_public_key_from_bytes(key.as_ptr(), key.len());
    if !rsa.is_null() {
        return rsa;
    }
    let mut cbs = std::mem::MaybeUninit::uninit();
    aws_lc_sys::CBS_init(cbs.as_mut_ptr(), key.as_ptr(), key.len());
    let pkey = aws_lc_sys::EVP_parse_public_key(cbs.as_mut_ptr());
    if pkey.is_null() {
        return std::ptr::null_mut();
    }
    let rsa = match aws_lc_sys::EVP_PKEY_id(pkey) {
        aws_lc_sys::EVP_PKEY_RSA | aws_lc_sys::EVP_PKEY_RSA_PSS => {
            aws_lc_sys::EVP_PKEY_get1_RSA(pkey)
        }
        _ => std::ptr::null_mut(),
    };
    aws_lc_sys::EVP_PKEY_free(pkey);
    rsa
}

/// The algorithm `selector` picks on each side.
fn algorithm(selector: u8) -> Option<(Ours, Theirs)> {
    use rsa::verify::{self, legacy};
    Some(match selector {
        0 => (Ours::Ed25519, Theirs::Rs(&theirs::ED25519)),
        1 => (
            Ours::Ecdsa(&ecdsa::verify::P256_SHA256_ASN1, Hash::Sha256),
            Theirs::Rs(&theirs::ECDSA_P256_SHA256_ASN1),
        ),
        2 => (
            Ours::Ecdsa(&ecdsa::verify::P256_SHA384_ASN1, Hash::Sha384),
            Theirs::Rs(&theirs::ECDSA_P256_SHA384_ASN1),
        ),
        3 => (
            Ours::Ecdsa(&ecdsa::verify::P256_SHA512_ASN1, Hash::Sha512),
            Theirs::Rs(&theirs::ECDSA_P256_SHA512_ASN1),
        ),
        4 => (
            Ours::Ecdsa(&ecdsa::verify::P384_SHA256_ASN1, Hash::Sha256),
            Theirs::Rs(&theirs::ECDSA_P384_SHA256_ASN1),
        ),
        5 => (
            Ours::Ecdsa(&ecdsa::verify::P384_SHA384_ASN1, Hash::Sha384),
            Theirs::Rs(&theirs::ECDSA_P384_SHA384_ASN1),
        ),
        6 => (
            Ours::Ecdsa(&ecdsa::verify::P384_SHA512_ASN1, Hash::Sha512),
            Theirs::Rs(&theirs::ECDSA_P384_SHA512_ASN1),
        ),
        7 => (
            Ours::Ecdsa(&ecdsa::verify::P521_SHA256_ASN1, Hash::Sha256),
            Theirs::Rs(&theirs::ECDSA_P521_SHA256_ASN1),
        ),
        8 => (
            Ours::Ecdsa(&ecdsa::verify::P521_SHA384_ASN1, Hash::Sha384),
            Theirs::Rs(&theirs::ECDSA_P521_SHA384_ASN1),
        ),
        9 => (
            Ours::Ecdsa(&ecdsa::verify::P521_SHA512_ASN1, Hash::Sha512),
            Theirs::Rs(&theirs::ECDSA_P521_SHA512_ASN1),
        ),
        10 => (
            Ours::Ecdsa(&ecdsa::verify::P256_SHA256_FIXED, Hash::Sha256),
            Theirs::Rs(&theirs::ECDSA_P256_SHA256_FIXED),
        ),
        11 => (
            Ours::Ecdsa(&ecdsa::verify::P384_SHA384_FIXED, Hash::Sha384),
            Theirs::Rs(&theirs::ECDSA_P384_SHA384_FIXED),
        ),
        12 => (
            Ours::Ecdsa(&ecdsa::verify::P521_SHA512_FIXED, Hash::Sha512),
            Theirs::Rs(&theirs::ECDSA_P521_SHA512_FIXED),
        ),
        13 => (
            Ours::Rsa(&verify::PKCS1_SHA256),
            Theirs::Rs(&theirs::RSA_PKCS1_2048_8192_SHA256),
        ),
        14 => (
            Ours::Rsa(&verify::PKCS1_SHA384),
            Theirs::Rs(&theirs::RSA_PKCS1_2048_8192_SHA384),
        ),
        15 => (
            Ours::Rsa(&verify::PKCS1_SHA512),
            Theirs::Rs(&theirs::RSA_PKCS1_2048_8192_SHA512),
        ),
        16 => (
            Ours::Rsa(&verify::PSS_SHA256),
            Theirs::Rs(&theirs::RSA_PSS_2048_8192_SHA256),
        ),
        17 => (
            Ours::Rsa(&verify::PSS_SHA384),
            Theirs::Rs(&theirs::RSA_PSS_2048_8192_SHA384),
        ),
        18 => (
            Ours::Rsa(&verify::PSS_SHA512),
            Theirs::Rs(&theirs::RSA_PSS_2048_8192_SHA512),
        ),
        19 => (
            Ours::Rsa(&legacy::PKCS1_SHA1),
            Theirs::Rs(&theirs::RSA_PKCS1_2048_8192_SHA1_FOR_LEGACY_USE_ONLY),
        ),
        20 => (
            Ours::Rsa(&legacy::PKCS1_1024_SHA1),
            Theirs::Rs(&theirs::RSA_PKCS1_1024_8192_SHA1_FOR_LEGACY_USE_ONLY),
        ),
        21 => (
            Ours::Rsa(&legacy::PKCS1_1024_SHA256),
            Theirs::Rs(&theirs::RSA_PKCS1_1024_8192_SHA256_FOR_LEGACY_USE_ONLY),
        ),
        22 => (
            Ours::Rsa(&legacy::PKCS1_1024_SHA512),
            Theirs::Rs(&theirs::RSA_PKCS1_1024_8192_SHA512_FOR_LEGACY_USE_ONLY),
        ),
        23 => (
            Ours::Rsa(&legacy::PKCS1_3072_SHA384),
            Theirs::Rs(&theirs::RSA_PKCS1_3072_8192_SHA384),
        ),
        24 => (
            Ours::Rsa(&OURS_PSS_SHA256_NO_SALT),
            Theirs::Rs(&THEIRS_PSS_SHA256_NO_SALT),
        ),
        25 => (
            Ours::Rsa(&OURS_PSS_SHA512_MAX_SALT),
            Theirs::Rs(&THEIRS_PSS_SHA512_MAX_SALT),
        ),
        26 => (
            Ours::Rsa(&verify::PSS_SHA256_ANY_SALT),
            Theirs::PssAnySalt(&digest::SHA256, aws_lc_sys::EVP_sha256),
        ),
        27 => (
            Ours::Rsa(&verify::PSS_SHA384_ANY_SALT),
            Theirs::PssAnySalt(&digest::SHA384, aws_lc_sys::EVP_sha384),
        ),
        28 => (
            Ours::Rsa(&verify::PSS_SHA512_ANY_SALT),
            Theirs::PssAnySalt(&digest::SHA512, aws_lc_sys::EVP_sha512),
        ),
        29 => (Ours::MlDsa44, Theirs::Rs(&theirs::ML_DSA_44)),
        30 => (Ours::MlDsa65, Theirs::Rs(&theirs::ML_DSA_65)),
        31 => (Ours::MlDsa87, Theirs::Rs(&theirs::ML_DSA_87)),
        32 => (
            Ours::Ecdsa(&ecdsa::verify::P256_SHA384_FIXED, Hash::Sha384),
            Theirs::Reencoded(&theirs::ECDSA_P256_SHA384_ASN1, 32),
        ),
        33 => (
            Ours::Ecdsa(&ecdsa::verify::P256_SHA512_FIXED, Hash::Sha512),
            Theirs::Reencoded(&theirs::ECDSA_P256_SHA512_ASN1, 32),
        ),
        34 => (
            Ours::Ecdsa(&ecdsa::verify::P384_SHA256_FIXED, Hash::Sha256),
            Theirs::Reencoded(&theirs::ECDSA_P384_SHA256_ASN1, 48),
        ),
        35 => (
            Ours::Ecdsa(&ecdsa::verify::P384_SHA512_FIXED, Hash::Sha512),
            Theirs::Reencoded(&theirs::ECDSA_P384_SHA512_ASN1, 48),
        ),
        36 => (
            Ours::Ecdsa(&ecdsa::verify::P521_SHA256_FIXED, Hash::Sha256),
            Theirs::Rs(&theirs::ECDSA_P521_SHA256_FIXED),
        ),
        37 => (
            Ours::Ecdsa(&ecdsa::verify::P521_SHA384_FIXED, Hash::Sha384),
            Theirs::Rs(&theirs::ECDSA_P521_SHA384_FIXED),
        ),
        // `ml_dsa_context` takes 38 to 40.
        _ => return None,
    })
}

/// The independent oracle's verdict on a signature, `(key, message,
/// signature)`.
type Independent = fn(&[u8], &[u8], &[u8]) -> bool;

/// The independent oracle for the algorithm `selector` picks, or `None`
/// where there is none.
fn independent(selector: u8) -> Option<Independent> {
    use sha2::{Sha256, Sha384, Sha512};
    Some(match selector {
        0 => |key, message, signature| {
            <&[u8; 32]>::try_from(key)
                .is_ok_and(|key| oracle::ed25519::verify(key, message, signature))
        },
        1 => |k, m, s| nist::<Sha256>(&oracle::p256(), 32, true, k, m, s),
        2 => |k, m, s| nist::<Sha384>(&oracle::p256(), 32, true, k, m, s),
        3 => |k, m, s| nist::<Sha512>(&oracle::p256(), 32, true, k, m, s),
        4 => |k, m, s| nist::<Sha256>(&oracle::p384(), 48, true, k, m, s),
        5 => |k, m, s| nist::<Sha384>(&oracle::p384(), 48, true, k, m, s),
        6 => |k, m, s| nist::<Sha512>(&oracle::p384(), 48, true, k, m, s),
        7 => |k, m, s| nist::<Sha256>(&oracle::p521(), 66, true, k, m, s),
        8 => |k, m, s| nist::<Sha384>(&oracle::p521(), 66, true, k, m, s),
        9 => |k, m, s| nist::<Sha512>(&oracle::p521(), 66, true, k, m, s),
        10 => |k, m, s| nist::<Sha256>(&oracle::p256(), 32, false, k, m, s),
        11 => |k, m, s| nist::<Sha384>(&oracle::p384(), 48, false, k, m, s),
        12 => |k, m, s| nist::<Sha512>(&oracle::p521(), 66, false, k, m, s),
        13 => |k, m, s| pkcs1::<Sha256>(k, m, s),
        14 => |k, m, s| pkcs1::<Sha384>(k, m, s),
        15 => |k, m, s| pkcs1::<Sha512>(k, m, s),
        16 => |k, m, s| pss::<Sha256>(Some(32), k, m, s),
        17 => |k, m, s| pss::<Sha384>(Some(48), k, m, s),
        18 => |k, m, s| pss::<Sha512>(Some(64), k, m, s),
        19 | 20 => |k, m, s| pkcs1::<sha1::Sha1>(k, m, s),
        21 => |k, m, s| pkcs1::<Sha256>(k, m, s),
        22 => |k, m, s| pkcs1::<Sha512>(k, m, s),
        23 => |k, m, s| pkcs1::<Sha384>(k, m, s),
        24 => |k, m, s| pss::<Sha256>(Some(0), k, m, s),
        // The longest salt the modulus allows, which RustCrypto finds as it
        // finds any.
        25 | 28 => |k, m, s| pss::<Sha512>(None, k, m, s),
        26 => |k, m, s| pss::<Sha256>(None, k, m, s),
        27 => |k, m, s| pss::<Sha384>(None, k, m, s),
        29 => |k, m, s| ml_dsa::<::ml_dsa::MlDsa44>(k, &[], m, s),
        30 => |k, m, s| ml_dsa::<::ml_dsa::MlDsa65>(k, &[], m, s),
        31 => |k, m, s| ml_dsa::<::ml_dsa::MlDsa87>(k, &[], m, s),
        32 => |k, m, s| nist::<Sha384>(&oracle::p256(), 32, false, k, m, s),
        33 => |k, m, s| nist::<Sha512>(&oracle::p256(), 32, false, k, m, s),
        34 => |k, m, s| nist::<Sha256>(&oracle::p384(), 48, false, k, m, s),
        35 => |k, m, s| nist::<Sha512>(&oracle::p384(), 48, false, k, m, s),
        36 => |k, m, s| nist::<Sha256>(&oracle::p521(), 66, false, k, m, s),
        37 => |k, m, s| nist::<Sha384>(&oracle::p521(), 66, false, k, m, s),
        _ => return None,
    })
}

/// Whether the curve's oracle verifies an ECDSA signature, DER-encoded when
/// `der` and fixed-width otherwise, over the message's digest under `D`.
fn nist<D: sha2::Digest>(
    oracle: &impl Nist,
    len: usize,
    der: bool,
    key: &[u8],
    message: &[u8],
    signature: &[u8],
) -> bool {
    der::fixed_width(signature, len, der).is_some_and(|signature| {
        oracle.verify(&der::unhybrid(key), &D::digest(message), &signature)
    })
}

/// RustCrypto's RSA key from PKCS#1 or the PKCS#1 key inside a
/// `SubjectPublicKeyInfo`. rind and aws-lc take the `rsaEncryption`
/// identifier with its `NULL` parameters or none, and RustCrypto's SPKI
/// reader only with them, so the key is taken out of the SPKI, which rind
/// has already checked.
fn rustcrypto_rsa(key: &[u8]) -> Option<::rsa::PublicKey> {
    use ::rsa::pkcs1::DecodeRsaPublicKey;
    ::rsa::PublicKey::from_pkcs1_der(key)
        .ok()
        .or_else(|| ::rsa::PublicKey::from_pkcs1_der(der::spki_key(key)?).ok())
}

/// Whether RustCrypto verifies a PKCS#1 v1.5 signature under `D`.
fn pkcs1<D: sha2::Digest + sha2::digest::const_oid::AssociatedOid>(
    key: &[u8],
    message: &[u8],
    signature: &[u8],
) -> bool {
    rustcrypto_rsa(key).is_some_and(|key| key.pkcs1v15_verify::<D>(message, signature).is_ok())
}

/// Whether RustCrypto verifies a PSS signature under `D` with the salt
/// length, or any.
fn pss<D: sha2::Digest + sha2::digest::FixedOutputReset>(
    salt_len: Option<usize>,
    key: &[u8],
    message: &[u8],
    signature: &[u8],
) -> bool {
    let scheme = ::rsa::pss::Pss::<D> {
        blinded: false,
        digest: D::new(),
        salt_len,
    };
    rustcrypto_rsa(key)
        .is_some_and(|key| key.verify(scheme, &D::digest(message), signature).is_ok())
}

/// An ML-DSA signature over `input`, a context after its one-byte length and
/// then the message, which rind takes whole or streamed. rind and aws-lc agree
/// on every one, and RustCrypto takes what they do.
fn ml_dsa_context<P: ParameterSet, Q: ::ml_dsa::MlDsaParams>(
    nid: i32,
    key: &[u8],
    signature: &[u8],
    input: &[u8],
) {
    let Some((&len, rest)) = input.split_first() else {
        return;
    };
    let Some((context, message)) = rest.split_at_checked(usize::from(len)) else {
        return;
    };
    let accepted = pqdsa(nid, key, context, message, signature);
    let Ok(ours) = ml_dsa::PublicKey::<P>::new(key) else {
        assert!(!accepted, "refused a key aws-lc verifies with");
        return;
    };
    let our_context = ml_dsa::Context::new(context).unwrap();
    let verified = ours.verify(our_context, message, signature);
    assert_eq!(verified.is_ok(), accepted);
    let mut verifier = ours.verifier(our_context);
    // Pieces as long as the context, or of 1 byte.
    message
        .chunks(context.len().max(1))
        .for_each(|piece| verifier.update(piece));
    assert_eq!(verifier.verify(signature), verified);
    if accepted {
        assert!(ml_dsa::<Q>(key, context, message, signature));
    }
}

/// Whether aws-lc verifies an ML-DSA signature under `context`, with the raw
/// public key of the parameter set `nid` names.
fn pqdsa(nid: i32, key: &[u8], context: &[u8], message: &[u8], signature: &[u8]) -> bool {
    // SAFETY: each pointer is valid for its length, and the key and the
    // context, which are allocated here, are freed once. `pctx` is the
    // context's own.
    unsafe {
        let pkey = aws_lc_sys::EVP_PKEY_pqdsa_new_raw_public_key(nid, key.as_ptr(), key.len());
        if pkey.is_null() {
            return false;
        }
        let ctx = aws_lc_sys::EVP_MD_CTX_new();
        assert!(!ctx.is_null());
        let mut pctx = std::ptr::null_mut();
        let (md, engine) = (std::ptr::null(), std::ptr::null_mut());
        assert_eq!(
            aws_lc_sys::EVP_DigestVerifyInit(ctx, &mut pctx, md, engine, pkey),
            1
        );
        assert_eq!(
            aws_lc_sys::EVP_PKEY_CTX_set1_signature_context_string(
                pctx,
                context.as_ptr(),
                context.len()
            ),
            1
        );
        let accepted = aws_lc_sys::EVP_DigestVerify(
            ctx,
            signature.as_ptr(),
            signature.len(),
            message.as_ptr(),
            message.len(),
        ) == 1;
        aws_lc_sys::EVP_MD_CTX_free(ctx);
        aws_lc_sys::EVP_PKEY_free(pkey);
        accepted
    }
}

/// Whether RustCrypto verifies a pure ML-DSA signature under the context.
fn ml_dsa<P: ::ml_dsa::MlDsaParams>(
    key: &[u8],
    context: &[u8],
    message: &[u8],
    signature: &[u8],
) -> bool {
    let (Ok(key), Ok(signature)) = (
        key.try_into(),
        ::ml_dsa::Signature::<P>::try_from(signature),
    ) else {
        return false;
    };
    ::ml_dsa::VerifyingKey::<P>::decode(key).verify_with_context(message, context, &signature)
}

// PSS with salt lengths other than the hash's, at both ends of the range.
static OURS_PSS_SHA256_NO_SALT: RsaVerificationAlgorithm =
    RsaVerificationAlgorithm::pss_sha256(PssSaltLength::Custom(0));
static THEIRS_PSS_SHA256_NO_SALT: theirs::RsaParameters =
    theirs::RSA_PSS_2048_8192_SHA256.with_pss_salt_length(theirs::RsaPssSaltLength::Custom(0));
static OURS_PSS_SHA512_MAX_SALT: RsaVerificationAlgorithm =
    RsaVerificationAlgorithm::pss_sha512(PssSaltLength::Max);
static THEIRS_PSS_SHA512_MAX_SALT: theirs::RsaParameters =
    theirs::RSA_PSS_2048_8192_SHA512.with_pss_salt_length(theirs::RsaPssSaltLength::Max);

/// Whether rind refuses `key` by design where aws-lc-rs takes it.
fn refused(ours: Ours, key: &[u8]) -> bool {
    match ours {
        // aws-lc-rs also takes a `SubjectPublicKeyInfo`; rind takes only the
        // bare point, uncompressed, compressed, or hybrid, as aws-lc-rs does.
        Ours::Ecdsa(..) => spki(key),
        // aws-lc-rs ignores a `SubjectPublicKeyInfo`'s parameters, and
        // bytes after the key.
        Ours::Rsa(_) => spki_parameters(key) || trailing(key),
        // aws-lc-rs also takes a `SubjectPublicKeyInfo`, any length but 32,
        // and rind refuses a key of small order, under which signatures
        // nobody made verify.
        Ours::Ed25519 => match <[u8; 32]>::try_from(key) {
            Ok(key) => oracle::ed25519_small_order(&key),
            Err(_) => true,
        },
        // aws-lc-rs also takes a `SubjectPublicKeyInfo`; rind takes only the
        // raw key, of which any bytes of its length are one.
        Ours::MlDsa44 => key.len() != 1312,
        Ours::MlDsa65 => key.len() != 1952,
        Ours::MlDsa87 => key.len() != 2592,
    }
}
