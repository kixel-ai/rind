//! Why aws-lc-rs would refuse a key rind refused. rind gives its reason only
//! as text, and aws-lc-rs's depends on what the key is: a well-formed key of
//! another algorithm or size is not named as a malformed one is.
//!
//! This reads identifiers and public parameters. A malformed key of another
//! algorithm or size may still be named for that algorithm or size. For an
//! ML-DSA parameter-set mismatch, rind also checks the private key.

use crate::error::KeyRejected;
use crate::spki::{Curve, ID_EC_PUBLIC_KEY, ID_X25519, P256, P384, P521, der, unsigned};

/// What an encoded key says it is.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    /// RSA, with a modulus of this many bits.
    Rsa(usize),
    /// RSA for RSASSA-PSS alone.
    RsaPss,
    /// A key on the curve this OID names.
    Ec(&'static [u8]),
    Ed25519,
    X25519,
    /// ML-DSA, by the last byte of its parameter set's OID.
    MlDsa(u8),
    /// ML-KEM.
    MlKem,
}

/// The kind of key a caller asked for.
#[derive(Clone, Copy)]
pub(crate) enum Wanted {
    /// RSA, with a modulus of at least this many bits.
    Rsa(usize),
    Curve(&'static Curve),
    Ed25519,
    /// ML-DSA, by the last byte of the parameter set's OID.
    MlDsa(u8),
}

/// Why aws-lc-rs refuses `pkcs8`, where it wants the key `wanted`.
pub(crate) fn pkcs8(wanted: Wanted, pkcs8: &[u8]) -> KeyRejected {
    // EVP_parse_private_key ignores trailing bytes. Give rind just the
    // document when checking an ML-DSA key for another parameter set.
    let Some((info, rest)) = der(0x30, pkcs8) else {
        return KeyRejected::invalid_encoding();
    };
    match (wanted, private_kind(info)) {
        (Wanted::MlDsa(wanted), Some(Kind::MlDsa(set))) => {
            let document = pkcs8.get(..pkcs8.len().saturating_sub(rest.len()));
            if wanted != set && document.is_some_and(|doc| crate::pqdsa::valid_pkcs8(set, doc)) {
                KeyRejected::unspecified()
            } else {
                KeyRejected::invalid_encoding()
            }
        }
        (wanted, kind) => refusal(wanted, kind),
    }
}

/// Why aws-lc-rs refuses `spki`, where it wants the key `wanted`.
pub(crate) fn spki(wanted: Wanted, spki: &[u8]) -> KeyRejected {
    refusal(wanted, public_kind(spki))
}

fn refusal(wanted: Wanted, kind: Option<Kind>) -> KeyRejected {
    match (wanted, kind) {
        (_, None) | (Wanted::Ed25519, Some(Kind::Ed25519)) => KeyRejected::invalid_encoding(),
        (Wanted::Rsa(min_bits), Some(Kind::Rsa(bits))) => {
            rsa_size(min_bits, bits).unwrap_or_else(KeyRejected::invalid_encoding)
        }
        (Wanted::Curve(curve), Some(Kind::Ec(oid))) if curve.oid == oid => {
            KeyRejected::invalid_encoding()
        }
        _ => KeyRejected::wrong_algorithm(),
    }
}

/// Why aws-lc-rs refuses `input`, PKCS#8 or a SEC1 `ECPrivateKey`, where it
/// wants a key on `curve`: any key but a PKCS#8 one of another curve fails as
/// SEC1, which it gives no reason for.
pub(crate) fn ec_private(curve: &Curve, input: &[u8]) -> KeyRejected {
    match der(0x30, input).and_then(|(info, _)| private_kind(info)) {
        Some(Kind::Ec(oid)) if oid != curve.oid => KeyRejected::wrong_algorithm(),
        _ => KeyRejected::unexpected_error(),
    }
}

/// Why aws-lc-rs refuses `key`, a `SubjectPublicKeyInfo` or a point, where it
/// wants a key on `curve`: any key but an encoded one of another curve fails
/// as a point.
pub(crate) fn ec_public(curve: &Curve, key: &[u8]) -> KeyRejected {
    match public_kind(key) {
        Some(Kind::Ec(oid)) if oid != curve.oid => KeyRejected::wrong_algorithm(),
        _ => KeyRejected::invalid_encoding(),
    }
}

/// Why aws-lc-rs refuses the PKCS#1 `RSAPrivateKey` `der`.
/// `RSA_parse_private_key` checks the CRT values while decoding. A mismatch
/// fails the parse (`UnexpectedError`). Only `from_components` checks them
/// separately and reports `InconsistentComponents`.
pub(crate) fn pkcs1_private(der: &[u8]) -> KeyRejected {
    rsa_private(der)
        .and_then(|(bits, _)| rsa_size(2048, bits))
        .unwrap_or_else(KeyRejected::unexpected_error)
}

/// Why aws-lc-rs refuses an RSA private key's integers, of which `n` and `e`
/// are the public ones.
pub(crate) fn rsa_components(n: &[u8], e: &[u8]) -> KeyRejected {
    if matches!(n, [] | [0, ..]) || matches!(e, [] | [0, ..]) {
        return KeyRejected::invalid_encoding();
    }
    rsa_bits(n, e)
        .and_then(|bits| rsa_size(2048, bits))
        .unwrap_or_else(KeyRejected::inconsistent_components)
}

/// Refuses a modulus outside `min_bits` to 8192 bits.
pub(crate) fn rsa_size(min_bits: usize, bits: usize) -> Option<KeyRejected> {
    if bits < min_bits {
        Some(KeyRejected::too_small())
    } else if bits > 8192 {
        Some(KeyRejected::too_large())
    } else {
        None
    }
}

/// The last bytes of the ML-DSA parameter sets' OIDs, each with the lengths
/// of its public key and its expanded private key.
const ML_DSA: [(u8, usize, usize); 3] = [(17, 1312, 2560), (18, 1952, 4032), (19, 2592, 4896)];

/// The key in the contents of a PKCS#8 sequence, version 1 or 2.
fn private_kind(info: &[u8]) -> Option<Kind> {
    let ([version @ 0..=1], info) = der(0x02, info)? else {
        return None;
    };
    let (algorithm, info) = der(0x30, info)?;
    let (key, info) = der(0x04, info)?;
    // The attributes, then a public key, which only version 2 has.
    let info = der(0xa0, info).map_or(info, |(_, rest)| rest);
    let public = match info {
        [] => false,
        _ if *version == 1 => matches!(der(0x81, info)?, (_, [])).then_some(true)?,
        _ => return None,
    };

    let (kind, parameters) = algorithm_kind(algorithm)?;
    let well_formed = match kind {
        Kind::Rsa(_) => {
            let (bits, []) = rsa_private(key)? else {
                return None;
            };
            return (!public && parameters == NULL).then_some(Kind::Rsa(bits));
        }
        Kind::RsaPss => matches!(rsa_private(key)?, (_, [])),
        Kind::Ec(_) => {
            let (sec1, []) = der(0x30, key)? else {
                return None;
            };
            let ([1], sec1) = der(0x02, sec1)? else {
                return None;
            };
            !public && der(0x04, sec1).is_some()
        }
        Kind::Ed25519 | Kind::X25519 => {
            matches!(der(0x04, key)?, (seed, []) if seed.len() == 32)
        }
        Kind::MlDsa(set) => ML_DSA.iter().any(|&(id, _, expanded_len)| {
            id == set
                && (is(0x80, 32, key) || is(0x04, expanded_len, key) || {
                    let both = der(0x30, key).and_then(|(both, _)| der(0x04, both));
                    both.is_some_and(|(seed, rest)| {
                        seed.len() == 32 && is(0x04, expanded_len, rest)
                    })
                })
        }),
        Kind::MlKem => is(0x80, 64, key) || der(0x04, key).is_some(),
    };
    well_formed.then_some(kind)
}

/// Whether `input` is exactly one element tagged `tag` of `len` bytes.
fn is(tag: u8, len: usize, input: &[u8]) -> bool {
    matches!(der(tag, input), Some((contents, [])) if contents.len() == len)
}

/// The key in a `SubjectPublicKeyInfo`, ignoring any bytes after it, as
/// `EVP_parse_public_key` does.
fn public_kind(spki: &[u8]) -> Option<Kind> {
    let (spki, _) = der(0x30, spki)?;
    let (algorithm, rest) = der(0x30, spki)?;
    let ([0, key @ ..], []) = der(0x03, rest)? else {
        return None;
    };
    let (kind, _) = algorithm_kind(algorithm)?;
    let well_formed = match kind {
        // aws-lc-rs takes a key for RSASSA-PSS alone as any RSA public key.
        Kind::Rsa(_) | Kind::RsaPss => return rsa_public(key).map(Kind::Rsa),
        Kind::Ec(_) => matches!(key, [0x02..=0x04 | 0x06 | 0x07, _, ..]),
        Kind::Ed25519 | Kind::X25519 => key.len() == 32,
        Kind::MlDsa(set) => ML_DSA
            .iter()
            .any(|&(id, len, _)| id == set && key.len() == len),
        Kind::MlKem => matches!(key.len(), 800 | 1184 | 1568),
    };
    well_formed.then_some(kind)
}

/// DER's `NULL`.
const NULL: &[u8] = &[0x05, 0x00];

/// The key an `AlgorithmIdentifier`'s contents name, and its parameters,
/// which are checked but for RSA's. An RSA key's size is yet to be read.
fn algorithm_kind(algorithm: &[u8]) -> Option<(Kind, &[u8])> {
    /// 1.2.840.113549.1.1, `pkcs-1`.
    const PKCS_1: [u8; 8] = [0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01];
    /// 2.5.8.1.1, X.509's `id-ea-rsa`.
    const ID_EA_RSA: &[u8] = &[0x55, 0x08, 0x01, 0x01];
    /// 1.3.101.112, `id-Ed25519`.
    const ID_ED25519: &[u8] = &[0x2b, 0x65, 0x70];
    /// 2.16.840.1.101.3.4, `nistAlgorithms`.
    const NIST: [u8; 7] = [0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04];

    let (oid, parameters) = der(0x06, algorithm)?;
    let kind = match oid {
        ID_EA_RSA => Kind::Rsa(0),
        ID_EC_PUBLIC_KEY => Kind::Ec(curve(parameters)?),
        ID_ED25519 => Kind::Ed25519,
        ID_X25519 => Kind::X25519,
        _ => match (oid.split_last_chunk::<2>(), oid.split_last()) {
            (_, Some((1 | 7, arc))) if arc == PKCS_1 => Kind::Rsa(0),
            (_, Some((10, arc))) if arc == PKCS_1 => Kind::RsaPss,
            (Some((arc, &[3, set @ 17..=19])), _) if arc == NIST => Kind::MlDsa(set),
            (Some((arc, &[4, 1..=3])), _) if arc == NIST => Kind::MlKem,
            _ => return None,
        },
    };
    let without_parameters = matches!(
        kind,
        Kind::Ed25519 | Kind::X25519 | Kind::MlDsa(_) | Kind::MlKem
    );
    (!without_parameters || parameters.is_empty()).then_some((kind, parameters))
}

/// The OID of the curve `parameters` name, of those AWS-LC knows.
fn curve(parameters: &[u8]) -> Option<&'static [u8]> {
    /// 1.3.132.0.33, `secp224r1`, and 1.3.132.0.10, `secp256k1`, which rind
    /// lacks.
    const OTHERS: [&[u8]; 2] = [
        &[0x2b, 0x81, 0x04, 0x00, 0x21],
        &[0x2b, 0x81, 0x04, 0x00, 0x0a],
    ];

    [&P256, &P384, &P521]
        .into_iter()
        .find(|curve| curve.named_by(parameters))
        .map(|curve| curve.oid)
        .or_else(|| {
            let (oid, []) = der(0x06, parameters)? else {
                return None;
            };
            OTHERS.into_iter().find(|&other| other == oid)
        })
}

/// The modulus's size in the PKCS#1 `RSAPrivateKey` that starts `input`, if
/// its public integers are sound, and the bytes after the key.
fn rsa_private(input: &[u8]) -> Option<(usize, &[u8])> {
    let (key, rest) = der(0x30, input)?;
    let ([0], key) = der(0x02, key)? else {
        return None;
    };
    let (n, key) = der(0x02, key)?;
    let (e, _) = der(0x02, key)?;
    Some((rsa_bits(unsigned(n)?, unsigned(e)?)?, rest))
}

/// As [`rsa_private`], of a PKCS#1 `RSAPublicKey` alone.
fn rsa_public(input: &[u8]) -> Option<usize> {
    let (key, []) = der(0x30, input)? else {
        return None;
    };
    let (n, key) = der(0x02, key)?;
    let (e, []) = der(0x02, key)? else {
        return None;
    };
    rsa_bits(unsigned(n)?, unsigned(e)?)
}

/// The modulus's size, if AWS-LC's `is_public_component_of_rsa_key_good`
/// takes the magnitudes `n` and `e`: `n` is odd and at most 16384 bits, and
/// `e` is odd, over 1, and at most 33 bits.
fn rsa_bits(n: &[u8], e: &[u8]) -> Option<usize> {
    let odd = |x: &[u8]| x.last().is_some_and(|last| last & 1 == 1);
    let bits = crate::der::bits(n);
    let sound = odd(n) && bits <= 16384 && odd(e) && (2..=33).contains(&crate::der::bits(e));
    sound.then_some(bits)
}
