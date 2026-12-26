// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! A public key's `SubjectPublicKeyInfo` (RFC 5280), which names its
//! algorithm.

use super::asn1::{self, Type, pkix};
use crate::error::{Error, KeyFormatError};

/// Decodes a `SubjectPublicKeyInfo` naming one of `algorithms` with
/// `parameters`, and returns the key it holds.
pub(crate) fn decode<'a>(
    der: &'a [u8],
    algorithms: &[&asn1::ObjectId],
    parameters: Option<asn1::Any<'_>>,
) -> Result<&'a [u8], Error> {
    let spki: pkix::SubjectPublicKeyInfo<'_> = asn1::decode_key(der)?;
    if !spki.algorithm.algorithm.is_one_of(algorithms)
        || !asn1::same_any(spki.algorithm.parameters, parameters).1
    {
        return Err(KeyFormatError::MismatchedSpkiAlgorithm.into());
    }
    Ok(spki.subjectPublicKey.as_octets())
}

/// Decodes the `SubjectPublicKeyInfo` of a key on the elliptic curve `curve`
/// (RFC 5480), and returns the point it holds.
///
/// It takes the curve's OID rather than an [`asn1::Any`], a type `proofs/`
/// translates only beside the decoders.
pub(crate) fn decode_ec_point(der: &[u8], curve: asn1::ObjectId) -> Result<&[u8], Error> {
    let parameters = Some(asn1::Any::ObjectId(curve));
    decode(der, &[&asn1::oid::id_ecPublicKey], parameters)
}

/// Encodes `key` as a `SubjectPublicKeyInfo` naming `algorithm` with
/// `parameters`.
///
/// The encoding is written to the start of `output`, and the used span is
/// returned. [`Error::WrongLength`] is returned if `output` is too short.
pub(crate) fn encode<'a>(
    key: &[u8],
    algorithm: &asn1::ObjectId,
    parameters: Option<asn1::Any<'_>>,
    output: &'a mut [u8],
) -> Result<&'a [u8], Error> {
    let spki = pkix::SubjectPublicKeyInfo {
        algorithm: pkix::AlgorithmIdentifier {
            algorithm: algorithm.clone(),
            parameters,
        },
        subjectPublicKey: asn1::BitString::new(key),
    };
    let len = spki.encode(output, 0).map_err(|_| Error::WrongLength)?;
    output.get(..len).ok_or(Error::WrongLength)
}
