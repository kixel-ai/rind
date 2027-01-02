// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! A public key's `SubjectPublicKeyInfo` (RFC 5280), which names its
//! algorithm.

use super::asn1::der::{self, Algorithm};
use super::asn1::{self, Tag};
use crate::error::{Error, KeyFormatError};

/// Decodes a `SubjectPublicKeyInfo` naming one of `algorithms` with
/// `parameters`, and returns the key it holds.
pub(crate) fn decode<'a>(
    der: &'a [u8],
    algorithms: &[&asn1::ObjectId],
    parameters: Option<asn1::Any<'_>>,
) -> Result<&'a [u8], Error> {
    let (algorithm, key) = match parse(der) {
        Ok(spki) => spki,
        Err(e) => return Err(KeyFormatError::Asn1(e).into()),
    };
    if !algorithm.oid.is_one_of(algorithms) || !asn1::same_any(algorithm.parameters, parameters).1 {
        return Err(KeyFormatError::MismatchedSpkiAlgorithm.into());
    }
    Ok(key)
}

/// Decodes a point whose SPKI names this EC curve. Keep ASN.1 parameter
/// construction with the DER decoders for the shared Aeneas translation.
pub(crate) fn decode_ec_point(der: &[u8], curve: asn1::ObjectId) -> Result<&[u8], Error> {
    let parameters = Some(asn1::Any::ObjectId(curve));
    decode(der, &[&asn1::oid::id_ecPublicKey], parameters)
}

/// The algorithm and key of any `SubjectPublicKeyInfo`, checking only its
/// syntax.
pub(crate) fn parse(der: &[u8]) -> Result<(Algorithm<'_>, &[u8]), asn1::Error> {
    let (body, after) = der::read_seq(der)?;
    let (algorithm, rest) = der::read_algorithm(body)?;
    let (key, rest) = der::read_bit_string(Tag::BIT_STRING, rest)?;
    der::end(rest)?;
    der::end(after)?;
    Ok((algorithm, key))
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
    let algorithm = Algorithm {
        oid: algorithm.clone(),
        parameters,
    };
    match write(algorithm, key, output) {
        Ok(len) => output.get(..len).ok_or(Error::WrongLength),
        Err(_) => Err(Error::WrongLength),
    }
}

fn write(algorithm: Algorithm<'_>, key: &[u8], out: &mut [u8]) -> Result<usize, asn1::Error> {
    let (algorithm, body_len) = der::algorithm_body_len(algorithm);
    let len = asn1::encoded_length_for(body_len).saturating_add(der::bit_string_len(key.len()));
    let pos = der::write_seq(out, 0, len)?;
    let pos = der::write_algorithm(out, pos, algorithm, body_len)?;
    der::write_bit_string(out, pos, Tag::BIT_STRING, key)
}

#[cfg(test)]
mod test;
