// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! PKCS#8 private keys, RFC 5958's `OneAsymmetricKey`.

use super::asn1::der::{self, Algorithm};
use super::asn1::{self, Tag};
use crate::error::{Error, KeyFormatError};

/// The `[0] IMPLICIT SET OF` attributes, and the `[1] IMPLICIT BIT STRING`
/// public key.
const ATTRIBUTES: u8 = Tag::CONTEXT_SPECIFIC | Tag::CONSTRUCTED;
const PUBLIC_KEY: u8 = Tag::CONTEXT_SPECIFIC | 1;

pub(crate) struct Key<'a> {
    /// Whether this is a v2 document, the only version with a `publicKey`.
    v2: bool,
    pub(crate) algorithm: Algorithm<'a>,
    private_key: &'a [u8],
    public_key: Option<&'a [u8]>,
}

/// RFC 8410 wraps the seed or scalar in a second OCTET STRING.
pub(crate) fn decode_curve<'a>(
    der: &'a [u8],
    oid: &asn1::ObjectId,
) -> Result<(&'a [u8], Option<&'a [u8]>), Error> {
    let (private, public) = Key::decode(der, &[oid], None)?.into_parts();
    match read_curve_private_key(private) {
        Ok(key) => Ok((key, public)),
        Err(e) => Err(KeyFormatError::Asn1(e).into()),
    }
}

/// Writes the encoding [`decode_curve`] reads, of a 32-byte seed or scalar:
/// v2 if there is a public key, else v1. Returns the used prefix of `output`.
pub(crate) fn encode_curve<'a>(
    key: &[u8],
    public: Option<&[u8]>,
    oid: &asn1::ObjectId,
    output: &'a mut [u8],
) -> Result<&'a mut [u8], Error> {
    let mut wrapped = [0u8; 34];
    match der::write_octet_string(&mut wrapped, 0, key) {
        Ok(34) => Key::construct(&wrapped, public, oid.clone(), None).encode(output),
        _ => Err(Error::WrongLength),
    }
}

fn read_curve_private_key(private: &[u8]) -> Result<&[u8], asn1::Error> {
    let (key, rest) = der::read_octet_string(private)?;
    der::end(rest)?;
    Ok(key)
}

/// Reads the version, returning whether it is v2.
fn read_version(input: &[u8]) -> Result<(bool, &[u8]), asn1::Error> {
    let (version, rest) = der::read_int(input)?;
    let (&first, more) = version
        .split_first()
        .ok_or(asn1::Error::UnhandledEnumValue)?;
    if first > 1 || !more.is_empty() {
        return Err(asn1::Error::UnhandledEnumValue);
    }
    Ok((first == 1, rest))
}

/// Skips any `attributes`.
fn skip_attributes(input: &[u8]) -> Result<&[u8], asn1::Error> {
    if let Some(&tag) = input.first()
        && tag == ATTRIBUTES
    {
        let (_, rest) = der::read_tlv(ATTRIBUTES, input)?;
        return Ok(rest);
    }
    Ok(input)
}

/// Reads the `publicKey` that ends a document, if there is one.
fn read_public_key(input: &[u8]) -> Result<Option<&[u8]>, asn1::Error> {
    match input.first() {
        None => return Ok(None),
        Some(&tag) => {
            if tag != PUBLIC_KEY {
                return Err(asn1::Error::UnexpectedTrailingData);
            }
        }
    }
    let (key, rest) = der::read_bit_string(PUBLIC_KEY, input)?;
    der::end(rest)?;
    Ok(Some(key))
}

fn read(der: &[u8]) -> Result<Key<'_>, asn1::Error> {
    let (body, after) = der::read_seq(der)?;
    let (v2, rest) = read_version(body)?;
    let (algorithm, rest) = der::read_algorithm(rest)?;
    let (private_key, rest) = der::read_octet_string(rest)?;
    let rest = skip_attributes(rest)?;
    let public_key = read_public_key(rest)?;
    der::end(after)?;
    Ok(Key {
        v2,
        algorithm,
        private_key,
        public_key,
    })
}

impl<'a> Key<'a> {
    /// Decodes a document of any algorithm, checking only its syntax.
    pub(crate) fn parse(der: &'a [u8]) -> Result<Self, Error> {
        match read(der) {
            Ok(key) => Ok(key),
            Err(e) => Err(KeyFormatError::Asn1(e).into()),
        }
    }

    /// Helper for decoding PKCS#8 key encodings.
    ///
    /// This decodes the given slice as a whole `OneAsymmetricKey`, and then:
    ///
    /// - refuses a publicKey field in a v1 document; a v2 document may omit it,
    ///   as RFC 5958 allows and aws-lc takes,
    /// - ensures the key algorithm is one of `algorithms`,
    /// - ensures the parameters are `parameters`.
    ///
    /// Any `attributes` are skipped, as aws-lc and ring do.
    ///
    /// The caller must then validate and process the private key.
    ///
    /// The caller may also validate and cross-check any supplied public key
    /// against the public key calculated from the private key.
    pub(crate) fn decode(
        slice: &'a [u8],
        algorithms: &[&asn1::ObjectId],
        parameters: Option<asn1::Any<'_>>,
    ) -> Result<Self, Error> {
        let mut key = Self::parse(slice)?;

        if !key.v2 && key.public_key.is_some() {
            return Err(KeyFormatError::UnsupportedPkcs8Version.into());
        }

        if !key.algorithm.oid.is_one_of(algorithms) {
            return Err(KeyFormatError::MismatchedPkcs8Algorithm.into());
        }

        let (found, same) = asn1::same_any(key.algorithm.parameters, parameters);
        key.algorithm.parameters = found;
        if !same {
            return Err(KeyFormatError::MismatchedPkcs8Parameters.into());
        }

        Ok(key)
    }

    /// Construct a PKCS#8 key encoding.
    ///
    /// If `public_key_encoding` is given, it is the bytes in the
    /// `publicKey` BIT STRING and a PKCS#8 v2 object is returned.
    /// Otherwise, a PKCS#8 v1 object is returned.
    pub(crate) fn construct(
        private_key_encoding: &'a [u8],
        public_key_encoding: Option<&'a [u8]>,
        algorithm: asn1::ObjectId,
        parameters: Option<asn1::Any<'a>>,
    ) -> Self {
        Self {
            v2: public_key_encoding.is_some(),
            algorithm: Algorithm {
                oid: algorithm,
                parameters,
            },
            private_key: private_key_encoding,
            public_key: public_key_encoding,
        }
    }

    /// Writes the encoding into `output`, returning the used prefix.
    pub(crate) fn encode(self, output: &mut [u8]) -> Result<&mut [u8], Error> {
        match self.write(output) {
            // A `match`, since Aeneas's `ok_or` carries no mutable borrow.
            Ok(len) => match output.get_mut(..len) {
                Some(used) => Ok(used),
                None => Err(Error::WrongLength),
            },
            Err(_) => Err(Error::WrongLength),
        }
    }

    /// Writes the encoding, without `attributes`, which rind never has.
    ///
    /// By value, as Aeneas cannot match on `public_key` through a borrow.
    fn write(self, out: &mut [u8]) -> Result<usize, asn1::Error> {
        let public_len = match self.public_key {
            None => 0,
            Some(key) => der::bit_string_len(key.len()),
        };
        let (algorithm, body_len) = der::algorithm_body_len(self.algorithm);
        // The version's three bytes, then the rest.
        let len = 3usize
            .saturating_add(asn1::encoded_length_for(body_len))
            .saturating_add(asn1::encoded_length_for(self.private_key.len()))
            .saturating_add(public_len);
        let pos = der::write_seq(out, 0, len)?;
        let pos = der::write_tlv(out, pos, Tag::INTEGER, &[u8::from(self.v2)])?;
        let pos = der::write_algorithm(out, pos, algorithm, body_len)?;
        let pos = der::write_octet_string(out, pos, self.private_key)?;
        match self.public_key {
            None => Ok(pos),
            Some(key) => der::write_bit_string(out, pos, PUBLIC_KEY, key),
        }
    }

    /// Returns the `privateKey` body of a document without a public key.
    ///
    /// For key types whose v2 public key the caller does not check, which
    /// aws-lc-rs refuses for ECDSA and RSA.
    pub(crate) fn v1_private_key(&self) -> Result<&'a [u8], Error> {
        match self.public_key {
            Some(_) => Err(KeyFormatError::UnsupportedPkcs8Version.into()),
            None => Ok(self.private_key),
        }
    }

    /// The bodies of the `privateKey` `OCTET STRING` and of any `publicKey`
    /// `BIT STRING`, which the caller decodes as the algorithm's own types.
    pub(crate) fn into_parts(self) -> (&'a [u8], Option<&'a [u8]>) {
        (self.private_key, self.public_key)
    }
}

#[cfg(test)]
mod test;
