// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! DER (X.690) as plain functions over byte slices.
//!
//! Each `read_*` takes one value off the front of its input and returns it
//! with the bytes after it. Each `write_*` writes one value at a position of
//! its output and returns the position after it.
//!
//! This is the whole of the translated path of the containers built on it,
//! so it keeps to what Aeneas carries: no macros, traits, closures, or
//! `Debug` impls.

use super::{
    Any, BitString, Error, Integer, Null, ObjectId, OctetString, Tag, append, begin,
    encoded_length_for,
};

/// An `AlgorithmIdentifier` (RFC 5280).
pub(crate) struct Algorithm<'a> {
    pub(crate) oid: ObjectId,
    pub(crate) parameters: Option<Any<'a>>,
}

/// Reads a length below 65536 in its shortest form.
pub(super) fn read_len(input: &[u8]) -> Result<(usize, &[u8]), Error> {
    let (&first, rest) = input.split_first().ok_or(Error::UnexpectedEof)?;
    match first {
        0x00..=0x7f => Ok((first as usize, rest)),
        0x81 => {
            let (&len, rest) = rest.split_first().ok_or(Error::UnexpectedEof)?;
            if len < 0x80 {
                return Err(Error::NonCanonicalEncoding);
            }
            Ok((len as usize, rest))
        }
        0x82 => {
            let (&msb, rest) = rest.split_first().ok_or(Error::UnexpectedEof)?;
            let (&lsb, rest) = rest.split_first().ok_or(Error::UnexpectedEof)?;
            let len = ((msb as usize) << 8) | lsb as usize;
            if len < 0x100 {
                return Err(Error::NonCanonicalEncoding);
            }
            Ok((len, rest))
        }
        _ => Err(Error::UnsupportedLargeObjectLength),
    }
}

/// Reads a value tagged `tag`, returning its contents.
pub(crate) fn read_tlv(tag: u8, input: &[u8]) -> Result<(&[u8], &[u8]), Error> {
    let (&found, rest) = input.split_first().ok_or(Error::UnexpectedEof)?;
    if found != tag {
        return Err(Error::UnexpectedTag);
    }
    let (len, rest) = read_len(rest)?;
    let contents = rest.get(..len).ok_or(Error::UnexpectedEof)?;
    let (_, rest) = rest.split_at(len);
    Ok((contents, rest))
}

/// Refuses anything left over.
pub(crate) fn end(rest: &[u8]) -> Result<(), Error> {
    if rest.is_empty() {
        Ok(())
    } else {
        Err(Error::UnexpectedTrailingData)
    }
}

pub(crate) fn read_seq(input: &[u8]) -> Result<(&[u8], &[u8]), Error> {
    read_tlv(Tag::SEQUENCE, input)
}

pub(crate) fn read_octet_string(input: &[u8]) -> Result<(&[u8], &[u8]), Error> {
    read_tlv(Tag::OCTET_STRING, input)
}

/// Reads a BIT STRING of whole bytes, tagged `tag`.
pub(crate) fn read_bit_string(tag: u8, input: &[u8]) -> Result<(&[u8], &[u8]), Error> {
    let (contents, rest) = read_tlv(tag, input)?;
    let (&unused, octets) = contents.split_first().ok_or(Error::UnexpectedEof)?;
    if unused != 0 {
        return Err(Error::UnhandledBitString);
    }
    Ok((octets, rest))
}

/// The octet that extends the sign of `octet`, which X.690 8.3.2 forbids
/// before it.
fn sign_octet(octet: u8) -> u8 {
    if octet < 0x80 { 0x00 } else { 0xff }
}

/// Reads a public INTEGER, returning its two's complement: it branches on
/// the value, so a private key's integers go through [`Integer`] instead.
pub(crate) fn read_int(input: &[u8]) -> Result<(&[u8], &[u8]), Error> {
    let (contents, rest) = read_tlv(Tag::INTEGER, input)?;
    let (&first, tail) = contents.split_first().ok_or(Error::IntegerOutOfRange)?;
    if let Some(&second) = tail.first()
        && first == sign_octet(second)
    {
        return Err(Error::IntegerOutOfRange);
    }
    Ok((contents, rest))
}

pub(crate) fn read_oid(input: &[u8]) -> Result<(ObjectId, &[u8]), Error> {
    let (contents, rest) = read_tlv(Tag::OBJECT_ID, input)?;
    Ok((ObjectId::from_contents(contents)?, rest))
}

/// Reads a value of any type [`Any`] holds.
fn read_any(input: &[u8]) -> Result<(Any<'_>, &[u8]), Error> {
    let (&tag, _) = input.split_first().ok_or(Error::UnexpectedEof)?;
    match tag {
        Tag::NULL => {
            let (contents, rest) = read_tlv(Tag::NULL, input)?;
            if !contents.is_empty() {
                return Err(Error::IllegalNull);
            }
            Ok((Any::Null(Null), rest))
        }
        Tag::INTEGER => {
            let (twos_complement, rest) = read_int(input)?;
            Ok((Any::Integer(Integer { twos_complement }), rest))
        }
        Tag::OCTET_STRING => {
            let (octets, rest) = read_octet_string(input)?;
            Ok((Any::OctetString(OctetString { octets }), rest))
        }
        Tag::BIT_STRING => {
            let (octets, rest) = read_bit_string(Tag::BIT_STRING, input)?;
            Ok((Any::BitString(BitString { octets }), rest))
        }
        Tag::OBJECT_ID => {
            let (oid, rest) = read_oid(input)?;
            Ok((Any::ObjectId(oid), rest))
        }
        _ => Err(Error::UnexpectedTag),
    }
}

pub(crate) fn read_algorithm(input: &[u8]) -> Result<(Algorithm<'_>, &[u8]), Error> {
    let (body, after) = read_seq(input)?;
    let (oid, rest) = read_oid(body)?;
    if rest.is_empty() {
        return Ok((
            Algorithm {
                oid,
                parameters: None,
            },
            after,
        ));
    }
    let (parameters, rest) = read_any(rest)?;
    end(rest)?;
    Ok((
        Algorithm {
            oid,
            parameters: Some(parameters),
        },
        after,
    ))
}

/// Writes a value of `contents` tagged `tag`.
pub(crate) fn write_tlv(
    out: &mut [u8],
    pos: usize,
    tag: u8,
    contents: &[u8],
) -> Result<usize, Error> {
    let pos = begin(out, pos, Tag(tag), contents.len())?;
    append(out, pos, contents)
}

/// Writes the header of a SEQUENCE of `len` bytes, which the caller writes
/// next.
pub(crate) fn write_seq(out: &mut [u8], pos: usize, len: usize) -> Result<usize, Error> {
    begin(out, pos, Tag(Tag::SEQUENCE), len)
}

pub(crate) fn write_octet_string(
    out: &mut [u8],
    pos: usize,
    octets: &[u8],
) -> Result<usize, Error> {
    write_tlv(out, pos, Tag::OCTET_STRING, octets)
}

/// Writes a BIT STRING of whole bytes, tagged `tag`.
pub(crate) fn write_bit_string(
    out: &mut [u8],
    pos: usize,
    tag: u8,
    octets: &[u8],
) -> Result<usize, Error> {
    let pos = begin(out, pos, Tag(tag), octets.len().saturating_add(1))?;
    let pos = append(out, pos, &[0])?;
    append(out, pos, octets)
}

/// The encoded length of a BIT STRING of `len` whole bytes.
pub(crate) fn bit_string_len(len: usize) -> usize {
    encoded_length_for(len.saturating_add(1))
}

/// `any` and its encoded length. By value, and handed back, since Aeneas
/// cannot match through a borrow of what itself borrows, as `same_any` says.
fn any_len(any: Any<'_>) -> (Any<'_>, usize) {
    match any {
        Any::Null(a) => (Any::Null(a), encoded_length_for(0)),
        Any::Integer(a) => {
            let len = encoded_length_for(a.twos_complement.len());
            (Any::Integer(a), len)
        }
        Any::OctetString(a) => {
            let len = encoded_length_for(a.octets.len());
            (Any::OctetString(a), len)
        }
        Any::BitString(a) => {
            let len = bit_string_len(a.octets.len());
            (Any::BitString(a), len)
        }
        Any::ObjectId(a) => {
            let len = encoded_length_for(a.used);
            (Any::ObjectId(a), len)
        }
    }
}

fn write_any(out: &mut [u8], pos: usize, any: Any<'_>) -> Result<usize, Error> {
    match any {
        Any::Null(_) => write_tlv(out, pos, Tag::NULL, &[]),
        Any::Integer(a) => write_tlv(out, pos, Tag::INTEGER, a.twos_complement),
        Any::OctetString(a) => write_octet_string(out, pos, a.octets),
        Any::BitString(a) => write_bit_string(out, pos, Tag::BIT_STRING, a.octets),
        Any::ObjectId(a) => write_tlv(out, pos, Tag::OBJECT_ID, a.as_ref()),
    }
}

/// `algorithm`, handed back as `any_len` does, and its contents' length.
pub(crate) fn algorithm_body_len(algorithm: Algorithm<'_>) -> (Algorithm<'_>, usize) {
    let Algorithm { oid, parameters } = algorithm;
    let len = encoded_length_for(oid.used);
    match parameters {
        None => {
            let parameters = None;
            (Algorithm { oid, parameters }, len)
        }
        Some(any) => {
            let (any, any_len) = any_len(any);
            let parameters = Some(any);
            (Algorithm { oid, parameters }, len.saturating_add(any_len))
        }
    }
}

/// Writes `algorithm`, whose contents are `body_len` bytes.
pub(crate) fn write_algorithm(
    out: &mut [u8],
    pos: usize,
    algorithm: Algorithm<'_>,
    body_len: usize,
) -> Result<usize, Error> {
    let pos = write_seq(out, pos, body_len)?;
    let pos = write_tlv(out, pos, Tag::OBJECT_ID, algorithm.oid.as_ref())?;
    match algorithm.parameters {
        None => Ok(pos),
        Some(any) => write_any(out, pos, any),
    }
}
