// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

macro_rules! asn1_oid_indices {
    ([$($accum:tt)*] -> ) => { [ $($accum,)* ] };
    ([$($accum:tt)*] -> $name:ident ($val:literal) $($rest:tt)*) => { asn1_oid_indices!([$($accum)* $val] -> $($rest)*) };
    ([$($accum:tt)*] -> $val:literal $($rest:tt)*) => { asn1_oid_indices!([$($accum)* $val] ->  $($rest)*) };
}

macro_rules! asn1_oid {
    ($name:ident OBJECT IDENTIFIER ::= { $( $item:tt )+ }) => {
        pub(crate) static $name: crate::high::asn1::ObjectId = crate::high::asn1::ObjectId::from_path(&asn1_oid_indices!( [] -> $( $item )+));
    }
}

/// A value of one of the types an algorithm's parameters may have.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Any<'a> {
    Null,
    /// Its two's complement.
    Integer(&'a [u8]),
    OctetString(&'a [u8]),
    /// Of whole bytes.
    BitString(&'a [u8]),
    ObjectId(ObjectId),
}

/// `found`, and whether it equals `expected` as `==` says. Both are taken by
/// value, and `found` handed back, since Aeneas cannot translate `Any`'s
/// derived `PartialEq`, which reads the slices both sides borrow through a
/// borrow of each (UPSTREAM.md, "Aeneas cannot translate several kinds of
/// Rust"); the decoders compare parameters through this, which `proofs/`
/// proves key loading over. The match on `found` lists every variant, so a
/// new one fails to compile here until it is compared.
pub(crate) fn same_any<'a>(
    found: Option<Any<'a>>,
    expected: Option<Any<'_>>,
) -> (Option<Any<'a>>, bool) {
    match found {
        None => match expected {
            None => (None, true),
            Some(_) => (None, false),
        },
        Some(Any::Null) => (Some(Any::Null), matches!(expected, Some(Any::Null))),
        Some(Any::Integer(a)) => {
            let same = match expected {
                Some(Any::Integer(b)) => *a == *b,
                _ => false,
            };
            (Some(Any::Integer(a)), same)
        }
        Some(Any::OctetString(a)) => {
            let same = match expected {
                Some(Any::OctetString(b)) => *a == *b,
                _ => false,
            };
            (Some(Any::OctetString(a)), same)
        }
        Some(Any::BitString(a)) => {
            let same = match expected {
                Some(Any::BitString(b)) => *a == *b,
                _ => false,
            };
            (Some(Any::BitString(a)), same)
        }
        Some(Any::ObjectId(a)) => {
            let same = match expected {
                Some(Any::ObjectId(b)) => a == b,
                _ => false,
            };
            (Some(Any::ObjectId(a)), same)
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ObjectId {
    buf: [u8; Self::MAX_LEN],
    used: usize,
}

impl ObjectId {
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "evaluated only at compile time, for the OIDs in oid.rs, where a panic fails the build"
    )]
    const fn from_path(path: &[usize]) -> Self {
        let mut r = Self {
            buf: [0u8; Self::MAX_LEN],
            used: 0,
        };

        match path.len() {
            0 => {}
            1 => {
                r.buf[r.used] = path[0] as u8;
                r.used += 1;
            }
            _ => {
                r.buf[r.used] = (path[0] as u8) * 40 + (path[1] as u8);
                r.used += 1;

                let mut i = 2;
                loop {
                    if i == path.len() {
                        break;
                    }
                    let item = path[i];
                    i += 1;

                    if item < 0x7f {
                        r.buf[r.used] = item as u8;
                        r.used += 1;
                    } else {
                        // One per 7 bits, from the index of the top one.
                        let mut chunks = (usize::BITS - 1 - item.leading_zeros()) / 7 + 1;

                        while chunks > 1 {
                            chunks -= 1;
                            r.buf[r.used] = (item >> (chunks * 7)) as u8 | 0x80u8;
                            r.used += 1;
                        }

                        r.buf[r.used] = (item & 0x7f) as u8;
                        r.used += 1;
                    }
                }
            }
        }

        r
    }

    const MAX_LEN: usize = 16;

    /// The OID of an OBJECT IDENTIFIER's contents, kept as given.
    fn from_contents(body: &[u8]) -> Result<Self, Error> {
        let mut buf = [0u8; Self::MAX_LEN];
        // A `match` rather than `ok_or` and `?`, through which Aeneas cannot
        // carry the mutable borrow, so `proofs/` can prove key loading.
        match buf.get_mut(..body.len()) {
            Some(prefix) => prefix.copy_from_slice(body),
            None => return Err(Error::UnsupportedLargeObjectId),
        }
        Ok(Self {
            buf,
            used: body.len(),
        })
    }

    /// Whether this is one of `oids`.
    ///
    /// By recursion rather than `contains`, whose comparison of references
    /// Aeneas cannot translate, or a loop, which it cannot carry over a slice
    /// of references, so `proofs/` can prove key loading.
    pub(crate) fn is_one_of(&self, oids: &[&Self]) -> bool {
        match oids.split_first() {
            Some((first, rest)) => **first == *self || self.is_one_of(rest),
            None => false,
        }
    }
}

impl AsRef<[u8]> for ObjectId {
    #[expect(
        clippy::indexing_slicing,
        reason = "from_contents and from_path set used <= MAX_LEN = buf.len()"
    )]
    fn as_ref(&self) -> &[u8] {
        &self.buf[..self.used]
    }
}

// Pass the next free index through nested encodings. No field retains
// a mutable borrow of the output while the next field is encoded.
#[expect(
    clippy::arithmetic_side_effects,
    clippy::indexing_slicing,
    reason = "the remaining capacity check bounds pos + bytes.len() by out.len()"
)]
fn append(out: &mut [u8], pos: usize, bytes: &[u8]) -> Result<usize, Error> {
    if pos > out.len() || bytes.len() > out.len() - pos {
        return Err(Error::UnexpectedEof);
    }
    let end = pos + bytes.len();
    out[pos..end].copy_from_slice(bytes);
    Ok(end)
}

#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "a nonzero length has a nonzero byte, so the scan stops within the eight bytes"
)]
pub(crate) fn begin(out: &mut [u8], pos: usize, tag: u8, len: usize) -> Result<usize, Error> {
    if len < 128 {
        append(out, pos, &[tag, len as u8])
    } else if len < 256 {
        append(out, pos, &[tag, 0x81, len as u8])
    } else if len < 65536 {
        append(out, pos, &[tag, 0x82, (len >> 8) as u8, len as u8])
    } else {
        let bytes = (len as u64).to_be_bytes();
        let mut first = 0;
        while bytes[first] == 0 {
            first += 1;
        }
        let significant = &bytes[first..];
        let pos = append(out, pos, &[tag, 0x80 | significant.len() as u8])?;
        append(out, pos, significant)
    }
}

// Saturates: a length rind never encodes, 4 GiB or more, or one past
// usize::MAX, fits no output, so encoding it fails.
pub(crate) fn encoded_length_for(len: usize) -> usize {
    // The tag, the length's first byte, and its further bytes.
    let header = match len {
        0..=0x7f => 2,
        0x80..=0xff => 3,
        0x01_00..=0xff_ff => 4,
        0x01_00_00..=0xff_ff_ff => 5,
        0x01_00_00_00..=0xff_ff_ff_ff => 6,
        _ => return usize::MAX,
    };
    len.saturating_add(header)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Error {
    UnexpectedTag,
    UnexpectedEof,
    UnexpectedTrailingData,
    NonCanonicalEncoding,
    UnhandledEnumValue,
    IntegerOutOfRange,
    IllegalNull,
    UnsupportedLargeObjectId,
    UnsupportedLargeObjectLength,
    UnhandledBitString,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::UnexpectedTag => write!(f, "unexpected tag"),
            Self::UnexpectedEof => write!(f, "unexpected end of input"),
            Self::UnexpectedTrailingData => write!(f, "unexpected trailing data"),
            Self::NonCanonicalEncoding => write!(f, "non-canonical encoding"),
            Self::UnhandledEnumValue => write!(f, "unhandled enum value"),
            Self::IntegerOutOfRange => write!(f, "integer out of range"),
            Self::IllegalNull => write!(f, "illegal null"),
            Self::UnsupportedLargeObjectId => write!(f, "unsupported large object identifier"),
            Self::UnsupportedLargeObjectLength => write!(f, "unsupported large object length"),
            Self::UnhandledBitString => write!(f, "unhandled bit string"),
        }
    }
}

/// The identifier octets rind reads and writes.
pub(crate) struct Tag;

impl Tag {
    pub(crate) const INTEGER: u8 = 0x02;
    pub(crate) const BIT_STRING: u8 = 0x03;
    pub(crate) const OCTET_STRING: u8 = 0x04;
    pub(crate) const NULL: u8 = 0x05;
    pub(crate) const OBJECT_ID: u8 = 0x06;

    pub(crate) const SEQUENCE: u8 = 0x30;

    pub(crate) const CONSTRUCTED: u8 = 0x20;
    pub(crate) const CONTEXT_SPECIFIC: u8 = 0x80;
}

pub(crate) mod der;
pub(crate) mod oid;

#[cfg(test)]
pub(crate) mod test;
