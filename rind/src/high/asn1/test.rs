// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! The readers' and writers' tests, and a DER reference that shares no code
//! with them, which the containers' tests read and build documents with.

use num_bigint::BigInt;

use super::der::*;
use super::*;

/// A value: its tag and contents.
pub(crate) type Value<'a> = (u8, &'a [u8]);

/// DER's encoding of the concatenated `contents`, tagged `tag`.
pub(crate) fn tlv(tag: u8, contents: &[&[u8]]) -> Vec<u8> {
    let contents = contents.concat();
    let mut len = contents.len().to_be_bytes().to_vec();
    while len.len() > 1 && len[0] == 0 {
        len.remove(0);
    }
    if contents.len() > 127 {
        len.insert(0, 0x80 | len.len() as u8);
    }
    [vec![tag], len, contents].concat()
}

/// Every value of `input` side by side, or `None` if it is not whole DER
/// values of contents shorter than 64 KiB.
///
/// It takes any BER length, then requires what it read to be what [`tlv`]
/// writes.
pub(crate) fn values(mut input: &[u8]) -> Option<Vec<Value<'_>>> {
    let mut found = Vec::new();
    while !input.is_empty() {
        let (tag, first) = (input[0], *input.get(1)?);
        let more = if first < 0x80 {
            0
        } else {
            usize::from(first & 0x7f)
        };
        let len = match more {
            0 => u64::from(first),
            1..=8 => input
                .get(2..2 + more)?
                .iter()
                .fold(0, |n, b| n << 8 | u64::from(*b)),
            _ => return None,
        };
        let start = 2 + more;
        let end = start.checked_add(usize::try_from(len).ok()?)?;
        let contents = input.get(start..end)?;
        if contents.len() > 0xffff || tlv(tag, &[contents]) != input[..end] {
            return None;
        }
        found.push((tag, contents));
        input = &input[end..];
    }
    Some(found)
}

/// The values inside `input`, one SEQUENCE.
pub(crate) fn sequence(input: &[u8]) -> Option<Vec<Value<'_>>> {
    match values(input)?[..] {
        [(0x30, body)] => values(body),
        _ => None,
    }
}

/// The octets of a BIT STRING's `contents`, of whole bytes.
fn bits(contents: &[u8]) -> Option<&[u8]> {
    contents.strip_prefix(&[0])
}

/// Whether `contents` are an INTEGER's shortest.
fn is_integer(contents: &[u8]) -> bool {
    !contents.is_empty() && BigInt::from_signed_bytes_be(contents).to_signed_bytes_be() == contents
}

/// An algorithm's OID and parameters.
pub(crate) type AlgorithmValue<'a> = (&'a [u8], Option<Value<'a>>);

/// The `AlgorithmIdentifier` whose SEQUENCE has these contents.
pub(crate) fn algorithm(body: &[u8]) -> Option<AlgorithmValue<'_>> {
    let (oid, parameters) = match values(body)?[..] {
        [(6, oid)] => (oid, None),
        [(6, oid), parameters] => (oid, Some(parameters)),
        _ => return None,
    };
    let parameters_ok = match parameters {
        None | Some((4, _) | (5, [])) => true,
        Some((2, x)) => is_integer(x),
        Some((3, x)) => bits(x).is_some(),
        Some((6, x)) => x.len() <= 16,
        _ => false,
    };
    (oid.len() <= 16 && parameters_ok).then_some((oid, parameters))
}

/// `any` as the value it encodes to, a BIT STRING without its zero byte.
pub(crate) fn any_value<'a>(any: &'a Any<'_>) -> Value<'a> {
    match any {
        Any::Null => (5, &[]),
        Any::Integer(x) => (2, x),
        Any::OctetString(x) => (4, x),
        Any::BitString(x) => (3, x),
        Any::ObjectId(x) => (6, x.as_ref()),
    }
}

/// `algorithm` as [`algorithm()`] reads it.
pub(crate) fn assert_algorithm(ours: &Algorithm<'_>, reference: AlgorithmValue<'_>) {
    assert_eq!(ours.oid.as_ref(), reference.0);
    let reference = reference.1.map(|(tag, x)| match tag {
        3 => (tag, bits(x).unwrap()),
        _ => (tag, x),
    });
    assert_eq!(ours.parameters.as_ref().map(any_value), reference);
}

/// A `SubjectPublicKeyInfo`'s algorithm and key.
pub(crate) fn spki(der: &[u8]) -> Option<(AlgorithmValue<'_>, &[u8])> {
    match sequence(der)?[..] {
        [(0x30, body), (3, key)] => Some((algorithm(body)?, bits(key)?)),
        _ => None,
    }
}

/// The two INTEGERs of an `RSAPublicKey` or `Ecdsa-Sig-Value`.
pub(crate) fn int_pair(der: &[u8]) -> Option<(&[u8], &[u8])> {
    match sequence(der)?[..] {
        [(2, a), (2, b)] if is_integer(a) && is_integer(b) => Some((a, b)),
        _ => None,
    }
}

/// An `RSAPrivateKey`'s version, and its integers in RFC 8017's order: n, e,
/// d, p, q, dp, dq, and qInv.
pub(crate) fn rsa_private(der: &[u8]) -> Option<(u8, [&[u8]; 8])> {
    let fields = sequence(der)?;
    if fields.iter().any(|(tag, x)| *tag != 2 || !is_integer(x)) {
        return None;
    }
    let (version, ints) = fields.split_first()?;
    let [version @ (0 | 1)] = *version.1 else {
        return None;
    };
    let ints: Vec<_> = ints.iter().map(|(_, x)| *x).collect();
    Some((version, ints.try_into().ok()?))
}

/// An `ECPrivateKey`'s key, curve, and public key.
#[expect(clippy::type_complexity, reason = "a test's three fields")]
pub(crate) fn ec_private(der: &[u8]) -> Option<(&[u8], Option<&[u8]>, Option<&[u8]>)> {
    let fields = sequence(der)?;
    let ([(2, [1]), (4, key)], rest) = fields.split_first_chunk()? else {
        return None;
    };
    let (curve, public) = match *rest {
        [] => (None, None),
        [(0xa0, curve)] => (Some(curve), None),
        [(0xa1, public)] => (None, Some(public)),
        [(0xa0, curve), (0xa1, public)] => (Some(curve), Some(public)),
        _ => return None,
    };
    let curve = match curve.map(values) {
        None => None,
        Some(inner) => match inner?[..] {
            [(6, oid)] if oid.len() <= 16 => Some(oid),
            _ => return None,
        },
    };
    let public = match public.map(values) {
        None => None,
        Some(inner) => match inner?[..] {
            [(3, key)] => Some(bits(key)?),
            _ => return None,
        },
    };
    Some((key, curve, public))
}

/// `check` on `der`, each of its prefixes, it with a byte more, and it with
/// each of its first 64 bytes changed to every other.
pub(crate) fn for_changes(der: &[u8], mut check: impl FnMut(&[u8])) {
    check(der);
    check(&[der, &[0]].concat());
    for i in 0..der.len() {
        check(&der[..i]);
    }
    for i in 0..der.len().min(64) {
        let mut changed = der.to_vec();
        for byte in 0..=0xff {
            changed[i] = byte;
            check(&changed);
        }
    }
}

/// `read` takes the whole of `der`, and `write` writes back what it reads,
/// refusing any shorter output.
fn round_trip<'a, T>(
    der: &'a [u8],
    read: impl Fn(&'a [u8]) -> Result<(T, &'a [u8]), Error>,
    write: impl Fn(&mut [u8], T) -> Result<usize, Error>,
) {
    for len in 0..=der.len() {
        let (value, rest) = read(der).unwrap();
        assert_eq!(rest, [0u8; 0]);
        let mut out = vec![0; len];
        let written = write(&mut out, value);
        if len == der.len() {
            assert_eq!(written, Ok(len));
            assert_eq!(out, der);
        } else {
            assert_eq!(written, Err(Error::UnexpectedEof));
        }
    }
}

/// The parameters of an algorithm, `der` after an empty OID.
fn read_parameters(der: &[u8]) -> Result<(), Error> {
    let body = [&[0x06, 0x00][..], der].concat();
    let der = tlv(0x30, &[&body]);
    let (found, rest) = read_algorithm(&der)?;
    assert!(rest.is_empty());
    let (found, len) = algorithm_body_len(found);
    assert_eq!(len, body.len());
    let mut out = vec![0; der.len()];
    assert_eq!(write_algorithm(&mut out, 0, found, len), Ok(der.len()));
    assert_eq!(out, der);
    Ok(())
}

#[test]
fn same_any_is_derived_eq() {
    let values = [
        None,
        Some(Any::Null),
        Some(Any::Integer(&[1])),
        Some(Any::Integer(&[2])),
        Some(Any::OctetString(&[1])),
        Some(Any::OctetString(&[2])),
        Some(Any::BitString(&[1])),
        Some(Any::BitString(&[2])),
        Some(Any::ObjectId(oid::id_sha256.clone())),
        Some(Any::ObjectId(oid::id_prime256v1.clone())),
    ];
    for a in &values {
        for b in &values {
            assert_eq!(same_any(a.clone(), b.clone()), (a.clone(), a == b));
        }
    }
}

#[test]
fn unsigned_integers_are_shortest() {
    for (value, contents) in [
        (&[][..], &[0][..]),
        (&[0; 16], &[0]),
        (&[1], &[1]),
        (&[0, 0, 0x7f], &[0x7f]),
        (&[0x80], &[0, 0x80]),
        (&[0, 0, 0x80], &[0, 0x80]),
        (&[0x01, 0x23], &[0x01, 0x23]),
        (&[0xff; 32], &[&[0][..], &[0xff; 32]].concat()),
        (&[0x7f; 200], &[0x7f; 200]),
        (&[0x80; 127], &[&[0][..], &[0x80; 127]].concat()),
    ] {
        let der = tlv(2, &[contents]);
        assert_eq!(uint_len(value), der.len());
        for len in 0..der.len() {
            let written = write_uint(&mut vec![0; len], 0, value);
            assert_eq!(written, Err(Error::UnexpectedEof));
        }
        let mut out = vec![0; der.len()];
        assert_eq!(write_uint(&mut out, 0, value), Ok(der.len()));
        assert_eq!(out, der);
        assert_eq!(read_int(&der), Ok((contents, &[][..])));
        assert!(!is_negative(contents));
    }
}

/// Both INTEGER readers take exactly the shortest encodings.
#[test]
fn integers_must_be_shortest() {
    let check = |contents: &[u8]| {
        let der = tlv(2, &[contents]);
        let want = match is_integer(contents) {
            true => Ok((contents, &[][..])),
            false => Err(Error::IntegerOutOfRange),
        };
        assert_eq!(read_int(&der), want, "{contents:02x?}");
        assert_eq!(read_secret_int(&der), want, "{contents:02x?}");
        if want.is_ok() {
            let negative = BigInt::from_signed_bytes_be(contents) < BigInt::ZERO;
            assert_eq!(is_negative(contents), negative, "{contents:02x?}");
        }
    };
    check(&[]);
    for a in 0..=0xff {
        check(&[a]);
        for b in 0..=0xff {
            check(&[a, b]);
            check(&[a, b, 0xff]);
        }
    }
    assert!(!is_negative(&[]));
}

#[test]
fn versions_are_zero_or_one() {
    assert_eq!(read_version(&[2, 1, 0, 9]), Ok((false, &[9][..])));
    assert_eq!(read_version(&[2, 1, 1, 9]), Ok((true, &[9][..])));
    for contents in [&[2][..], &[0x7f], &[0x80], &[0xff], &[0, 0x80], &[1, 0]] {
        assert_eq!(
            read_version(&tlv(2, &[contents])),
            Err(Error::UnhandledEnumValue)
        );
    }
}

#[test]
fn int_pairs_match_the_reference() {
    for (a, b) in [
        (&[1][..], &[2][..]),
        (&[0], &[0x80]),
        (&[0xff; 32], &[0x7f; 32]),
        (&[0x80; 256], &[1, 0, 1]),
    ] {
        let (first, second) = (BigInt::from_bytes_be(num_bigint::Sign::Plus, a), b);
        let first = first.to_signed_bytes_be();
        let second = BigInt::from_bytes_be(num_bigint::Sign::Plus, second).to_signed_bytes_be();
        let der = tlv(0x30, &[&tlv(2, &[&first]), &tlv(2, &[&second])]);
        assert_eq!(read_int_pair(&der), Ok((&first[..], &second[..])));
        for len in 0..der.len() {
            let written = write_uint_pair(&mut vec![0; len], a, b);
            assert_eq!(written, Err(Error::UnexpectedEof));
        }
        let mut out = vec![0; der.len()];
        assert_eq!(write_uint_pair(&mut out, a, b), Ok(der.len()));
        assert_eq!(out, der);
        for_changes(&der, |der| {
            assert_eq!(read_int_pair(der).ok(), int_pair(der), "{der:02x?}");
        });
    }
}

#[test]
fn bit_strings_are_whole_bytes() {
    fn read(der: &[u8]) -> Result<(&[u8], &[u8]), Error> {
        read_bit_string(3, der)
    }
    assert_eq!(read(&[3, 0]), Err(Error::UnexpectedEof));
    assert_eq!(read(&[3, 1, 1]), Err(Error::UnhandledBitString));
    for der in [&[3, 1, 0][..], &[3, 2, 0, 0x12]] {
        round_trip(der, read, |out, octets| {
            assert_eq!(bit_string_len(octets.len()), der.len());
            write_bit_string(out, 0, 3, octets)
        });
    }
}

#[test]
fn oids() {
    for (path, der) in [
        // A very degenerate case.
        (&[][..], &[0x06, 0x00][..]),
        (&[39], &[0x06, 0x01, 0x27]),
        (
            &[1, 3, 132, 0, 34],
            &[0x06, 0x05, 0x2b, 0x81, 0x04, 0x00, 0x22],
        ),
        // An arc whose middle group has its top bit set.
        (&[1, 2, 16384], &[0x06, 0x04, 0x2a, 0x81, 0x80, 0x00]),
    ] {
        assert_eq!(read_oid(der).unwrap().0, ObjectId::from_path(path));
        round_trip(der, read_oid, |out, oid| {
            write_tlv(out, 0, Tag::OBJECT_ID, oid.as_ref())
        });
    }

    // Meets, then exceeds, our self-imposed length limit.
    let longest = tlv(6, &[&[0; 16]]);
    let want = ObjectId {
        buf: [0; 16],
        used: 16,
    };
    assert_eq!(read_oid(&longest).unwrap().0, want);
    assert_eq!(
        read_oid(&tlv(6, &[&[0; 17]])),
        Err(Error::UnsupportedLargeObjectId)
    );
}

#[test]
fn parameters_of_every_type() {
    for der in [
        &[][..],
        &[0x05, 0x00],
        &[0x02, 0x02, 0x12, 0x34],
        &[0x04, 0x02, 0x12, 0x34],
        &[0x03, 0x03, 0x00, 0x12, 0x34],
        &[0x06, 0x01, 0x27],
    ] {
        assert_eq!(read_parameters(der), Ok(()), "{der:02x?}");
    }
    for (der, error) in [
        (&[0x05, 0x01, 0x00][..], Error::IllegalNull),
        (&[0x30, 0x00], Error::UnexpectedTag),
        // A two-byte INTEGER and OCTET STRING, each a byte short.
        (&[0x02, 0x02, 0x01], Error::UnexpectedEof),
        (&[0x04, 0x02, 0x01], Error::UnexpectedEof),
        (&[0x05, 0x00, 0x05, 0x00], Error::UnexpectedTrailingData),
    ] {
        assert_eq!(read_parameters(der), Err(error), "{der:02x?}");
    }
}

// X.690 section 8.1.3: the short form below 128, then the long form with as
// few length bytes as hold it.
#[test]
fn length_takes_the_shortest_form() {
    let headers: [(usize, &[u8]); 8] = [
        (0, &[0x04, 0x00]),
        (127, &[0x04, 0x7f]),
        (128, &[0x04, 0x81, 0x80]),
        (255, &[0x04, 0x81, 0xff]),
        (256, &[0x04, 0x82, 0x01, 0x00]),
        (65535, &[0x04, 0x82, 0xff, 0xff]),
        (65536, &[0x04, 0x83, 0x01, 0x00, 0x00]),
        (1 << 24, &[0x04, 0x84, 0x01, 0x00, 0x00, 0x00]),
    ];
    for (len, header) in headers {
        let octets = vec![0xa5; len];
        let mut out = vec![0; encoded_length_for(len)];
        assert_eq!(
            write_octet_string(&mut out, 0, &octets),
            Ok(header.len() + len)
        );
        assert_eq!(out, [header, &octets[..]].concat());
        assert_eq!(out, tlv(4, &[&octets]));

        // Neither a cut header nor a cut body fits.
        for short in [1, header.len() - 1, out.len() - 1] {
            assert_eq!(
                write_octet_string(&mut out[..short], 0, &octets),
                Err(Error::UnexpectedEof)
            );
        }
    }
}

#[test]
#[cfg(target_pointer_width = "64")]
fn unencodable_lengths_saturate() {
    assert_eq!(encoded_length_for(4294967295), 4294967301);
    assert_eq!(encoded_length_for(4294967296), usize::MAX);
}

#[test]
fn encoding_starts_within_the_output() {
    let mut out = [0; 4];
    assert_eq!(write_tlv(&mut out, 2, Tag::NULL, &[]), Ok(4));
    assert_eq!(out, [0, 0, 0x05, 0x00]);
    for pos in [3, 4, 5, usize::MAX] {
        assert_eq!(
            write_tlv(&mut out, pos, Tag::NULL, &[]),
            Err(Error::UnexpectedEof)
        );
    }
}

#[test]
fn canonical_length_requirements() {
    fn take_len(input: &[u8]) -> Result<usize, Error> {
        read_len(input).map(|(len, _)| len)
    }

    // no length byte at all
    assert_eq!(take_len(&[]), Err(Error::UnexpectedEof));

    // short form
    assert_eq!(take_len(&[0x00]), Ok(0x00));
    assert_eq!(take_len(&[0x7f]), Ok(0x7f));

    // 0x80 is the (unsupported) indefinite length form
    assert_eq!(take_len(&[0x80]), Err(Error::UnsupportedLargeObjectLength));

    // 0x81 long form: one length byte
    assert_eq!(take_len(&[0x81]), Err(Error::UnexpectedEof));
    // ... value < 0x80 should have used the short form
    assert_eq!(take_len(&[0x81, 0x00]), Err(Error::NonCanonicalEncoding));
    assert_eq!(take_len(&[0x81, 0x7f]), Err(Error::NonCanonicalEncoding));
    // ... valid
    assert_eq!(take_len(&[0x81, 0x80]), Ok(0x80));
    assert_eq!(take_len(&[0x81, 0xff]), Ok(0xff));

    // 0x82 long form: two length bytes
    assert_eq!(take_len(&[0x82]), Err(Error::UnexpectedEof));
    assert_eq!(take_len(&[0x82, 0x01]), Err(Error::UnexpectedEof));
    // ... value <= 0xff should have used a shorter form
    for lsb in [0x00, 0xfe, 0xff] {
        assert_eq!(
            take_len(&[0x82, 0x00, lsb]),
            Err(Error::NonCanonicalEncoding)
        );
    }
    // ... valid
    assert_eq!(take_len(&[0x82, 0x01, 0x00]), Ok(0x100));
    assert_eq!(take_len(&[0x82, 0xff, 0xff]), Ok(0xffff));

    // 0x83 and above: more than two length bytes, unsupported
    assert_eq!(take_len(&[0x83]), Err(Error::UnsupportedLargeObjectLength));
    assert_eq!(take_len(&[0xff]), Err(Error::UnsupportedLargeObjectLength));
}

#[test]
fn error_display() {
    for (error, text) in [
        (Error::UnexpectedTag, "unexpected tag"),
        (Error::UnexpectedEof, "unexpected end of input"),
        (Error::UnexpectedTrailingData, "unexpected trailing data"),
        (Error::NonCanonicalEncoding, "non-canonical encoding"),
        (Error::UnhandledEnumValue, "unhandled enum value"),
        (Error::IntegerOutOfRange, "integer out of range"),
        (Error::IllegalNull, "illegal null"),
        (
            Error::UnsupportedLargeObjectId,
            "unsupported large object identifier",
        ),
        (
            Error::UnsupportedLargeObjectLength,
            "unsupported large object length",
        ),
        (Error::UnhandledBitString, "unhandled bit string"),
    ] {
        assert_eq!(error.to_string(), text);
    }
}
