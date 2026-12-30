// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::*;
use crate::high::asn1::oid;

#[test]
fn construct_ed25519() {
    let private_key = &[
        0x04, 0x20, 0xe9, 0x7e, 0x54, 0xef, 0x0c, 0xd2, 0x04, 0x78, 0xd2, 0x9e, 0x1f, 0x0e, 0x16,
        0xf0, 0x7d, 0x95, 0x8d, 0x2b, 0xce, 0xc8, 0xed, 0xb0, 0x3c, 0x28, 0xcc, 0xa5, 0xac, 0x10,
        0x35, 0x80, 0x0c, 0x3f,
    ][..];
    let public_key = &[
        0xde, 0x4e, 0x8b, 0xdc, 0xbc, 0xef, 0x5e, 0x9f, 0xff, 0x0b, 0xa1, 0x19, 0x89, 0xfe, 0xc6,
        0x92, 0x82, 0xba, 0xe7, 0x4f, 0xb1, 0x6a, 0xd9, 0x96, 0xac, 0xbd, 0xdd, 0xcc, 0x07, 0x55,
        0xbc, 0x09,
    ][..];
    let k = Key::construct(private_key, Some(public_key), oid::id_ed25519.clone(), None);
    assert_eq!(k.private_key, private_key);
    assert_eq!(k.public_key, Some(public_key));

    let bytes = include_bytes!("../asn1/testdata/ed25519-p8v2.bin");
    let mut buffer = vec![0; bytes.len()];
    let buffer = k.encode(&mut buffer).unwrap();
    assert_eq!(buffer, bytes);

    let decoded = Key::decode(bytes, &[&oid::id_ed25519], None).unwrap();
    assert_eq!(decoded.private_key, private_key);
    assert_eq!(decoded.public_key, Some(public_key));
}

/// An Ed25519 PKCS#8 document of `version` whose fields after the
/// private key are `tail`, from RFC 8410's example key.
fn ed25519_with(version: u8, tail: &[&[u8]]) -> Vec<u8> {
    let mut body = hex::decode(
        "020100300506032b657004220420d4ee72dbf913584ad5b6d8f1f769f8ad3afe7c28cbf1d4fbe097a88f44755842",
    )
    .unwrap();
    body[2] = version;
    body.extend(tail.concat());
    [&[0x30, body.len() as u8][..], &body].concat()
}

#[test]
fn skips_attributes() {
    const ATTRIBUTE: &[u8] = &[0xa0, 0x03, 0xff, 0xff, 0xff];
    const RFC_ATTRIBUTE: &str =
        "a01f301d060a2a864886f70d01090914310f0c0d437572646c6520436861697273";
    let public_key =
        hex::decode("19bf44096984cdfe8541bac167dc3b96c85086aa30b6b6cb0c5c38ad703166e1").unwrap();
    let public_key_field = [&[0x81, 0x21, 0x00][..], &public_key].concat();

    // Skipped, not interpreted: the contents need not be valid DER.
    for (version, tail) in [
        (0, vec![&[0xa0, 0x00][..]]),
        (0, vec![ATTRIBUTE]),
        (
            1,
            vec![&hex::decode(RFC_ATTRIBUTE).unwrap(), &public_key_field],
        ),
    ] {
        let bytes = ed25519_with(version, &tail);
        let k = Key::decode(&bytes, &[&oid::id_ed25519], None).unwrap();
        assert_eq!(k.private_key.len(), 34);
        assert_eq!(k.public_key, (version == 1).then_some(&public_key[..]));
    }

    use asn1::Error::*;
    for (version, tail, error) in [
        (0, vec![&[0xa0, 0x04, 0x30, 0x00][..]], UnexpectedEof),
        (0, vec![&[0xa0, 0x81, 0x01, 0x00]], NonCanonicalEncoding),
        (0, vec![&[0x80, 0x00]], UnexpectedTrailingData),
        (0, vec![&[0xa2, 0x00]], UnexpectedTrailingData),
        (0, vec![ATTRIBUTE, &[0x05, 0x00]], UnexpectedTrailingData),
        (0, vec![ATTRIBUTE, ATTRIBUTE], UnexpectedTrailingData),
        (
            1,
            vec![&public_key_field, ATTRIBUTE],
            UnexpectedTrailingData,
        ),
    ] {
        assert_eq!(
            Some(KeyFormatError::Asn1(error).into()),
            Key::decode(&ed25519_with(version, &tail), &[&oid::id_ed25519], None).err(),
            "{tail:02x?}",
        );
    }
}

#[test]
fn v2_without_public_key() {
    const ATTRIBUTE: &[u8] = &[0xa0, 0x03, 0xff, 0xff, 0xff];
    for tail in [vec![], vec![ATTRIBUTE]] {
        let bytes = ed25519_with(1, &tail);
        let k = Key::decode(&bytes, &[&oid::id_ed25519], None).unwrap();
        assert_eq!(k.private_key.len(), 34);
        assert_eq!(k.public_key, None);
    }
}

#[test]
fn rejects_unknown_version() {
    let mut bytes = include_bytes!("../asn1/testdata/ed25519-p8v2.bin").to_vec();
    bytes[4] = 0x03;
    assert_eq!(
        Some(KeyFormatError::Asn1(asn1::Error::UnhandledEnumValue).into()),
        Key::decode(&bytes, &[&oid::id_ed25519], None).err(),
    );
}

#[test]
fn rejects_wrong_version_for_public_key() {
    let mut bytes = include_bytes!("../asn1/testdata/ed25519-p8v2.bin").to_vec();
    bytes[4] = 0x00;
    assert_eq!(
        Some(KeyFormatError::UnsupportedPkcs8Version.into()),
        Key::decode(&bytes, &[&oid::id_ed25519], None).err(),
    );
}

/// `der` parses, and every proper prefix of it ends too soon.
fn truncation_check(der: &[u8]) -> Key<'_> {
    for prefix in 0..der.len() {
        assert_eq!(
            read(&der[..prefix]).err(),
            Some(asn1::Error::UnexpectedEof),
            "{prefix}"
        );
    }
    read(der).unwrap()
}

#[test]
fn parses_v1_and_v2() {
    let v1 = include_bytes!("../asn1/testdata/nistp256-p8.bin");
    let k = truncation_check(v1);
    assert!(!k.v2);
    assert_eq!(k.algorithm.oid, oid::id_ecPublicKey);
    assert_eq!(
        k.algorithm.parameters,
        Some(asn1::Any::ObjectId(oid::id_prime256v1.clone()))
    );
    assert_eq!(k.public_key, None);
    let mut out = vec![0; v1.len()];
    assert_eq!(k.encode(&mut out).unwrap(), v1);

    let v2 = include_bytes!("../asn1/testdata/ed25519-p8v2.bin");
    let k = truncation_check(v2);
    assert!(k.v2);
    assert_eq!(k.algorithm.oid, oid::id_ed25519);
    assert_eq!(k.algorithm.parameters, None);
    let mut out = vec![0; v2.len()];
    assert_eq!(k.encode(&mut out).unwrap(), v2);

    // RFC 8410's example, with attributes, which rind does not write back.
    let attributes = hex::decode(
        "3072020101300506032b657004220420d4ee72dbf913584ad5b6d8f1f769f8ad3afe7c28cbf1d4fbe097a8\
         8f44755842a01f301d060a2a864886f70d01090914310f0c0d437572646c652043686169727381210019bf\
         44096984cdfe8541bac167dc3b96c85086aa30b6b6cb0c5c38ad703166e1",
    )
    .unwrap();
    assert_eq!(
        truncation_check(&attributes).public_key.map(<[u8]>::len),
        Some(32)
    );
}

#[test]
fn encode_refuses_short_outputs() {
    let parameters = Some(asn1::Any::Null(asn1::Null));
    let k = || {
        Key::construct(
            &[1, 2],
            Some(&[3]),
            oid::rsaEncryption.clone(),
            parameters.clone(),
        )
    };
    let mut out = [0; 64];
    let len = k().encode(&mut out).unwrap().len();
    for short in 0..len {
        assert_eq!(
            k().encode(&mut out[..short]).err(),
            Some(Error::WrongLength)
        );
    }
    assert!(k().encode(&mut out[..len]).is_ok());
}
