// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::*;
use crate::high::asn1::test::{assert_algorithm, for_changes, spki, tlv};
use crate::high::asn1::{Any, oid};

/// `parse` against the reference's reading of `der`.
fn assert_same(der: &[u8]) {
    match (parse(der), spki(der)) {
        (Ok((algorithm, key)), Some((reference, reference_key))) => {
            assert_algorithm(&algorithm, reference);
            assert_eq!(key, reference_key, "{der:02x?}");
        }
        (ours, reference) => assert_eq!(ours.is_ok(), reference.is_some(), "{der:02x?}"),
    }
}

#[test]
fn matches_the_reference_on_every_byte_change() {
    for (parameters, reference) in [
        (None, vec![]),
        (Some(Any::Null), tlv(5, &[])),
        (Some(Any::Integer(&[0, 0x80])), tlv(2, &[&[0, 0x80]])),
        (Some(Any::OctetString(&[1, 2])), tlv(4, &[&[1, 2]])),
        (Some(Any::BitString(&[1, 2])), tlv(3, &[&[0, 1, 2]])),
        (
            Some(Any::ObjectId(oid::id_prime256v1.clone())),
            tlv(6, &[oid::id_prime256v1.as_ref()]),
        ),
    ] {
        for len in [0, 32, 127, 128, 300] {
            let key = vec![0x5a; len];
            let algorithm = &oid::id_ed25519;
            let mut out = vec![0; len + 64];
            let der = encode(&key, algorithm, parameters.clone(), &mut out)
                .unwrap()
                .to_vec();
            let named = tlv(0x30, &[&tlv(6, &[algorithm.as_ref()]), &reference]);
            assert_eq!(der, tlv(0x30, &[&named, &tlv(3, &[&[0], &key])]));
            for short in 0..der.len() {
                let short = encode(&key, algorithm, parameters.clone(), &mut out[..short]);
                assert_eq!(short, Err(Error::WrongLength));
            }
            assert_eq!(decode(&der, &[algorithm], parameters.clone()), Ok(&key[..]));
            for_changes(&der, assert_same);
        }
    }
}

#[test]
fn reads_real_keys() {
    for der in [
        &include_bytes!("../asn1/testdata/spki-rsa-2k.bin")[..],
        include_bytes!("../asn1/testdata/spki-ec-nistp256.bin"),
    ] {
        let (algorithm, key) = parse(der).unwrap();
        let mut out = vec![0; der.len()];
        let written = encode(key, &algorithm.oid, algorithm.parameters, &mut out);
        assert_eq!(written, Ok(der));
        for_changes(der, assert_same);
        for prefix in 0..der.len() {
            assert_eq!(
                parse(&der[..prefix]).err(),
                Some(asn1::Error::UnexpectedEof)
            );
        }
    }
}
