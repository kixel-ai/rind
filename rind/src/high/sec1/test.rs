// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::*;
use crate::high::asn1::oid;
use crate::high::asn1::test::{ec_private, for_changes, tlv};

/// `read` against the reference's reading of `der`.
fn assert_same(der: &[u8]) {
    let ours = read(der);
    let ours = ours.as_ref().ok().map(|(curve, key)| {
        (
            key.private_key,
            curve.as_ref().map(|curve| curve.as_ref()),
            key.public_key,
        )
    });
    assert_eq!(ours, ec_private(der), "{der:02x?}");
}

#[test]
fn matches_the_reference_on_every_byte_change() {
    let curve = tlv(0xa0, &[&tlv(6, &[oid::id_prime256v1.as_ref()])]);
    let public = tlv(0xa1, &[&tlv(3, &[&[0], &[4; 9]])]);
    let start = [tlv(2, &[&[1]]), tlv(4, &[&[7; 8]])].concat();
    for tail in [
        vec![],
        curve.clone(),
        public.clone(),
        [&curve[..], &public].concat(),
        [&public[..], &curve].concat(),
        [&curve[..], &curve].concat(),
    ] {
        for_changes(&tlv(0x30, &[&start, &tail]), assert_same);
    }
    for_changes(
        include_bytes!("../asn1/testdata/nistp256-sec1.bin"),
        assert_same,
    );
}

#[test]
fn writes_what_it_reads() {
    let (private, public) = (&[7; 32], &[4; 65]);
    for curve in [None, Some(oid::id_prime256v1.clone())] {
        let mut out = [0; MAX_LEN];
        let der = encode(private, public, curve.clone(), &mut out)
            .unwrap()
            .to_vec();
        let named = curve.as_ref().map(|curve| curve.as_ref());
        assert_eq!(
            ec_private(&der),
            Some((&private[..], named, Some(&public[..])))
        );
        for short in 0..der.len() {
            let short = encode(private, public, curve.clone(), &mut out[..short]);
            assert_eq!(short, Err(Error::WrongLength));
        }

        assert!(decode(&der, &oid::id_prime256v1).is_ok());
        let other = decode(&der, &oid::secp384r1).err();
        let mismatched = Error::from(KeyFormatError::MismatchedSec1Curve);
        assert_eq!(other, curve.map(|_| mismatched));
    }
}

#[test]
fn truncated_keys_end_too_soon() {
    let der = include_bytes!("../asn1/testdata/nistp256-sec1.bin");
    for prefix in 0..der.len() {
        assert_eq!(read(&der[..prefix]).err(), Some(asn1::Error::UnexpectedEof));
    }
}
