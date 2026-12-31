// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::*;
use crate::high::asn1::test::{for_changes, tlv, values};

/// RFC 9881's `ML-DSA-PrivateKey`, by the DER reference: the seed and the
/// expanded key.
#[expect(clippy::type_complexity, reason = "a test's two fields")]
fn reference(der: &[u8]) -> Option<(Option<&[u8]>, Option<&[u8]>)> {
    match values(der)?[..] {
        [(0x80, seed)] => Some((Some(seed), None)),
        [(4, expanded)] => Some((None, Some(expanded))),
        [(0x30, body)] => match values(body)?[..] {
            [(4, seed), (4, expanded)] => Some((Some(seed), Some(expanded))),
            _ => None,
        },
        _ => None,
    }
}

#[test]
fn private_keys_match_the_reference_on_every_byte_change() {
    let (seed, expanded) = (&[7; 32], &[9; 300]);
    for der in [
        tlv(0x80, &[seed]),
        tlv(4, &[expanded]),
        tlv(0x30, &[&tlv(4, &[seed]), &tlv(4, &[expanded])]),
        tlv(0x30, &[&tlv(4, &[&[1]]), &tlv(4, &[&[2]])]),
    ] {
        for_changes(&der, |der| {
            let ours = match read_private_key(der) {
                Ok(PrivateKey::Seed(seed)) => Some((Some(seed), None)),
                Ok(PrivateKey::Expanded(expanded)) => Some((None, Some(expanded))),
                Ok(PrivateKey::Both { seed, expanded }) => Some((Some(seed), Some(expanded))),
                Err(_) => None,
            };
            assert_eq!(ours, reference(der), "{der:02x?}");
        });
    }
}
