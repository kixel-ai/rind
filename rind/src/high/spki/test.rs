// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::*;
use crate::high::asn1::{Any, BitString, Integer, Null, OctetString, Type, oid, pkix};

/// `parse` against the `asn1_struct!` parser RSA still uses, a separate
/// implementation of the same rules above `der::read_tlv`.
fn assert_same(der: &[u8]) {
    let old = pkix::SubjectPublicKeyInfo::from_bytes(der);
    match (parse(der), old) {
        (Ok((algorithm, key)), Ok(old)) => {
            assert_eq!(algorithm.oid, old.algorithm.algorithm, "{der:02x?}");
            assert_eq!(algorithm.parameters, old.algorithm.parameters, "{der:02x?}");
            assert_eq!(key, old.subjectPublicKey.as_octets(), "{der:02x?}");
        }
        (new, old) => assert_eq!(new.err(), old.err(), "{der:02x?}"),
    }
}

fn documents() -> Vec<Vec<u8>> {
    [
        None,
        Some(Any::Null(Null)),
        Some(Any::Integer(Integer::new(&[0, 0x80]))),
        Some(Any::OctetString(OctetString::new(&[1, 2]))),
        Some(Any::BitString(BitString::new(&[1, 2]))),
        Some(Any::ObjectId(oid::id_prime256v1.clone())),
    ]
    .into_iter()
    .flat_map(|parameters| {
        [0, 32, 127, 128, 300].map(|len| {
            let key = vec![0x5a; len];
            let mut out = vec![0; len + 64];
            let new = encode(&key, &oid::id_ed25519, parameters.clone(), &mut out)
                .unwrap()
                .to_vec();

            let old = pkix::SubjectPublicKeyInfo {
                algorithm: pkix::AlgorithmIdentifier {
                    algorithm: oid::id_ed25519.clone(),
                    parameters: parameters.clone(),
                },
                subjectPublicKey: BitString::new(&key),
            };
            let mut out = vec![0; old.encoded_len()];
            assert_eq!(old.encode(&mut out, 0), Ok(out.len()));
            assert_eq!(new, out);
            for short in 0..new.len() {
                let short = encode(
                    &key,
                    &oid::id_ed25519,
                    parameters.clone(),
                    &mut out[..short],
                );
                assert_eq!(short, Err(Error::WrongLength));
            }
            assert_eq!(
                decode(&new, &[&oid::id_ed25519], parameters.clone()),
                Ok(&key[..])
            );
            new
        })
    })
    .collect()
}

#[test]
fn matches_the_derived_parser_on_every_byte_change() {
    for der in documents() {
        assert_same(&der);
        for i in 0..der.len().min(64) {
            assert_same(&der[..i]);
            let mut changed = der.clone();
            for byte in 0..=0xff {
                changed[i] = byte;
                assert_same(&changed);
            }
        }
        assert_same(&[&der[..], &[0]].concat());
    }
}
