//! Ed25519 PKCS#8 documents, well formed, altered, and cut short, load or are
//! refused as in ring.

#![cfg(not(target_family = "wasm"))]

use rind_ring::signature::Ed25519KeyPair as Ours;
use ring::signature::{Ed25519KeyPair as Theirs, KeyPair};

fn tlv(tag: u8, body: &[u8]) -> Vec<u8> {
    [&[tag, u8::try_from(body.len()).unwrap()][..], body].concat()
}

/// What rind-ring makes of `der`, through the loader that wants a public key
/// and the one that does not: whether it loads, as ring's loaders agree, or
/// else the error's name.
fn check(der: &[u8]) -> [Result<(), String>; 2] {
    let ours = [Ours::from_pkcs8, Ours::from_pkcs8_maybe_unchecked]
        .map(|load| load(der).map(drop).map_err(|error| error.to_string()));
    let theirs = [Theirs::from_pkcs8, Theirs::from_pkcs8_maybe_unchecked]
        .map(|load| load(der).map(drop).map_err(|error| error.to_string()));
    for (ours, theirs) in ours.iter().zip(&theirs) {
        assert_eq!(ours.is_ok(), theirs.is_ok(), "{theirs:?} {der:02x?}");
    }
    ours
}

#[test]
fn pkcs8_loads_as_ring_does() {
    let seed = [0x11; 32];
    let public_key = Theirs::from_seed_unchecked(&seed).unwrap();
    let public_key = public_key.public_key().as_ref();

    let algorithm = tlv(0x30, &tlv(0x06, &[0x2b, 0x65, 0x70]));
    let key = tlv(0x04, &tlv(0x04, &seed));
    let attributes = tlv(0xa0, &tlv(0x05, &[]));
    let bits = [&[0], public_key].concat();
    let document = |version: u8, fields: &[&[u8]]| {
        let start = [tlv(0x02, &[version]), algorithm.clone(), key.clone()];
        tlv(0x30, &[start.concat(), fields.concat()].concat())
    };
    let implicit = document(1, &[&attributes, &tlv(0x81, &bits)]);
    let explicit = document(1, &[&attributes, &tlv(0xa1, &tlv(0x03, &bits))]);
    let v1 = document(0, &[&attributes]);

    let invalid = || Err("InvalidEncoding".to_owned());
    let version = Err("VersionNotSupported".to_owned());
    assert_eq!(check(&implicit), [Ok(()), Ok(())]);
    assert_eq!(check(&explicit), [Ok(()), Ok(())]);
    assert_eq!(check(&v1), [version, Ok(())]);
    for document in [&implicit, &explicit, &v1] {
        for i in 0..document.len() {
            let _ = check(&document[..i]);
            for bit in 0..8 {
                let mut altered = document.clone();
                altered[i] ^= 1 << bit;
                let _ = check(&altered);
            }
        }
        // After the document.
        let trailing = [&document[..], &[0x05, 0]].concat();
        assert_eq!(check(&trailing), [invalid(), invalid()]);
    }

    // Attributes longer than the document, and a field after the last.
    let null = tlv(0x05, &[]);
    for altered in [
        document(1, &[&[0xa0, 3, 0x05, 0]]),
        document(1, &[&tlv(0x81, &bits), &null]),
        document(1, &[&tlv(0xa1, &bits)]),
        document(1, &[&tlv(0x81, &[])]),
    ] {
        assert_eq!(check(&altered), [invalid(), invalid()]);
    }
    assert_eq!(check(&document(0, &[&null]))[1], invalid());
}
