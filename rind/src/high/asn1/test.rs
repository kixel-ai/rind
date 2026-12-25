// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::*;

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
        let value = OctetString::new(&octets);
        let mut out = vec![0; value.encoded_len()];
        assert_eq!(value.encode(&mut out, 0), Ok(header.len() + len));
        assert_eq!(out, [header, &octets[..]].concat());

        // Neither a cut header nor a cut body fits.
        for short in [1, header.len() - 1, out.len() - 1] {
            assert_eq!(
                value.encode(&mut out[..short], 0),
                Err(Error::UnexpectedEof)
            );
        }
    }
}

#[test]
fn encoding_starts_within_the_output() {
    let mut out = [0; 4];
    assert_eq!(Null.encode(&mut out, 2), Ok(4));
    assert_eq!(out, [0, 0, 0x05, 0x00]);
    for pos in [3, 4, 5, usize::MAX] {
        assert_eq!(Null.encode(&mut out, pos), Err(Error::UnexpectedEof));
    }
}

#[test]
fn constructed_values_refuse_short_outputs() {
    let explicit = Context::<0, true, OctetString<'_>>::from(OctetString::new(&[1, 2]));
    let set = SetOf::from_bytes(&[0x31, 0x02, 0x05, 0x00]).unwrap();
    let sequence = pkix::EcdsaSigValue {
        r: Integer::new(&[1]),
        s: Integer::new(&[2]),
    };
    fn check<'a>(value: impl Type<'a>, encoding: &[u8]) {
        let mut out = vec![0; encoding.len()];
        for len in 0..out.len() {
            assert_eq!(value.encode(&mut out[..len], 0), Err(Error::UnexpectedEof));
        }
        assert_eq!(value.encode(&mut out, 0), Ok(encoding.len()));
        assert_eq!(out, encoding);
    }
    check(explicit, &[0xa0, 0x04, 0x04, 0x02, 1, 2]);
    check(set, &[0x31, 0x02, 0x05, 0x00]);
    check(sequence, &[0x30, 0x06, 0x02, 0x01, 1, 0x02, 0x01, 2]);
}

#[test]
fn malformed_values_are_refused() {
    for (der, error) in [
        (&[][..], Error::UnexpectedEof),
        // A two-byte INTEGER and OCTET STRING, each a byte short.
        (&[0x02, 0x02, 0x01], Error::UnexpectedEof),
        (&[0x04, 0x02, 0x01], Error::UnexpectedEof),
    ] {
        assert_eq!(Any::from_bytes(der), Err(error), "{der:x?}");
    }
    // A second value inside an EXPLICIT tag, which holds one.
    assert_eq!(
        Context::<0, true, Null>::from_bytes(&[0xa0, 0x04, 0x05, 0x00, 0x05, 0x00]),
        Err(Error::UnexpectedTrailingData)
    );
}
