// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::*;
use crate::high::asn1::test::{for_changes, int_pair, rsa_private, tlv};

const RSA_2048: &[u8] = include_bytes!("rsa2048.der");

#[test]
fn outputs_shorter_than_the_modulus_are_refused() {
    let key = SigningKey::from_pkcs1_der(RSA_2048).unwrap();
    let public = key.public_key();
    let mut out = [0; 256];

    let short = &mut out[..255];
    let short = [
        public.encrypt_oaep::<hash::Sha256>(short, b"m", b"").err(),
        key.sign_pkcs1_sha256(&mut [0; 255], b"m").err(),
        key.sign_pss_sha256(PssSalt::Hash, &mut [0; 255], b"m")
            .err(),
    ];
    assert_eq!(short, [const { Some(Error::WrongLength) }; 3]);

    let ciphertext = public
        .encrypt_oaep::<hash::Sha256>(&mut out, b"m", b"")
        .unwrap();
    assert_eq!(ciphertext.len(), 256);
}

#[test]
fn negative_public_exponent_is_refused() {
    // 65537, then the same INTEGER with its sign bit set.
    let e = [0x02, 0x03, 0x01, 0x00, 0x01];
    let at = RSA_2048.windows(e.len()).position(|w| w == e).unwrap();
    let mut der = RSA_2048.to_vec();
    der[at + 2] = 0x81;
    assert_eq!(
        private_components(&der).err(),
        Some(KeyFormatError::RsaExponent.into())
    );
}

#[test]
fn spki_takes_only_null_or_absent_parameters() {
    let key = SigningKey::from_pkcs1_der(RSA_2048).unwrap().public_key();
    let mut pkcs1 = [0; MAX_PUBLIC_KEY_LEN];
    let pkcs1 = key.to_pkcs1_der(&mut pkcs1).unwrap();
    let load = |parameters| {
        let mut der = [0; MAX_SPKI_LEN];
        let der = spki::encode(pkcs1, &asn1::oid::rsaEncryption, parameters, &mut der).unwrap();
        VerifyingKey::from_spki_der(der).err()
    };
    assert_eq!(load(None), None);
    assert_eq!(load(Some(asn1::Any::Null)), None);
    assert_eq!(
        load(Some(asn1::Any::OctetString(&[]))),
        Some(KeyFormatError::MismatchedSpkiAlgorithm.into())
    );
}

// A private integer wider than any key rind takes is refused by the check
// that names it.
#[test]
fn oversized_private_integers_are_refused() {
    static WIDE: [u8; 2048] = [0xff; 2048];
    let load = |replace: fn(&mut Components<'static>, &'static [u8])| {
        let mut components = private_components(RSA_2048).unwrap();
        replace(&mut components, &WIDE);
        SigningKey::from_unsigned(&components).err()
    };
    let refused = |error: KeyFormatError| Some(Error::from(error));
    assert_eq!(load(|_, _| {}), None);
    assert_eq!(load(|c, x| c.p = x), refused(KeyFormatError::RsaPrimes));
    assert_eq!(load(|c, x| c.q = x), refused(KeyFormatError::RsaPrimes));
    let mismatched = refused(KeyFormatError::MismatchedRsaComponents);
    assert_eq!(load(|c, x| c.d = x), mismatched);
    assert_eq!(load(|c, x| c.dp = x), mismatched);
    assert_eq!(load(|c, x| c.dq = x), mismatched);
    assert_eq!(load(|c, x| c.qi = x), mismatched);
}

/// `private_components` takes exactly the two-prime keys of nonnegative
/// integers that the reference reads.
#[test]
fn private_keys_match_the_reference_on_every_byte_change() {
    let check = |der: &[u8]| {
        let reference = rsa_private(der);
        let parsed = read_private(der);
        let ints =
            |c: &Components<'_>| [c.n, c.e, c.d, c.p, c.q, c.dp, c.dq, c.qi].map(<[u8]>::to_vec);
        let ours = parsed
            .as_ref()
            .ok()
            .map(|(multi, c)| (u8::from(*multi), ints(c)));
        let want = reference.map(|(version, ints)| (version, ints.map(<[u8]>::to_vec)));
        assert_eq!(ours, want, "{der:02x?}");

        let nonnegative = |x: &Vec<u8>| x[0] < 0x80;
        let want = want.filter(|(version, ints)| *version == 0 && ints.iter().all(nonnegative));
        let ours = private_components(der);
        assert_eq!(ours.as_ref().ok().map(ints), want.map(|(_, ints)| ints));
        if let Ok(c) = &ours {
            let mut out = vec![0; der.len()];
            assert_eq!(write_private(c, &mut out), Ok(der.len()));
            assert_eq!(out, der);
        }
    };
    let small = [
        &[1][..],
        &[3],
        &[0, 0x80],
        &[5, 0],
        &[0x7f],
        &[0],
        &[2],
        &[9],
    ]
    .map(|x| tlv(2, &[x]))
    .concat();
    for version in 0..=1 {
        for_changes(&tlv(0x30, &[&[2, 1, version], &small]), check);
    }
    for_changes(
        include_bytes!("../asn1/testdata/rsaprivatekey-1k.bin"),
        check,
    );
    check(RSA_2048);
}

#[test]
fn private_keys_do_not_write_past_the_output() {
    let key = private_components(RSA_2048).unwrap();
    let mut out = vec![0; RSA_2048.len()];
    for len in 0..RSA_2048.len() {
        let written = write_private(&key, &mut out[..len]);
        assert_eq!(written, Err(asn1::Error::UnexpectedEof));
        let read = read_private(&RSA_2048[..len]).err();
        assert_eq!(read, Some(asn1::Error::UnexpectedEof));
    }
}

#[test]
fn public_keys_match_the_reference_on_every_byte_change() {
    for_changes(
        include_bytes!("../asn1/testdata/rsapublickey-1k.bin"),
        |der| {
            let want = int_pair(der).filter(|(n, e)| n[0] < 0x80 && e[0] < 0x80);
            assert_eq!(pkcs1_components(der).ok(), want, "{der:02x?}");
        },
    );
}
