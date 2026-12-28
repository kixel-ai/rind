// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::*;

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
fn spki_parameter_rules() {
    let key = SigningKey::from_pkcs1_der(RSA_2048).unwrap().public_key();
    let mut pkcs1 = [0; MAX_PUBLIC_KEY_LEN];
    let pkcs1 = key.to_pkcs1_der(&mut pkcs1).unwrap();
    let load = |algorithm: &asn1::ObjectId, parameters| {
        let spki = pkix::SubjectPublicKeyInfo {
            algorithm: pkix::AlgorithmIdentifier {
                algorithm: algorithm.clone(),
                parameters,
            },
            subjectPublicKey: asn1::BitString::new(pkcs1),
        };
        let mut der = vec![0; spki.encoded_len()];
        spki.encode(&mut der, 0).unwrap();
        VerifyingKey::from_spki_der(&der).err()
    };
    let mismatched = Some(Error::from(KeyFormatError::MismatchedSpkiAlgorithm));
    let null = || Some(asn1::Any::Null(asn1::Null));
    let seq_empty = || Some(asn1::Any::Sequence(asn1::Sequence::new(&[])));
    let seq_nonempty = || Some(asn1::Any::Sequence(asn1::Sequence::new(&[0x05, 0x00])));
    let int_2048 = || Some(asn1::Any::Integer(asn1::Integer::new(&[0x08, 0x00])));
    let octets = || Some(asn1::Any::OctetString(asn1::OctetString::new(&[])));

    // rsaEncryption: NULL or absent only.
    assert_eq!(load(&asn1::oid::rsaEncryption, None), None);
    assert_eq!(load(&asn1::oid::rsaEncryption, null()), None);
    assert_eq!(load(&asn1::oid::rsaEncryption, seq_empty()), mismatched);
    assert_eq!(load(&asn1::oid::rsaEncryption, int_2048()), mismatched);
    assert_eq!(load(&asn1::oid::rsaEncryption, octets()), mismatched);

    // id-RSAES-OAEP: NULL, absent, or well-formed DER SEQUENCE.
    assert_eq!(load(&asn1::oid::id_RSAES_OAEP, None), None);
    assert_eq!(load(&asn1::oid::id_RSAES_OAEP, null()), None);
    assert_eq!(load(&asn1::oid::id_RSAES_OAEP, seq_empty()), None);
    assert_eq!(load(&asn1::oid::id_RSAES_OAEP, seq_nonempty()), None);
    assert_eq!(load(&asn1::oid::id_RSAES_OAEP, int_2048()), mismatched);
    assert_eq!(load(&asn1::oid::id_RSAES_OAEP, octets()), mismatched);

    // id-ea-rsa: NULL, absent, or INTEGER KeySize.
    assert_eq!(load(&asn1::oid::id_ea_rsa, None), None);
    assert_eq!(load(&asn1::oid::id_ea_rsa, null()), None);
    assert_eq!(load(&asn1::oid::id_ea_rsa, int_2048()), None);
    assert_eq!(load(&asn1::oid::id_ea_rsa, seq_empty()), mismatched);
    assert_eq!(load(&asn1::oid::id_ea_rsa, octets()), mismatched);

    // Malformed DER SEQUENCE parameters on id-RSAES-OAEP are refused by ASN.1 decoding.
    let mut oid_der = [0u8; 32];
    let oid_len = asn1::oid::id_RSAES_OAEP.encode(&mut oid_der, 0).unwrap();
    let mut bits_der = vec![0u8; asn1::BitString::new(pkcs1).encoded_len()];
    let bits_len = asn1::BitString::new(pkcs1)
        .encode(&mut bits_der, 0)
        .unwrap();
    let raw_spki = |raw_params: &[u8]| {
        let alg_body = [&oid_der[..oid_len], raw_params].concat();
        let mut alg_der = vec![0u8; alg_body.len() + 8];
        let pos = asn1::begin(&mut alg_der, 0, asn1::Tag::from(0x30), alg_body.len()).unwrap();
        alg_der[pos..pos + alg_body.len()].copy_from_slice(&alg_body);
        alg_der.truncate(pos + alg_body.len());

        let spki_body = [&alg_der[..], &bits_der[..bits_len]].concat();
        let mut out = vec![0u8; spki_body.len() + 8];
        let pos = asn1::begin(&mut out, 0, asn1::Tag::from(0x30), spki_body.len()).unwrap();
        out[pos..pos + spki_body.len()].copy_from_slice(&spki_body);
        out.truncate(pos + spki_body.len());
        out
    };
    // Truncated SEQUENCE, indefinite-length SEQUENCE, non-canonical length, trailing bytes.
    for (bad_params, expected) in [
        (&[0x30u8][..], asn1::Error::UnexpectedEof),
        (&[0x30, 0x04, 0x05, 0x00][..], asn1::Error::UnexpectedEof),
        (
            &[0x30, 0x80, 0x00, 0x00][..],
            asn1::Error::UnsupportedLargeObjectLength,
        ),
        (&[0x30, 0x81, 0x00][..], asn1::Error::NonCanonicalEncoding),
        (
            &[0x30, 0x00, 0x05, 0x00][..],
            asn1::Error::UnexpectedTrailingData,
        ),
    ] {
        assert_eq!(
            VerifyingKey::from_spki_der(&raw_spki(bad_params)).err(),
            Some(Error::from(KeyFormatError::Asn1(expected))),
            "{bad_params:02x?}"
        );
    }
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
