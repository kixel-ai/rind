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
fn spki_takes_only_null_or_absent_parameters() {
    let key = SigningKey::from_pkcs1_der(RSA_2048).unwrap().public_key();
    let mut pkcs1 = [0; MAX_PUBLIC_KEY_LEN];
    let pkcs1 = key.to_pkcs1_der(&mut pkcs1).unwrap();
    let load = |parameters| {
        let spki = pkix::SubjectPublicKeyInfo {
            algorithm: pkix::AlgorithmIdentifier {
                algorithm: asn1::oid::rsaEncryption.clone(),
                parameters,
            },
            subjectPublicKey: asn1::BitString::new(pkcs1),
        };
        let mut der = vec![0; spki.encoded_len()];
        spki.encode(&mut der, 0).unwrap();
        VerifyingKey::from_spki_der(&der).err()
    };
    assert_eq!(load(None), None);
    assert_eq!(load(Some(asn1::Any::Null(asn1::Null))), None);
    assert_eq!(
        load(Some(asn1::Any::OctetString(asn1::OctetString::new(&[])))),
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
