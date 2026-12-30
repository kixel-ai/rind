// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

#[cfg(feature = "ml-dsa")]
use super::{Error, OctetString, Parser, Tag, Type};

asn1_struct! {
    RSAPublicKey ::= SEQUENCE {
        modulus           INTEGER,
        publicExponent    INTEGER
    }
}

asn1_struct! {
    RSAPrivateKey ::= SEQUENCE {
        version           Version,
        modulus           INTEGER,
        publicExponent    INTEGER,
        privateExponent   INTEGER,
        prime1            INTEGER,
        prime2            INTEGER,
        exponent1         INTEGER,
        exponent2         INTEGER,
        coefficient       INTEGER
    }
}

asn1_enum! {
    Version ::= INTEGER { two_prime(0), multi(1) }
}

asn1_struct! {
    AlgorithmIdentifier ::= SEQUENCE {
        algorithm                 OBJECT IDENTIFIER,
        parameters                ANY OPTIONAL
    }
}

asn1_struct! {
    EcPrivateKey ::= SEQUENCE {
        version                   EcPrivateKeyVer,
        privateKey                OCTET STRING,
        parameters [0] EXPLICIT   OBJECT IDENTIFIER,
        publicKey  [1] EXPLICIT   BIT STRING
    }
}

asn1_enum! {
    EcPrivateKeyVer ::= INTEGER { ecPrivkeyVer1(1) }
}

asn1_struct! {
    SubjectPublicKeyInfo ::= SEQUENCE {
        algorithm         AlgorithmIdentifier REF,
        subjectPublicKey  BIT STRING
    }
}

asn1_struct! {
    DigestInfo ::= SEQUENCE {
        digestAlgorithm AlgorithmIdentifier REF,
        digest          OCTET STRING
    }
}

asn1_struct! {
    EcdsaSigValue  ::=  SEQUENCE  {
           r     INTEGER,
           s     INTEGER
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::high::asn1::{Any, Error, Null, Parser, Type, oid};

    #[test]
    fn parse_public_key() {
        let data = include_bytes!("testdata/rsapublickey-1k.bin");
        let key = RSAPublicKey::parse(&mut Parser::new(data)).unwrap();

        assert_eq!(key.encoded_len(), data.len());

        truncation_check::<RSAPublicKey<'_>>(data);
        roundtrip_check::<RSAPublicKey<'_>>(data);
    }

    #[test]
    fn parse_private_key() {
        let data = include_bytes!("testdata/rsaprivatekey-1k.bin");
        let key = RSAPrivateKey::parse(&mut Parser::new(data)).unwrap();

        assert_eq!(key.encoded_len(), data.len());
        truncation_check::<RSAPrivateKey<'_>>(data);
        roundtrip_check::<RSAPrivateKey<'_>>(data);
    }

    #[test]
    fn parse_sec1_key() {
        let data = include_bytes!("testdata/nistp256-sec1.bin");
        truncation_check::<EcPrivateKey<'_>>(data);
        roundtrip_check::<EcPrivateKey<'_>>(data);
    }

    #[test]
    fn parse_rsa_spki() {
        let data = include_bytes!("testdata/spki-rsa-2k.bin");
        truncation_check::<SubjectPublicKeyInfo<'_>>(data);
        roundtrip_check::<SubjectPublicKeyInfo<'_>>(data);

        let key = SubjectPublicKeyInfo::parse(&mut Parser::new(data)).unwrap();
        assert_eq!(key.algorithm.algorithm, oid::rsaEncryption);
        assert_eq!(key.algorithm.parameters, Some(Any::Null(Null)));

        truncation_check::<RSAPublicKey<'_>>(key.subjectPublicKey.octets);
        roundtrip_check::<RSAPublicKey<'_>>(key.subjectPublicKey.octets);
    }

    #[test]
    fn parse_ec_spki() {
        let data = include_bytes!("testdata/spki-ec-nistp256.bin");
        let key = SubjectPublicKeyInfo::parse(&mut Parser::new(data)).unwrap();
        assert_eq!(key.algorithm.algorithm, oid::id_ecPublicKey);
        assert_eq!(
            key.algorithm.parameters,
            Some(Any::ObjectId(oid::id_prime256v1.clone()))
        );

        assert_eq!(key.subjectPublicKey.octets[0], 0x04);

        truncation_check::<SubjectPublicKeyInfo<'_>>(data);
        roundtrip_check::<SubjectPublicKeyInfo<'_>>(data);
    }

    fn truncation_check<'a, T: Type<'a>>(bytes: &'a [u8]) {
        // base case
        T::from_bytes(bytes).unwrap();

        for prefix in 0..bytes.len() {
            assert_eq!(
                T::from_bytes(&bytes[..prefix]).unwrap_err(),
                Error::UnexpectedEof
            );
        }
    }

    fn roundtrip_check<'a, T: Type<'a>>(bytes: &'a [u8]) {
        let t = T::from_bytes(bytes).unwrap();
        let mut buf = vec![0; bytes.len()];
        let len = t.encode(&mut buf, 0).unwrap();
        assert_eq!(&buf, bytes);
        assert_eq!(len, bytes.len());
    }
}

/// RFC 9881's ML-DSA private key: its seed, its expanded key, or both.
#[cfg(feature = "ml-dsa")]
#[derive(Clone, Debug)]
pub(crate) enum MlDsaPrivateKey<'a> {
    /// `seed [0] IMPLICIT OCTET STRING`, the form rind writes.
    Seed(OctetString<'a>),
    /// `expandedKey OCTET STRING`.
    ExpandedKey(OctetString<'a>),
    /// `both SEQUENCE { seed, expandedKey }`.
    Both(MlDsaSeedAndKey<'a>),
}

#[cfg(feature = "ml-dsa")]
asn1_struct! {
    MlDsaSeedAndKey ::= SEQUENCE {
        seed         OCTET STRING,
        expandedKey  OCTET STRING
    }
}

#[cfg(feature = "ml-dsa")]
impl MlDsaPrivateKey<'_> {
    const SEED: Tag = Tag::context(0, false);
}

#[cfg(feature = "ml-dsa")]
impl<'a> Type<'a> for MlDsaPrivateKey<'a> {
    fn parse_with_tag(p: &mut Parser<'a>, _: Tag) -> Result<Self, Error> {
        match p.peek_tag()?.0 {
            tag if tag == Self::SEED.0 => {
                Ok(Self::Seed(OctetString::parse_with_tag(p, Self::SEED)?))
            }
            Tag::OCTET_STRING => Ok(Self::ExpandedKey(OctetString::parse(p)?)),
            Tag::SEQUENCE => Ok(Self::Both(MlDsaSeedAndKey::parse(p)?)),
            _ => Err(Error::UnexpectedTag),
        }
    }

    fn encode_with_tag(&self, out: &mut [u8], pos: usize, _: Tag) -> Result<usize, Error> {
        match self {
            Self::Seed(seed) => seed.encode_with_tag(out, pos, Self::SEED),
            Self::ExpandedKey(key) => key.encode(out, pos),
            Self::Both(both) => both.encode(out, pos),
        }
    }

    fn encoded_len(&self) -> usize {
        match self {
            Self::Seed(seed) => seed.encoded_len(),
            Self::ExpandedKey(key) => key.encoded_len(),
            Self::Both(both) => both.encoded_len(),
        }
    }

    // A CHOICE has no tag of its own.
    const TAG: Tag = Tag(0);
}
