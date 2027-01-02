//! Key bytes for the binding targets: arbitrary, or one of rind's test keys
//! with an [`Edit`], so a target reaches the paths past a parser's checks
//! without a seed corpus.

// Each target uses some of these.
#![allow(dead_code)]

use std::sync::LazyLock;

use aws_lc_rs::agreement::{self, PrivateKey};
use aws_lc_rs::encoding::{AsDer, PublicKeyX509Der};
use aws_lc_rs::signature::{self, Ed25519KeyPair, KeyPair as _, PqdsaKeyPair};
use libfuzzer_sys::{arbitrary, arbitrary::Arbitrary};

use crate::edit::Edit;

const FILES: &[&[u8]] = &[
    include_bytes!("../../rind/src/high/rsa/rsa2048.pkcs8.der"),
    include_bytes!("../../rind/src/high/rsa/rsa2048.der"),
    include_bytes!("../../rind/src/high/rsa/rsa2048-e34.pub.der"),
    include_bytes!("../../rind/src/high/asn1/testdata/spki-rsa-2k.bin"),
    include_bytes!("../../rind/src/high/asn1/testdata/rsapublickey-1k.bin"),
    include_bytes!("../../rind/src/high/ecdsa/secp256r1.pkcs8.der"),
    include_bytes!("../../rind/src/high/ecdsa/secp256r1.der"),
    include_bytes!("../../rind/src/high/ecdsa/secp384r1.pkcs8.der"),
    include_bytes!("../../rind/src/high/ecdsa/secp384r1.der"),
    include_bytes!("../../rind/src/high/ecdsa/secp521r1.pkcs8.der"),
    include_bytes!("../../rind/src/high/ecdsa/secp521r1.der"),
    include_bytes!("../../rind/src/high/asn1/testdata/spki-ec-nistp256.bin"),
    include_bytes!("../../rind/src/high/asn1/testdata/ed25519-p8v1.bin"),
    include_bytes!("../../rind/src/high/asn1/testdata/ed25519-p8v2.bin"),
    // Keys that spell out their curve's parameters instead of naming it.
    include_bytes!("../../rind-rcgen/tests/data/p256-explicit.pkcs8.der"),
    include_bytes!("../../rind-aws-lc-rs/tests/data/p521-explicit-spki.der"),
];

/// [`FILES`], then the kinds of key no file holds, each made from fixed
/// bytes: every curve's public key bare and in a `SubjectPublicKeyInfo`,
/// X25519's private key, and each ML-DSA set's private and public keys.
pub static KEYS: LazyLock<Vec<Vec<u8>>> = LazyLock::new(|| {
    let mut keys: Vec<_> = FILES.iter().map(|file| file.to_vec()).collect();
    for (algorithm, len) in [
        (&agreement::X25519, 32),
        (&agreement::ECDH_P256, 32),
        (&agreement::ECDH_P384, 48),
        (&agreement::ECDH_P521, 66),
    ] {
        let key = PrivateKey::from_private_key(algorithm, &vec![1; len]).unwrap();
        let public = key.compute_public_key().unwrap();
        let spki: PublicKeyX509Der = public.as_der().unwrap();
        keys.extend([public.as_ref().to_vec(), spki.as_ref().to_vec()]);
    }
    // RFC 8410's PKCS#8 version 1 document, whose key is an OCTET STRING.
    keys.push(
        [
            &[
                0x30, 46, 2, 1, 0, 0x30, 5, 6, 3, 0x2b, 0x65, 0x6e, 4, 34, 4, 32,
            ][..],
            &[1; 32],
        ]
        .concat(),
    );
    let pair = Ed25519KeyPair::from_seed_unchecked(&[1; 32]).unwrap();
    let spki: PublicKeyX509Der = pair.public_key().as_der().unwrap();
    keys.extend([pair.public_key().as_ref().to_vec(), spki.as_ref().to_vec()]);
    for set in [
        &signature::ML_DSA_44_SIGNING,
        &signature::ML_DSA_65_SIGNING,
        &signature::ML_DSA_87_SIGNING,
    ] {
        let pair = PqdsaKeyPair::from_seed(set, &[1; 32]).unwrap();
        let spki: PublicKeyX509Der = pair.public_key().as_der().unwrap();
        keys.extend([
            pair.to_pkcs8v1().unwrap().as_ref().to_vec(),
            pair.public_key().as_ref().to_vec(),
            spki.as_ref().to_vec(),
        ]);
    }
    keys
});

/// Key bytes: arbitrary, or a test key, edited.
#[derive(Arbitrary, Debug)]
pub enum Material {
    Raw(Vec<u8>),
    File(u8, Edit),
}

impl Material {
    pub fn bytes(&self) -> Vec<u8> {
        match self {
            Self::Raw(bytes) => bytes.clone(),
            Self::File(index, edit) => {
                let mut bytes = KEYS[usize::from(*index) % KEYS.len()].clone();
                edit.apply(&mut bytes);
                bytes
            }
        }
    }
}
