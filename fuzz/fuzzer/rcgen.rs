#![no_main]

//! rind-rcgen's key loaders against rcgen's own, over aws-lc-rs and the `pem`
//! crate: the same documents must load, to the same public key and DER, and
//! what rind's key signs must verify under rcgen's.

use aws_lc_rs::signature as verify;
use libfuzzer_sys::{arbitrary, arbitrary::Arbitrary, fuzz_target};
use rcgen::{PublicKeyData, SignatureAlgorithm, SigningKey};
use rustls_pki_types::{PrivateKeyDer, PrivatePkcs1KeyDer, PrivatePkcs8KeyDer, PrivateSec1KeyDer};

mod der;
mod edit;
mod fixtures;
mod pem;

#[derive(Arbitrary, Debug)]
struct Input {
    load: Load,
    /// Indexes [`ALGORITHMS`].
    algorithm: u8,
    message: Vec<u8>,
}

#[derive(Arbitrary, Debug)]
enum Load {
    Pkcs8Der(fixtures::Material),
    Der(fixtures::Material),
    Pem(pem::Text),
    Pkcs8Pem(pem::Text),
    PemAndAlgorithm(pem::Text),
    /// Under a label of its own, which may not be the key's encoding.
    Labeled(Label, fixtures::Material),
}

/// The encodings `rustls_pki_types` labels a private key with.
#[derive(Arbitrary, Debug)]
enum Label {
    Pkcs1,
    Sec1,
    Pkcs8,
}

/// The algorithms rind-rcgen has, and aws-lc-rs's verifiers of them.
const ALGORITHMS: [(&SignatureAlgorithm, &dyn verify::VerificationAlgorithm); 6] = [
    (
        &rcgen::PKCS_ECDSA_P256_SHA256,
        &verify::ECDSA_P256_SHA256_ASN1,
    ),
    (
        &rcgen::PKCS_ECDSA_P384_SHA384,
        &verify::ECDSA_P384_SHA384_ASN1,
    ),
    (&rcgen::PKCS_ED25519, &verify::ED25519),
    (&rcgen::PKCS_RSA_SHA256, &verify::RSA_PKCS1_2048_8192_SHA256),
    (&rcgen::PKCS_RSA_SHA384, &verify::RSA_PKCS1_2048_8192_SHA384),
    (&rcgen::PKCS_RSA_SHA512, &verify::RSA_PKCS1_2048_8192_SHA512),
];

/// What `$load` gives with `KeyPair` as each crate's, which must agree.
macro_rules! both {
    ($input:expr, $key:expr, |$pair:ident| $load:expr) => {{
        let ours = {
            type $pair = rind_rcgen::KeyPair;
            $load
        };
        let theirs = {
            type $pair = rcgen::KeyPair;
            $load
        };
        compare($input, $key, ours, theirs);
    }};
}

fuzz_target!(|input: Input| {
    let algorithm = ALGORITHMS[usize::from(input.algorithm) % ALGORITHMS.len()].0;
    match &input.load {
        Load::Pkcs8Der(key) => {
            let key = key.bytes();
            let der = PrivatePkcs8KeyDer::from(&key[..]);
            both!(&input, &key, |KeyPair| {
                KeyPair::from_pkcs8_der_and_sign_algo(&der, algorithm)
            });
        }
        Load::Der(key) => {
            let key = key.bytes();
            let Ok(der) = PrivateKeyDer::try_from(&key[..]) else {
                return;
            };
            labeled(&input, &key, &der, algorithm);
        }
        Load::Pem(text) => with_pem(text, |pem, key| {
            both!(&input, key, |KeyPair| KeyPair::from_pem(pem));
        }),
        Load::Pkcs8Pem(text) => with_pem(text, |pem, key| {
            both!(
                &input,
                key,
                |KeyPair| KeyPair::from_pkcs8_pem_and_sign_algo(pem, algorithm)
            );
        }),
        Load::PemAndAlgorithm(text) => with_pem(text, |pem, key| {
            both!(&input, key, |KeyPair| KeyPair::from_pem_and_sign_algo(
                pem, algorithm
            ));
        }),
        Load::Labeled(label, key) => {
            let key = key.bytes();
            let der = match label {
                Label::Pkcs1 => PrivatePkcs1KeyDer::from(&key[..]).into(),
                Label::Sec1 => PrivateSec1KeyDer::from(&key[..]).into(),
                Label::Pkcs8 => PrivatePkcs8KeyDer::from(&key[..]).into(),
            };
            labeled(&input, &key, &der, algorithm);
        }
    }
});

/// Loads `der`, which holds `key`, for `algorithm` and for whichever it fits.
fn labeled(
    input: &Input,
    key: &[u8],
    der: &PrivateKeyDer<'_>,
    algorithm: &'static SignatureAlgorithm,
) {
    both!(input, key, |KeyPair| KeyPair::from_der_and_sign_algo(
        der, algorithm
    ));
    both!(input, key, |KeyPair| KeyPair::try_from(der));
}

/// Runs `check` on `text` and the DER in it, if it is UTF-8, as rcgen takes it.
fn with_pem(text: &pem::Text, check: impl Fn(&str, &[u8])) {
    if let Ok(text) = String::from_utf8(text.bytes()) {
        let key = ::pem::parse(&text).map(|pem| pem.into_contents());
        check(&text, &key.unwrap_or_default());
    }
}

fn compare(
    input: &Input,
    key: &[u8],
    ours: Result<rind_rcgen::KeyPair, rcgen::Error>,
    theirs: Result<rcgen::KeyPair, rcgen::Error>,
) {
    let (ours, theirs) = match (ours, theirs) {
        (Ok(ours), Ok(theirs)) => (ours, theirs),
        (Err(_), Err(_)) => return,
        (Err(_), Ok(theirs)) if refused(key, &theirs) => return,
        (ours, theirs) => panic!("rind: {:?}, rcgen: {:?}", ours.err(), theirs.err()),
    };
    assert_eq!(ours.algorithm(), theirs.algorithm());
    assert_eq!(ours.der_bytes(), theirs.der_bytes());
    assert_eq!(ours.serialized_der(), theirs.serialized_der());
    assert_eq!(ours.serialize_pem(), theirs.serialize_pem());
    assert_eq!(ours.public_key_pem(), theirs.public_key_pem());

    let (_, verifier) = ALGORITHMS
        .into_iter()
        .find(|(algorithm, _)| *algorithm == ours.algorithm())
        .unwrap();
    let signature = SigningKey::sign(&ours, &input.message).unwrap();
    verify::UnparsedPublicKey::new(verifier, theirs.der_bytes())
        .verify(&input.message, &signature)
        .unwrap();
}

/// Whether rind refuses `key`, which rcgen loads as `theirs`, by design.
fn refused(key: &[u8], theirs: &rcgen::KeyPair) -> bool {
    // rcgen names P-521's and ML-DSA's algorithms only with its aws-lc-rs
    // feature, which rind-rcgen goes without.
    let unnamed = ALGORITHMS
        .iter()
        .all(|(algorithm, _)| *algorithm != theirs.algorithm());
    unnamed || der::refused_private(key)
}
