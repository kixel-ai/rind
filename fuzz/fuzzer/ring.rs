#![no_main]

//! rind-ring against ring: the DER readers both expose, the private keys
//! each loads from PKCS#8, DER, and components, what those sign, and the
//! signatures and public keys each verifies. The same inputs load, to the
//! same public key, but for what rind-ring's README lists.

use der::elements;
use edit::edited;
use libfuzzer_sys::{arbitrary, arbitrary::Arbitrary, fuzz_target};
use num_bigint::BigUint;
use rind_ring as ours;
use ring as theirs;
use ring::signature::KeyPair as _;

mod der;
mod edit;
mod fixtures;
mod io_der;
mod oracle;

#[derive(Arbitrary, Debug)]
enum Input {
    Der(Vec<u8>),
    Rsa {
        load: Rsa,
        /// Indexes the encodings [`rsa`] signs with.
        encoding: u8,
        message: Vec<u8>,
        signature: edit::Edit,
    },
    Ecdsa {
        load: Ecdsa,
        /// Indexes [`Ecdsa`]'s algorithms.
        algorithm: u8,
        message: Vec<u8>,
        signature: edit::Edit,
        public: edit::Edit,
    },
    Ed25519 {
        load: Ed25519,
        message: Vec<u8>,
        signature: edit::Edit,
        public: edit::Edit,
    },
}

#[derive(Arbitrary, Debug)]
enum Rsa {
    Pkcs8(fixtures::Material),
    Der(fixtures::Material),
    /// The test key's integers, with zeros before and an edit of one.
    Components {
        field: u8,
        zeros: u8,
        edit: edit::Edit,
    },
}

#[derive(Arbitrary, Debug)]
enum Ecdsa {
    Pkcs8(fixtures::Material),
    /// The first bytes as a scalar, with its own public key, edited.
    Scalar {
        scalar: Vec<u8>,
        public: edit::Edit,
    },
}

#[derive(Arbitrary, Debug)]
enum Ed25519 {
    Pkcs8(fixtures::Material),
    Pkcs8MaybeUnchecked(fixtures::Material),
    Seed { seed: Vec<u8>, public: edit::Edit },
    SeedUnchecked(Vec<u8>),
}

fuzz_target!(|input: Input| {
    match input {
        Input::Der(input) => {
            let ours = io_der::read_der!(ours, untrusted, &input);
            assert_eq!(ours, io_der::read_der!(theirs, untrusted, &input));
        }
        Input::Rsa {
            load,
            encoding,
            message,
            signature,
        } => rsa(&load, encoding, &message, &signature),
        Input::Ecdsa {
            load,
            algorithm,
            message,
            signature,
            public,
        } => ecdsa(&load, algorithm, &message, &signature, &public),
        Input::Ed25519 {
            load,
            message,
            signature,
            public,
        } => ed25519(&load, &message, &signature, &public),
    }
});

fn rsa(load: &Rsa, encoding: u8, message: &[u8], signature: &edit::Edit) {
    // Each crate's key, and the integers it has, if they parse.
    let (ours, theirs, integers) = match load {
        Rsa::Pkcs8(key) => {
            let key = key.bytes();
            let pkcs1 = der::sequence(&key).and_then(|fields| elements(fields).nth(2));
            (
                ours::rsa::KeyPair::from_pkcs8(&key),
                theirs::rsa::KeyPair::from_pkcs8(&key),
                pkcs1.map_or(Vec::new(), |(_, pkcs1)| integers(pkcs1)),
            )
        }
        Rsa::Der(key) => {
            let key = key.bytes();
            (
                ours::rsa::KeyPair::from_der(&key),
                theirs::rsa::KeyPair::from_der(&key),
                integers(&key),
            )
        }
        Rsa::Components { field, zeros, edit } => {
            let mut stripped = integers(fixtures::RSA_PKCS1);
            let field = usize::from(*field) % stripped.len();
            stripped[field] = edited(&stripped[field], edit);
            let mut padded = stripped.clone();
            padded[field].splice(..0, vec![0; usize::from(*zeros % 4)]);
            macro_rules! components {
                ($c:ident, $integers:expr) => {{
                    use $c::rsa::{KeyPair, KeyPairComponents, PublicKeyComponents};
                    let [n, e, d, p, q, dp, dq, qi] = &$integers[..] else {
                        unreachable!()
                    };
                    KeyPair::from_components(&KeyPairComponents {
                        public_key: PublicKeyComponents { n, e },
                        d,
                        p,
                        q,
                        dP: dp,
                        dQ: dq,
                        qInv: qi,
                    })
                }};
            }
            // rind takes private integers however wide their encoding is, so
            // zeros before one must change nothing, where ring refuses them.
            let theirs = match field {
                0 | 1 => components!(theirs, padded),
                _ => components!(theirs, stripped),
            };
            (components!(ours, padded), theirs, stripped)
        }
    };
    /// Each crate's signature by `$key` under the encoding picked, and the
    /// algorithm that verifies it.
    macro_rules! sign {
        ($c:ident, $key:expr) => {{
            use $c::signature::*;
            let encodings: [(&'static dyn RsaEncoding, &RsaParameters); 6] = [
                (&RSA_PKCS1_SHA256, &RSA_PKCS1_2048_8192_SHA256),
                (&RSA_PKCS1_SHA384, &RSA_PKCS1_2048_8192_SHA384),
                (&RSA_PKCS1_SHA512, &RSA_PKCS1_2048_8192_SHA512),
                (&RSA_PSS_SHA256, &RSA_PSS_2048_8192_SHA256),
                (&RSA_PSS_SHA384, &RSA_PSS_2048_8192_SHA384),
                (&RSA_PSS_SHA512, &RSA_PSS_2048_8192_SHA512),
            ];
            let (encoding, algorithm) = encodings[usize::from(encoding) % encodings.len()];
            let mut signature = vec![0; $key.public().modulus_len()];
            let random = $c::rand::SystemRandom::new();
            let signed = $key.sign(encoding, &random, message, &mut signature);
            (signed.map(|()| signature), algorithm)
        }};
    }
    let (ours, theirs) = match (ours, theirs) {
        (Ok(ours), Ok(theirs)) => (ours, theirs),
        (Err(_), Err(_)) => return,
        // ring never reads `d` past its size, and finds a wrong `e` or CRT
        // exponent only as it signs.
        (Err(_), Ok(theirs)) => {
            let signs = sign!(theirs, theirs).0.is_ok();
            assert!(!signs || wrong_exponent(&integers), "refused a sound key");
            return;
        }
        (Ok(_), Err(e)) => panic!("took a key ring refuses: {e}"),
    };
    let public = ours.public().as_ref();
    assert_eq!(public, theirs.public().as_ref());
    assert_eq!(ours.public().modulus_len(), theirs.public().modulus_len());

    let ((our_signature, our_algorithm), (their_signature, their_algorithm)) =
        (sign!(ours, ours), sign!(theirs, theirs));
    let (our_signature, their_signature) = (our_signature.unwrap(), their_signature.unwrap());
    if encoding % 6 < 3 {
        assert_eq!(our_signature, their_signature);
    }
    let tampered = edited(&our_signature, signature);
    for signature in [our_signature, their_signature, tampered] {
        let verified = ours::signature::UnparsedPublicKey::new(our_algorithm, public)
            .verify(message, &signature)
            .is_ok();
        assert_eq!(
            verified,
            theirs::signature::UnparsedPublicKey::new(their_algorithm, public)
                .verify(message, &signature)
                .is_ok()
        );
    }
}

/// The integers of the PKCS#1 private key `pkcs1` after its version, without
/// DER's sign bytes, up to the first that does not parse.
fn integers(pkcs1: &[u8]) -> Vec<Vec<u8>> {
    elements(der::sequence(pkcs1).unwrap_or_default())
        .skip(1)
        .map(|(_, integer)| integer.strip_prefix(&[0]).unwrap_or(integer).to_vec())
        .collect()
}

/// Whether the private exponent among a key's `integers` does not invert its
/// public one, modulo each prime less one.
fn wrong_exponent(integers: &[Vec<u8>]) -> bool {
    let [_, e, d, p, q, ..] = integers else {
        return false;
    };
    let [e, d, p, q] = [e, d, p, q].map(|integer| BigUint::from_bytes_be(integer));
    let one = BigUint::from(1u8);
    [p, q]
        .into_iter()
        .any(|prime| &e * &d % (prime - &one) != one)
}

fn ecdsa(load: &Ecdsa, algorithm: u8, message: &[u8], signature: &edit::Edit, public: &edit::Edit) {
    /// The signing algorithm picked, and the one that verifies it.
    macro_rules! algorithm {
        ($c:ident) => {{
            use $c::signature::*;
            let algorithms: [(&EcdsaSigningAlgorithm, &EcdsaVerificationAlgorithm); 4] = [
                (&ECDSA_P256_SHA256_ASN1_SIGNING, &ECDSA_P256_SHA256_ASN1),
                (&ECDSA_P256_SHA256_FIXED_SIGNING, &ECDSA_P256_SHA256_FIXED),
                (&ECDSA_P384_SHA384_ASN1_SIGNING, &ECDSA_P384_SHA384_ASN1),
                (&ECDSA_P384_SHA384_FIXED_SIGNING, &ECDSA_P384_SHA384_FIXED),
            ];
            algorithms[usize::from(algorithm) % algorithms.len()]
        }};
    }
    let (our_signing, our_verifying) = algorithm!(ours);
    let (their_signing, their_verifying) = algorithm!(theirs);
    let our_random = ours::rand::SystemRandom::new();
    let their_random = theirs::rand::SystemRandom::new();
    let (ours, theirs) = match load {
        Ecdsa::Pkcs8(key) => {
            let key = key.bytes();
            (
                ours::signature::EcdsaKeyPair::from_pkcs8(our_signing, &key, &our_random),
                theirs::signature::EcdsaKeyPair::from_pkcs8(their_signing, &key, &their_random),
            )
        }
        Ecdsa::Scalar { scalar, public } => {
            let nist: &dyn Fn(&[u8]) -> Vec<u8> = match algorithm % 4 {
                0 | 1 => &|scalar| oracle::Nist::public_key(&oracle::p256(), scalar),
                _ => &|scalar| oracle::Nist::public_key(&oracle::p384(), scalar),
            };
            let curve = [
                &aws_lc_rs::agreement::ECDH_P256,
                &aws_lc_rs::agreement::ECDH_P384,
            ][usize::from(algorithm % 4 / 2)];
            let sound = aws_lc_rs::agreement::PrivateKey::from_private_key(curve, scalar).is_ok()
                && scalar.len() == [32, 48][usize::from(algorithm % 4 / 2)];
            let point = if sound { nist(scalar) } else { vec![4; 65] };
            let point = edited(&point, public);
            (
                ours::signature::EcdsaKeyPair::from_private_key_and_public_key(
                    our_signing,
                    scalar,
                    &point,
                    &our_random,
                ),
                theirs::signature::EcdsaKeyPair::from_private_key_and_public_key(
                    their_signing,
                    scalar,
                    &point,
                    &their_random,
                ),
            )
        }
    };
    assert_eq!(
        ours.is_ok(),
        theirs.is_ok(),
        "rind: {:?}, ring: {:?}",
        ours.as_ref().err(),
        theirs.as_ref().err()
    );
    let (Ok(ours), Ok(theirs)) = (ours, theirs) else {
        return;
    };
    let point = ours::signature::KeyPair::public_key(&ours).as_ref();
    assert_eq!(point, theirs.public_key().as_ref());

    let our_signature = ours.sign(&our_random, message).unwrap().as_ref().to_vec();
    let their_signature = theirs
        .sign(&their_random, message)
        .unwrap()
        .as_ref()
        .to_vec();
    let tampered = edited(&our_signature, signature);
    let other = edited(point, public);
    for (point, signature) in [
        (point, &our_signature),
        (point, &their_signature),
        (point, &tampered),
        (&other, &our_signature),
    ] {
        let verified = ours::signature::UnparsedPublicKey::new(our_verifying, point)
            .verify(message, signature)
            .is_ok();
        assert_eq!(
            verified,
            theirs::signature::UnparsedPublicKey::new(their_verifying, point)
                .verify(message, signature)
                .is_ok()
        );
    }
}

fn ed25519(load: &Ed25519, message: &[u8], signature: &edit::Edit, public: &edit::Edit) {
    /// `$load` with `KeyPair` as each crate's.
    macro_rules! both {
        (|$pair:ident| $load:expr) => {{
            let ours = {
                type $pair = ours::signature::Ed25519KeyPair;
                $load
            };
            type $pair = theirs::signature::Ed25519KeyPair;
            (ours, $load)
        }};
    }
    let (ours, theirs) = match load {
        Ed25519::Pkcs8(key) => {
            let key = key.bytes();
            both!(|KeyPair| KeyPair::from_pkcs8(&key))
        }
        Ed25519::Pkcs8MaybeUnchecked(key) => {
            let key = key.bytes();
            both!(|KeyPair| KeyPair::from_pkcs8_maybe_unchecked(&key))
        }
        Ed25519::Seed { seed, public } => {
            let key = match <[u8; 32]>::try_from(&seed[..]) {
                Ok(seed) => rind::ed25519::KeyPair::from_seed(&seed)
                    .public_key()
                    .as_ref()
                    .to_vec(),
                Err(_) => vec![0; 32],
            };
            let key = edited(&key, public);
            both!(|KeyPair| KeyPair::from_seed_and_public_key(seed, &key))
        }
        Ed25519::SeedUnchecked(seed) => {
            both!(|KeyPair| KeyPair::from_seed_unchecked(seed))
        }
    };
    assert_eq!(
        ours.is_ok(),
        theirs.is_ok(),
        "rind: {:?}, ring: {:?}",
        ours.as_ref().err(),
        theirs.as_ref().err()
    );
    let (Ok(ours), Ok(theirs)) = (ours, theirs) else {
        return;
    };
    let key = ours::signature::KeyPair::public_key(&ours).as_ref();
    assert_eq!(key, theirs.public_key().as_ref());
    let signed = ours.sign(message);
    assert_eq!(signed.as_ref(), theirs.sign(message).as_ref());

    let tampered = edited(signed.as_ref(), signature);
    let other = edited(key, public);
    for (key, signature) in [
        (key, signed.as_ref()),
        (key, &tampered),
        (&other, signed.as_ref()),
    ] {
        let verified = ours::signature::UnparsedPublicKey::new(&ours::signature::ED25519, key)
            .verify(message, signature)
            .is_ok();
        let theirs = theirs::signature::UnparsedPublicKey::new(&theirs::signature::ED25519, key)
            .verify(message, signature)
            .is_ok();
        // rind refuses a key of small order.
        let small = <&[u8; 32]>::try_from(key).is_ok_and(oracle::ed25519_small_order);
        assert_eq!(verified, theirs && !small);
    }
}
