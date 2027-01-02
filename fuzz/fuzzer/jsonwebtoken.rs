#![no_main]

//! rind-jsonwebtoken's provider against jsonwebtoken's over aws-lc-rs: under
//! every algorithm, both sign with the same private keys, extract the same
//! public components from them, and take or refuse the same signatures, under
//! the public key in each encoding a caller may give it.

use edit::edited;
use jsonwebtoken::crypto::{CryptoProvider, aws_lc};
use jsonwebtoken::errors::Error;
use jsonwebtoken::jwk::{EllipticCurve, ThumbprintHash};
use jsonwebtoken::{Algorithm, AlgorithmFamily, DecodingKey, EncodingKey};
use libfuzzer_sys::{arbitrary, arbitrary::Arbitrary, fuzz_target};

mod der;
mod edit;
mod fixtures;
mod oracle;

const THEIRS: &CryptoProvider = &aws_lc::DEFAULT_PROVIDER;

const ALGORITHMS: [Algorithm; 12] = [
    Algorithm::HS256,
    Algorithm::HS384,
    Algorithm::HS512,
    Algorithm::ES256,
    Algorithm::ES384,
    Algorithm::EdDSA,
    Algorithm::RS256,
    Algorithm::RS384,
    Algorithm::RS512,
    Algorithm::PS256,
    Algorithm::PS384,
    Algorithm::PS512,
];

#[derive(Arbitrary, Debug)]
struct Input {
    /// Indexes [`ALGORITHMS`].
    algorithm: u8,
    key: fixtures::Material,
    message: Vec<u8>,
    signature: edit::Edit,
    form: Form,
    public: edit::Edit,
}

/// How a public key is given.
#[derive(Arbitrary, Debug)]
enum Form {
    /// The point, the 32 bytes, or the PKCS#1 key.
    Bare,
    /// A `SubjectPublicKeyInfo`.
    Spki,
    /// An RSA key's modulus and exponent, or as [`Self::Bare`].
    Components,
    /// These bytes instead, whatever key signs, if any does.
    Given(fixtures::Material),
}

fuzz_target!(init: refusals(), |input: Input| {
    run(&input);
});

fn run(input: &Input) {
    let ours: &CryptoProvider = &rind_jsonwebtoken::DEFAULT_PROVIDER;
    let algorithm = ALGORITHMS[usize::from(input.algorithm) % ALGORITHMS.len()];
    let key = input.key.bytes();
    for hash in [
        ThumbprintHash::SHA256,
        ThumbprintHash::SHA384,
        ThumbprintHash::SHA512,
    ] {
        let digest = |provider: &CryptoProvider| {
            (provider.key_utils.compute_digest)(&input.message, hash.clone()).unwrap()
        };
        assert_eq!(digest(ours), digest(THEIRS));
    }

    let family = algorithm.family();
    let encoding = match family {
        AlgorithmFamily::Hmac => match EncodingKey::from_secret(&key) {
            Ok(key) => key,
            Err(_) => return,
        },
        AlgorithmFamily::Rsa => EncodingKey::from_rsa_der(&key),
        AlgorithmFamily::Ec => EncodingKey::from_ec_der(&key),
        AlgorithmFamily::Ed => EncodingKey::from_ed_der(&key),
    };

    if let (Form::Given(public), false) = (&input.form, family == AlgorithmFamily::Hmac) {
        given(algorithm, &encoding, &public.bytes(), input);
        return;
    }

    // Both sign, or refuse the key for the same reason, at once or on signing.
    let sign = |provider: &CryptoProvider| {
        (provider.signer_factory)(&algorithm, &encoding)
            .map(|signer| signer.try_sign(&input.message).ok())
            .map_err(Error::into_kind)
    };
    let (signature, theirs) = match (sign(ours), sign(THEIRS)) {
        (Ok(Some(ours)), Ok(Some(theirs))) => (ours, theirs),
        (Ok(None), Ok(None)) => return,
        (Err(ours), Err(theirs)) => return assert_eq!(ours, theirs),
        // An HMAC secret is no DER, whatever its first bytes.
        (Ok(None) | Err(_), Ok(Some(_)))
            if family != AlgorithmFamily::Hmac && der::refused_private(&key) =>
        {
            return;
        }
        (ours, theirs) => panic!("rind: {ours:?}, aws-lc-rs: {theirs:?}"),
    };
    // ECDSA and PSS signatures are randomized.
    if !matches!(
        algorithm,
        Algorithm::ES256
            | Algorithm::ES384
            | Algorithm::PS256
            | Algorithm::PS384
            | Algorithm::PS512
    ) {
        assert_eq!(signature, theirs);
    }

    let (public, decoding) = match family {
        AlgorithmFamily::Hmac => {
            let secret = edited(&key, &input.public);
            match DecodingKey::from_secret(&secret) {
                Ok(key) => (secret, key),
                Err(_) => return,
            }
        }
        _ => public_key(ours, algorithm, &key, input),
    };
    let tampered = edited(&signature, &input.signature);
    for signature in [tampered, signature, theirs] {
        verify(algorithm, &public, &decoding, &input.message, &signature);
    }
}

/// Checks that both take or refuse `signature` of `message` under `decoding`,
/// the public key `public`, returning whether aws-lc-rs takes it.
fn verify(
    algorithm: Algorithm,
    public: &[u8],
    decoding: &DecodingKey,
    message: &[u8],
    signature: &Vec<u8>,
) -> bool {
    let verifies = |provider: &CryptoProvider| {
        (provider.verifier_factory)(&algorithm, decoding)
            .unwrap()
            .verify(message, signature)
            .is_ok()
    };
    let (ours, theirs) = (
        verifies(&rind_jsonwebtoken::DEFAULT_PROVIDER),
        verifies(THEIRS),
    );
    if ours != theirs {
        assert!(
            theirs && refused_public(algorithm, public),
            "rind: {ours}, aws-lc-rs: {theirs}"
        );
    }
    theirs
}

/// An Ed25519 signature by nobody, which the identity, a point of small
/// order, verifies: that point, then a zero scalar.
const FORGED: [u8; 64] = {
    let mut signature = [0; 64];
    signature[0] = 1;
    signature
};

/// Checks the public key `public` as it is given, under a signature by
/// `encoding` if aws-lc-rs signs with it, one nobody made, and each edited.
/// Unlike [`public_key`]'s, this key may be one no private key here gives.
/// Returns whether aws-lc-rs takes any of them.
fn given(algorithm: Algorithm, encoding: &EncodingKey, public: &[u8], input: &Input) -> bool {
    let decoding = decoding_key(algorithm, public);
    let signed = (THEIRS.signer_factory)(&algorithm, encoding)
        .ok()
        .and_then(|signer| signer.try_sign(&input.message).ok());
    let mut verified = false;
    for signature in signed.into_iter().chain([FORGED.to_vec()]) {
        for signature in [edited(&signature, &input.signature), signature] {
            verified |= verify(algorithm, public, &decoding, &input.message, &signature);
        }
    }
    verified
}

/// Checks that each public key rind refuses by design reaches [`verify`] with
/// a signature aws-lc-rs takes, or a mutation would only see both refuse it.
fn refusals() {
    let [explicit, pss, small, small_spki] = fixtures::refused_public();
    let p256 = EncodingKey::from_ec_der(fixtures::P256_PKCS8);
    let rsa = EncodingKey::from_rsa_der(fixtures::RSA_PKCS1);
    let ed25519 = EncodingKey::from_ed_der(&[]);
    for (algorithm, encoding, public) in [
        (Algorithm::ES256, &p256, explicit),
        (Algorithm::PS256, &rsa, pss),
        (Algorithm::EdDSA, &ed25519, small),
        (Algorithm::EdDSA, &ed25519, small_spki),
    ] {
        let input = Input {
            algorithm: 0,
            key: fixtures::Material::Raw(Vec::new()),
            message: b"rind".to_vec(),
            signature: edit::Edit::default(),
            form: Form::Bare,
            public: edit::Edit::default(),
        };
        assert!(given(algorithm, encoding, &public, &input));
        assert!(refused_public(algorithm, &public));
    }
}

/// The public key of the private `key`, whose components both providers
/// extract alike, in the form and with the edit `input` gives.
fn public_key(
    ours: &CryptoProvider,
    algorithm: Algorithm,
    key: &[u8],
    input: &Input,
) -> (Vec<u8>, DecodingKey) {
    const EC_PUBLIC_KEY: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x02, 0x01];
    const P256: &[u8] = &[0x2a, 0x86, 0x48, 0xce, 0x3d, 0x03, 0x01, 0x07];
    const P384: &[u8] = &[0x2b, 0x81, 0x04, 0x00, 0x22];
    const ED25519: &[u8] = &[0x2b, 0x65, 0x70];
    const RSA: &[u8] = &[0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x01, 0x01];
    let oid = |oid| der::encode(0x06, oid);

    /// `$f` from each provider's utilities.
    macro_rules! same {
        ($f:ident($($arg:expr),*)) => {{
            let ours = (ours.key_utils.$f)($($arg),*).unwrap();
            assert_eq!(ours, (THEIRS.key_utils.$f)($($arg),*).unwrap());
            ours
        }};
    }
    let (bare, identifier) = match algorithm.family() {
        AlgorithmFamily::Ec => {
            let (curve, x, y) = same!(ec_pub_components_from_private_key(key, algorithm));
            let curve = match curve {
                EllipticCurve::P256 => P256,
                _ => P384,
            };
            let identifier = [oid(EC_PUBLIC_KEY), oid(curve)].concat();
            ([vec![4], x, y].concat(), identifier)
        }
        AlgorithmFamily::Ed => {
            let x = same!(ed_pub_components_from_private_key(
                key,
                &EllipticCurve::Ed25519
            ));
            (x, oid(ED25519))
        }
        _ => {
            let (n, e) = same!(rsa_pub_components_from_private_key(key));
            if matches!(input.form, Form::Components) {
                let n = edited(&n, &input.public);
                return (Vec::new(), DecodingKey::from_rsa_raw_components(&n, &e));
            }
            // A modulus has its top bit set, unless it is short of a byte.
            let integer = |n: &[u8]| {
                let pad = (n[0] & 0x80 != 0).then_some(0);
                der::encode(
                    0x02,
                    &pad.into_iter().chain(n.iter().copied()).collect::<Vec<_>>(),
                )
            };
            let key = der::encode(0x30, &[integer(&n), integer(&e)].concat());
            (key, [oid(RSA), vec![5, 0]].concat())
        }
    };
    let public = match input.form {
        Form::Spki => {
            let bits = der::encode(0x03, &[&[0], &bare[..]].concat());
            der::encode(0x30, &[der::encode(0x30, &identifier), bits].concat())
        }
        _ => bare,
    };
    let public = edited(&public, &input.public);
    let decoding = decoding_key(algorithm, &public);
    (public, decoding)
}

/// The public key `public` for `algorithm`, which is not an HMAC one. Both
/// providers read an RSA key's components alike.
fn decoding_key(algorithm: Algorithm, public: &[u8]) -> DecodingKey {
    match algorithm.family() {
        AlgorithmFamily::Ec => DecodingKey::from_ec_der(public),
        AlgorithmFamily::Ed => DecodingKey::from_ed_der(public),
        _ => {
            let components = |provider: &CryptoProvider| {
                (provider.key_utils.rsa_pub_components_from_public_key)(public).ok()
            };
            let (ours, theirs) = (
                components(&rind_jsonwebtoken::DEFAULT_PROVIDER),
                components(THEIRS),
            );
            if ours != theirs {
                // rind reads only the sizes it loads, 1017 to 8192 bits.
                let sized = theirs.as_ref().is_none_or(|(n, _)| {
                    let zeros = n.first().map_or(0, |b| b.leading_zeros() as usize);
                    (1017..=8192).contains(&(n.len() * 8 - zeros))
                });
                assert!(ours.is_none() && (refused_rsa(public) || !sized));
            }
            DecodingKey::from_rsa_der(public)
        }
    }
}

/// Whether rind refuses a public `key` by design that aws-lc-rs verifies with.
fn refused_public(algorithm: Algorithm, key: &[u8]) -> bool {
    match algorithm.family() {
        AlgorithmFamily::Ed => {
            der::trailing_spki(key)
                || key
                    .last_chunk::<32>()
                    .is_some_and(oracle::ed25519_small_order)
        }
        AlgorithmFamily::Rsa => refused_rsa(key),
        _ => der::trailing_spki(key) || der::spki_explicit_curve(key),
    }
}

/// As [`refused_public`], of an RSA key.
fn refused_rsa(key: &[u8]) -> bool {
    der::trailing(key) || der::rsa_spki_parameters(key) || der::pss_spki(key)
}
