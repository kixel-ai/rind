#![no_main]

//! ECDH against aws-lc-rs and an independent oracle for any scalar and peer
//! key: libcrux's X25519, HACL*'s, which rind runs nowhere, and the NIST
//! curves' oracle for this tier. The oracle checks only what aws-lc-rs
//! accepts. A peer key is the fuzzer's bytes, or a point it encodes in one of
//! X9.62's forms.

use aws_lc_rs::agreement as theirs;
use der::spki;
use libfuzzer_sys::arbitrary::{self, Arbitrary, Unstructured};
use libfuzzer_sys::fuzz_target;
use oracle::Nist;
use rind::agreement as ours;

mod der;
mod edit;
mod oracle;

// The operation comes first and takes all the bytes, as it did when it was the
// whole input, so corpora from before the peer's encodings still decode alike:
// its last byte is the one after it, and with none left the peer is as given.
fuzz_target!(|data: &[u8]| {
    let Ok(operation) = Operation::arbitrary_take_rest(Unstructured::new(data)) else {
        return;
    };
    let mut rest = Unstructured::new(data);
    let Ok((_, _, peer)) = <(Operation, u8, Peer)>::arbitrary(&mut rest) else {
        return;
    };
    match operation {
        Operation::X25519 {
            scalar,
            peer: bytes,
        } => {
            let peer = match peer {
                Peer::Bytes(bytes) => bytes,
                _ => bytes.to_vec(),
            };
            check(&ours::X25519, &theirs::X25519, &X25519, &scalar, &peer);
        }
        Operation::P256 {
            scalar,
            peer: bytes,
        } => {
            let peer = peer.encode(&theirs::ECDH_P256, 32, &bytes);
            check(
                &ours::ECDH_P256,
                &theirs::ECDH_P256,
                &oracle::p256(),
                &scalar,
                &peer,
            );
        }
        Operation::P384 {
            scalar,
            peer: bytes,
        } => {
            let peer = peer.encode(&theirs::ECDH_P384, 48, &bytes);
            check(
                &ours::ECDH_P384,
                &theirs::ECDH_P384,
                &oracle::p384(),
                &scalar,
                &peer,
            );
        }
        Operation::P521 {
            scalar,
            peer: bytes,
        } => {
            let peer = peer.encode(&theirs::ECDH_P521, 66, &bytes);
            check(
                &ours::ECDH_P521,
                &theirs::ECDH_P521,
                &oracle::p521(),
                &scalar,
                &peer,
            );
        }
    }
});

/// How the peer key is encoded.
#[derive(Arbitrary, Debug)]
enum Peer {
    /// The operation's bytes.
    Given,
    /// These bytes, of any length.
    Bytes(Vec<u8>),
    /// The operation's x-coordinate, compressed, with y odd or even. Half of
    /// all are on the curve.
    Compressed(bool),
    /// The public key of the operation's bytes as a scalar, in this form, and
    /// tampered with.
    Point(Form, edit::Edit),
}

/// X9.62's forms of a point.
#[derive(Arbitrary, Debug)]
enum Form {
    Uncompressed,
    Compressed,
    /// Its prefix gives y's parity, or the other one if `false`.
    Hybrid(bool),
}

impl Peer {
    /// The encoding, on the NIST curve of `algorithm`, whose field elements
    /// are `len` bytes, for the operation's `bytes`, an uncompressed point's.
    fn encode(self, algorithm: &'static theirs::Algorithm, len: usize, bytes: &[u8]) -> Vec<u8> {
        match self {
            Self::Given => bytes.to_vec(),
            Self::Bytes(bytes) => bytes,
            Self::Compressed(odd) => [&[2 | u8::from(odd)], &bytes[1..=len]].concat(),
            Self::Point(form, edit) => {
                let mut scalar = bytes[1..=len].to_vec();
                // Most of P-521's scalars are over its order otherwise.
                if len == 66 {
                    scalar[0] &= 1;
                }
                let Ok(key) = theirs::PrivateKey::from_private_key(algorithm, &scalar) else {
                    return bytes.to_vec();
                };
                let mut point = key.compute_public_key().unwrap().as_ref().to_vec();
                let odd = point.last().unwrap() & 1;
                match form {
                    Form::Uncompressed => {}
                    Form::Compressed => {
                        point[0] = 2 | odd;
                        point.truncate(1 + len);
                    }
                    Form::Hybrid(true) => point[0] = 6 | odd,
                    Form::Hybrid(false) => point[0] = 7 ^ odd,
                }
                edit.apply(&mut point);
                point
            }
        }
    }
}

/// The ECDH an independent oracle computes.
trait Independent {
    fn public_key(&self, scalar: &[u8]) -> Vec<u8>;
    fn agree(&self, scalar: &[u8], peer: &[u8]) -> Option<Vec<u8>>;
}

impl<T: Nist> Independent for T {
    fn public_key(&self, scalar: &[u8]) -> Vec<u8> {
        Nist::public_key(self, scalar)
    }

    fn agree(&self, scalar: &[u8], peer: &[u8]) -> Option<Vec<u8>> {
        Nist::agree(self, scalar, &der::unhybrid(peer))
    }
}

/// libcrux's X25519.
struct X25519;

impl Independent for X25519 {
    fn public_key(&self, scalar: &[u8]) -> Vec<u8> {
        let mut public = [0u8; 32];
        libcrux_curve25519::secret_to_public(&mut public, scalar.try_into().unwrap());
        public.to_vec()
    }

    fn agree(&self, scalar: &[u8], peer: &[u8]) -> Option<Vec<u8>> {
        let mut secret = [0u8; 32];
        libcrux_curve25519::ecdh(
            &mut secret,
            peer.try_into().unwrap(),
            scalar.try_into().unwrap(),
        )
        .ok()?;
        Some(secret.to_vec())
    }
}

// Both load the fuzzed scalar, which checks our base and variable-base
// multiplication against aws-lc-rs's and the oracle's, and agree with the
// fuzzed peer key.
fn check(
    ours_algorithm: &'static ours::Algorithm,
    theirs_algorithm: &'static theirs::Algorithm,
    independent: &impl Independent,
    scalar: &[u8],
    peer: &[u8],
) {
    let ours_key = ours::PrivateKey::from_scalar(ours_algorithm, scalar);
    let theirs_key = theirs::PrivateKey::from_private_key(theirs_algorithm, scalar);
    assert_eq!(ours_key.is_ok(), theirs_key.is_ok());
    let (Ok(ours_key), Ok(theirs_key)) = (ours_key, theirs_key) else {
        return;
    };
    let ours_public = ours_key.public_key();
    let theirs_public = theirs_key.compute_public_key().unwrap();
    assert_eq!(ours_public.as_ref(), theirs_public.as_ref());
    assert_eq!(ours_public.as_ref(), independent.public_key(scalar));

    // Both accept or refuse the same peer key, and agree on the secret. Alone,
    // rind takes only TLS's uncompressed point, and the others through
    // `PublicKey`.
    let loaded = ours::PublicKey::new(ours_algorithm, peer);
    let ours_secret = loaded.and_then(|peer| ours_key.agree(peer.as_ref()));
    let direct = ours_key.agree(peer);
    let nist = scalar.len() != 32 || peer.len() != 32;
    if nist && matches!(peer.first(), Some(0x02 | 0x03 | 0x06 | 0x07)) {
        assert!(direct.is_err());
    } else {
        assert_eq!(
            direct.as_ref().ok().map(AsRef::as_ref),
            ours_secret.as_ref().ok().map(AsRef::as_ref)
        );
    }
    let theirs_secret = theirs::agree(
        &theirs_key,
        theirs::UnparsedPublicKey::new(theirs_algorithm, peer),
        (),
        |secret| Ok(secret.to_vec()),
    );
    match (ours_secret, theirs_secret) {
        (Ok(ours), Ok(theirs)) => {
            assert_eq!(ours.as_ref(), &theirs[..]);
            assert_eq!(Some(theirs), independent.agree(scalar, peer));
        }
        (Err(_), Err(())) => {}
        // aws-lc-rs also takes a `SubjectPublicKeyInfo`, which rind has its
        // own loader for.
        (Err(_), Ok(_)) if spki(peer) => {}
        (ours, theirs) => panic!("rind: {:?}, aws-lc-rs: {:?}", ours.err(), theirs.err()),
    }
}

#[derive(Arbitrary, Debug)]
enum Operation {
    X25519 { scalar: [u8; 32], peer: [u8; 32] },
    P256 { scalar: [u8; 32], peer: [u8; 65] },
    P384 { scalar: [u8; 48], peer: [u8; 97] },
    P521 { scalar: [u8; 66], peer: [u8; 133] },
}
