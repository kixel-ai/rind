#![no_main]

//! rind-object-store's RS256 signer against what object_store's own provider
//! does: rustls-pki-types reads the PEM and aws-lc-rs loads the key. The same
//! text must load, to the same key, unless bytes follow the key in it, which
//! aws-lc-rs ignores and rind refuses.

use aws_lc_rs::rand::SystemRandom;
use aws_lc_rs::signature::{RSA_PKCS1_SHA256, RsaKeyPair};
use libfuzzer_sys::{arbitrary, arbitrary::Arbitrary, fuzz_target};
use object_store::client::SigningAlgorithm;
use rustls_pki_types::PrivateKeyDer;
use rustls_pki_types::pem::PemObject;

mod der;
mod edit;
mod fixtures;
mod pem;

#[derive(Arbitrary, Debug)]
struct Input {
    pem: pem::Text,
    message: Vec<u8>,
}

fuzz_target!(|input: Input| {
    let pem = input.pem.bytes();
    let ours = rind_object_store::default_provider().sign(SigningAlgorithm::RS256, &pem);
    let theirs = reference(&pem);
    if let (Err(_), Some((_, true))) = (&ours, &theirs) {
        return;
    }
    assert_eq!(
        ours.is_ok(),
        theirs.is_some(),
        "rind: {:?}",
        ours.as_ref().err()
    );
    let (Ok(ours), Some((theirs, _))) = (ours, theirs) else {
        return;
    };
    let mut signature = vec![0; theirs.public_modulus_len()];
    theirs
        .sign(
            &RSA_PKCS1_SHA256,
            &SystemRandom::new(),
            &input.message,
            &mut signature,
        )
        .unwrap();
    assert_eq!(ours.sign(&input.message).unwrap(), signature);
});

/// The key rustls-pki-types finds in `pem`, loaded by aws-lc-rs, and whether
/// bytes follow it.
fn reference(pem: &[u8]) -> Option<(RsaKeyPair, bool)> {
    let der = PrivateKeyDer::from_pem_slice(pem).ok()?;
    let trailing = der::trailing(der.secret_der());
    let key = match der {
        PrivateKeyDer::Pkcs8(key) => RsaKeyPair::from_pkcs8(key.secret_pkcs8_der()).ok(),
        PrivateKeyDer::Pkcs1(key) => RsaKeyPair::from_der(key.secret_pkcs1_der()).ok(),
        _ => None,
    };
    Some((key?, trailing))
}
