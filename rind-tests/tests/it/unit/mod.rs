// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

#[cfg(not(feature = "proof"))]
mod aead;
#[cfg(not(feature = "proof"))]
mod ct;
#[cfg(not(feature = "proof"))]
mod high {
    mod agreement;
    mod argon2;
    mod constant_time;
    mod digest;
    mod hkdf;
    mod hmac;
    mod hpke;
    mod kem;
    mod oaep;
    mod signature;
}

#[test]
fn pkcs8_respects_proof() {
    // RFC 8032 test 1's Ed25519 seed in an RFC 8410 PrivateKeyInfo.
    let der = hex::decode(concat!(
        "302e020100300506032b657004220420",
        "9d61b19deffd5a60ba844af492ec2cc4",
        "4449c5697b326919703bac031cae7f60"
    ))
    .unwrap();
    let key = rind::KeyPair::from_pkcs8(&der);
    #[cfg(not(feature = "proof"))]
    assert!(matches!(key, Ok(rind::KeyPair::Ed25519(_))));
    #[cfg(feature = "proof")]
    assert!(matches!(key, Err(rind::Error::KeyRejected(_))));
    assert!(matches!(
        rind::KeyPair::from_pkcs8(&der[..1]),
        Err(rind::Error::KeyRejected(_))
    ));
}
