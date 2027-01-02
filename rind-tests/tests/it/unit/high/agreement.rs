// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use rind::agreement::*;
use rind_test_support::vectors::Acvp;

use crate::unit::ct;

#[test]
fn acvp_x25519_key_gen() {
    for group in rind_test_support::vectors::acvp("XECDH-keyGen-RFC7748") {
        for test in group.tests() {
            let key = PrivateKey::<X25519>::from_scalar(&test.hex("privateKey")).unwrap();
            assert_eq!(key.public_key().as_ref(), test.hex("publicKey"));
        }
    }
}

/// ACVP checks only an X25519 public key's length.
#[test]
fn acvp_x25519_key_ver() {
    for group in rind_test_support::vectors::acvp("XECDH-keyVer-RFC7748") {
        for test in group.tests() {
            let valid = PublicKey::<X25519>::new(&test.hex("publicKey")).is_ok();
            assert_eq!(valid, test.flag("testPassed"), "{}", test.str("reason"));
        }
    }
}

#[test]
fn acvp_x25519() {
    for group in rind_test_support::vectors::acvp("XECDH-SSC-RFC7748") {
        for test in group.tests() {
            let key = PrivateKey::<X25519>::from_scalar(&test.hex("privateIut")).unwrap();
            assert_eq!(key.public_key().as_ref(), test.hex("publicIut"));
            let peer = PublicKey::new(&test.hex("publicServer"));
            let shared = peer.and_then(|peer| key.agree(&peer));
            match test.flag("testPassed") {
                true => assert_eq!(public(&shared.unwrap()), test.hex("z")),
                false => assert!(shared.is_err()),
            }
        }
    }
}

fn public<A: Algorithm>(secret: &SharedSecret<A>) -> Vec<u8> {
    let mut secret = secret.as_ref().to_vec();
    ct::public_slice(&mut secret);
    secret
}

#[test]
fn agrees() {
    fn check<A: Algorithm>() {
        let alice = PrivateKey::<A>::generate().unwrap();
        let bob = PrivateKey::<A>::generate().unwrap();

        let alice_secret = public(&alice.agree(bob.public_key()).unwrap());
        let bob_secret = public(&bob.agree(alice.public_key()).unwrap());
        assert_eq!(alice_secret, bob_secret);
        // A key agrees again, with the same result.
        assert_eq!(
            public(&alice.agree(bob.public_key()).unwrap()),
            alice_secret
        );
        // A peer parsed from the bytes it sends is the peer itself.
        let sent = PublicKey::new(bob.public_key().as_ref()).unwrap();
        assert_eq!(public(&alice.agree(&sent).unwrap()), alice_secret);
    }
    check::<X25519>();
    check::<EcdhP256>();
    check::<EcdhP384>();
    check::<EcdhP521>();
}

#[test]
fn round_trips() {
    fn check<A: Algorithm>() {
        let key = PrivateKey::<A>::generate().unwrap();
        let peer = PrivateKey::<A>::generate().unwrap();
        let secret = public(&key.agree(peer.public_key()).unwrap());

        let scalar = key.to_scalar();
        let pkcs8 = key.to_pkcs8();
        for loaded in [
            PrivateKey::<A>::from_scalar(scalar.as_ref()).unwrap(),
            PrivateKey::<A>::from_pkcs8(pkcs8.as_ref()).unwrap(),
        ] {
            assert_eq!(loaded.public_key().as_ref(), key.public_key().as_ref());
            assert_eq!(public(&loaded.agree(peer.public_key()).unwrap()), secret);
            let (loaded_scalar, loaded_pkcs8) = (loaded.to_scalar(), loaded.to_pkcs8());
            let loaded_scalar = ct::public_bytes(loaded_scalar.as_ref());
            let scalar = ct::public_bytes(scalar.as_ref());
            let pkcs8 = ct::public_bytes(pkcs8.as_ref());
            assert_eq!(loaded_scalar.as_ref(), scalar.as_ref());
            assert_eq!(loaded_pkcs8.as_ref(), pkcs8.as_ref());
        }
    }
    check::<X25519>();
    check::<EcdhP256>();
    check::<EcdhP384>();
    check::<EcdhP521>();
}

// RFC 8410 nests the scalar's OCTET STRING in PKCS#8's, ending the document:
// one a byte short, with every length that holds it cut to match, is refused.
#[test]
fn montgomery_pkcs8_refuses_a_short_scalar() {
    let key = PrivateKey::<X25519>::generate().unwrap();
    let mut der = ct::public_bytes(key.to_pkcs8().as_ref()).as_ref().to_vec();
    der.pop();
    let scalar = der.len() - 31;
    for length in [1, scalar - 3, scalar - 1] {
        der[length] -= 1;
    }
    assert_eq!(der[scalar - 4..scalar], [4, 33, 4, 31]);
    assert!(matches!(
        PrivateKey::<X25519>::from_pkcs8(&der),
        Err(rind::Error::KeyRejected(_))
    ));
}
