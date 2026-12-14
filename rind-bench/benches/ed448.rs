// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

mod common;

use std::hint::black_box;

use common::{Dit, dit};

/// RFC 8032 section 7.4's one-octet vector: its public key, message, and
/// signature.
const PUBLIC_KEY: &[u8; 57] = b"\x43\xba\x28\xf4\x30\xcd\xff\x45\x6a\xe5\x31\x54\x5f\x7e\xcd\x0a\xc8\x34\xa5\x5d\x93\x58\xc0\x37\x2b\xfa\x0c\x6c\x67\x98\xc0\x86\x6a\xea\x01\xeb\x00\x74\x28\x02\xb8\x43\x8e\xa4\xcb\x82\x16\x9c\x23\x51\x60\x62\x7b\x4c\x3a\x94\x80";
const MESSAGE: &[u8] = b"\x03";
const SIGNATURE: &[u8; 114] = b"\x26\xb8\xf9\x17\x27\xbd\x62\x89\x7a\xf1\x5e\x41\xeb\x43\xc3\x77\xef\xb9\xc6\x10\xd4\x8f\x23\x35\xcb\x0b\xd0\x08\x78\x10\xf4\x35\x25\x41\xb1\x43\xc4\xb9\x81\xb7\xe1\x8f\x62\xde\x8c\xcd\xf6\x33\xfc\x1b\xf0\x37\xab\x7c\xd7\x79\x80\x5e\x0d\xbc\xc0\xaa\xe1\xcb\xce\xe1\xaf\xb2\xe0\x27\xdf\x36\xbc\x04\xdc\xec\xbf\x15\x43\x36\xc1\x9f\x0a\xf7\xe0\xa6\x47\x29\x05\xe7\x99\xf1\x95\x3d\x2a\x0f\xf3\x34\x8a\xb2\x1a\xa4\xad\xaf\xd1\xd2\x34\x44\x1c\xf8\x07\xc0\x3a\x00";

/// The message the signing rows sign.
const SIGNED: &[u8] = b"\x31\x32\x33\x34\x30\x30";

/// A random 57-byte seed.
fn seed() -> [u8; 57] {
    let mut seed = [0; 57];
    getrandom::fill(&mut seed).unwrap();
    seed
}

// Generate a fresh key and make a seed-only PKCS#8 v1 document of it, the
// form RustCrypto's and OpenSSL's rows write.
mod ed448_keygen {
    use swole::bench;

    use super::*;

    #[bench(setup = dit)]
    fn rind(_dit: &Dit<()>) {
        black_box(rind::ed448::KeyPair::generate().unwrap().to_pkcs8v1());
    }

    /// RustCrypto's seed-only PKCS#8 v1 document of `seed`. Its
    /// `SigningKey::to_pkcs8_der` writes v2, with the public key, so this
    /// encodes a `KeypairBytes` without one.
    fn rustcrypto_pkcs8v1(seed: &[u8; 57]) -> ed448::pkcs8::SecretDocument {
        use ed448::pkcs8::{EncodePrivateKey, KeypairBytes};
        use ed448_goldilocks_signing::SigningKey;

        let key = SigningKey::try_from(&seed[..]).unwrap();
        KeypairBytes {
            secret_key: key.to_bytes().into(),
            public_key: None,
        }
        .to_pkcs8_der()
        .unwrap()
    }

    /// Checks, once, that rind's row writes the same document RustCrypto's
    /// does for one seed, so the rows time the same serialization.
    fn same_format() {
        let seed = seed();
        let ours = rind::ed448::KeyPair::from_seed(&seed).unwrap();
        assert_eq!(
            rustcrypto_pkcs8v1(&seed).as_bytes(),
            ours.to_pkcs8v1().as_ref()
        );
    }

    #[bench(setup = same_format)]
    fn rustcrypto(_: &()) {
        black_box(rustcrypto_pkcs8v1(&seed()));
    }

    #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
    #[bench]
    fn openssl() {
        let key = openssl::pkey::PKey::generate_ed448().unwrap();
        black_box(key.private_key_to_pkcs8().unwrap());
    }
}

// Each library parses the key once, outside the timed call.
mod ed448_verify {
    use swole::bench;

    use super::*;

    fn rind_key() -> Dit<rind::ed448::PublicKey> {
        Dit::hold(rind::ed448::PublicKey::new(PUBLIC_KEY).unwrap())
    }

    #[bench(setup = rind_key)]
    fn rind(public_key: &Dit<rind::ed448::PublicKey>) {
        public_key.verify(MESSAGE, SIGNATURE).unwrap();
    }

    fn rustcrypto_key() -> ed448_goldilocks_signing::VerifyingKey {
        ed448_goldilocks_signing::VerifyingKey::from_bytes(PUBLIC_KEY).unwrap()
    }

    #[bench(setup = rustcrypto_key)]
    fn rustcrypto(public_key: &ed448_goldilocks_signing::VerifyingKey) {
        let signature = ed448_goldilocks_signing::Signature::try_from(&SIGNATURE[..]).unwrap();
        public_key.verify_raw(&signature, MESSAGE).unwrap();
    }

    #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
    fn openssl_key() -> openssl::pkey::PKey<openssl::pkey::Public> {
        use openssl::pkey::{Id, PKey};
        PKey::public_key_from_raw_bytes(PUBLIC_KEY, Id::ED448).unwrap()
    }

    #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
    #[bench(setup = openssl_key)]
    fn openssl(key: &openssl::pkey::PKey<openssl::pkey::Public>) {
        let mut verifier = openssl::sign::Verifier::new_without_digest(key).unwrap();
        assert!(verifier.verify_oneshot(SIGNATURE, MESSAGE).unwrap());
    }
}

mod ed448_sign {
    use swole::bench;

    use super::*;

    fn rind_key() -> Dit<rind::ed448::KeyPair> {
        Dit::hold(rind::ed448::KeyPair::generate().unwrap())
    }

    #[bench(setup = rind_key)]
    fn rind(signing_key: &Dit<rind::ed448::KeyPair>) {
        black_box(signing_key.sign(SIGNED));
    }

    /// A random key, after checking it signs as rind's of the same seed
    /// does: Ed448 is deterministic.
    fn rustcrypto_key() -> ed448_goldilocks_signing::SigningKey {
        let seed = seed();
        let key = ed448_goldilocks_signing::SigningKey::try_from(&seed[..]).unwrap();
        let rind_key = rind::ed448::KeyPair::from_seed(&seed).unwrap();
        assert_eq!(
            key.sign_raw(SIGNED).to_bytes()[..],
            *rind_key.sign(SIGNED).as_ref()
        );
        key
    }

    #[bench(setup = rustcrypto_key)]
    fn rustcrypto(signing_key: &ed448_goldilocks_signing::SigningKey) {
        black_box(signing_key.sign_raw(SIGNED));
    }

    #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
    fn openssl_key() -> openssl::pkey::PKey<openssl::pkey::Private> {
        openssl::pkey::PKey::generate_ed448().unwrap()
    }

    #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
    #[bench(setup = openssl_key)]
    fn openssl(signing_key: &openssl::pkey::PKey<openssl::pkey::Private>) {
        let mut signer = openssl::sign::Signer::new_without_digest(signing_key).unwrap();
        black_box(signer.sign_oneshot_to_vec(SIGNED).unwrap());
    }
}

fn main() {
    swole::main();
}
