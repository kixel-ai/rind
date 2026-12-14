mod common;

use std::hint::black_box;

use common::{Dit, dit};

// RFC 8032 section 7.4 test vector 2 (empty context, message = [0x03]).
const PUBLIC_KEY: &[u8; 57] = &[
    0x3e, 0xb7, 0xa8, 0x29, 0xb0, 0xcd, 0x20, 0xf5, 0xbc, 0xfc, 0x0b, 0x59, 0x9b, 0x6f, 0xec, 0xcf,
    0x67, 0x00, 0xd9, 0xeb, 0xaa, 0x9d, 0xa9, 0x96, 0xf7, 0xbd, 0x0b, 0xae, 0x0f, 0xfb, 0x47, 0x54,
    0x1f, 0x9c, 0x42, 0x69, 0x40, 0x28, 0x3b, 0x2d, 0x1c, 0x86, 0x6e, 0x6d, 0x5d, 0x58, 0x5d, 0x99,
    0xc4, 0x47, 0xa7, 0x9d, 0x80, 0x05, 0x0d, 0xc9, 0x80,
];
const MESSAGE: &[u8] = &[0x03];
const SIGNATURE: &[u8; 114] = &[
    0x26, 0xba, 0x2f, 0x2a, 0x85, 0x2e, 0xc3, 0x16, 0x23, 0x0a, 0x97, 0xd8, 0xc2, 0x08, 0x2e, 0x38,
    0x56, 0x85, 0x7f, 0x76, 0x8f, 0xc5, 0x19, 0xc1, 0x11, 0x9c, 0x89, 0x6e, 0x41, 0x3f, 0x5a, 0x1c,
    0x15, 0x93, 0x67, 0x16, 0xbe, 0x93, 0x39, 0x98, 0xef, 0x4d, 0x85, 0x94, 0x1d, 0x6d, 0xf9, 0x0f,
    0xc6, 0x27, 0x51, 0x01, 0x6c, 0xc3, 0x4c, 0x0b, 0x00, 0x1c, 0x72, 0xd7, 0xb2, 0xa2, 0x76, 0x6d,
    0x07, 0x99, 0x89, 0x3c, 0x6d, 0x03, 0x3d, 0x57, 0x0b, 0x8c, 0xdf, 0xc0, 0x0b, 0x73, 0x2f, 0x19,
    0x15, 0x5e, 0x20, 0x3a, 0x9b, 0x22, 0x13, 0xef, 0x8b, 0xd2, 0x60, 0x67, 0x32, 0x24, 0x4a, 0x41,
    0x52, 0xc0, 0x03, 0x96, 0xc7, 0x54, 0xf4, 0xd0, 0x3b, 0x0b, 0x98, 0xef, 0x0a, 0xd7, 0x9d, 0x6b,
    0x03, 0x00,
];

const SIGNED: &[u8] = b"\x31\x32\x33\x34\x30\x30";

fn rind_public_key() -> rind::ed448::PublicKey {
    rind::ed448::PublicKey::new(PUBLIC_KEY).unwrap()
}

fn rind_verify(public_key: &rind::ed448::PublicKey) {
    public_key.verify(MESSAGE, SIGNATURE).unwrap();
}

fn rind_signing_key() -> rind::ed448::KeyPair {
    rind::ed448::KeyPair::generate().unwrap()
}

fn rind_sign(signing_key: &rind::ed448::KeyPair) {
    black_box(signing_key.sign(SIGNED));
}

mod ed448_keygen {
    use swole::bench;

    use super::*;

    #[bench(setup = dit)]
    fn rind(_dit: &Dit<()>) {
        let our_private_key = rind::ed448::KeyPair::generate().unwrap();
        black_box(our_private_key.to_pkcs8());
    }

    #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
    #[bench]
    fn openssl() {
        let key = openssl::pkey::PKey::generate_ed448().unwrap();
        black_box(key.private_key_to_pkcs8().unwrap());
    }
}

mod ed448_verify {
    use swole::bench;

    use super::*;

    fn rind_key() -> Dit<rind::ed448::PublicKey> {
        Dit::hold(rind_public_key())
    }

    #[bench(setup = rind_key)]
    fn rind(public_key: &Dit<rind::ed448::PublicKey>) {
        rind_verify(public_key);
    }

    #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
    fn openssl_key() -> openssl::pkey::PKey<openssl::pkey::Public> {
        openssl::pkey::PKey::public_key_from_raw_bytes(PUBLIC_KEY, openssl::pkey::Id::ED448)
            .unwrap()
    }

    #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
    #[bench(setup = openssl_key)]
    fn openssl(public_key: &openssl::pkey::PKey<openssl::pkey::Public>) {
        let mut verifier = openssl::sign::Verifier::new_without_digest(public_key).unwrap();
        assert!(verifier.verify_oneshot(SIGNATURE, MESSAGE).unwrap());
    }
}

mod ed448_sign {
    use swole::bench;

    use super::*;

    fn rind_key() -> Dit<rind::ed448::KeyPair> {
        Dit::hold(rind_signing_key())
    }

    #[bench(setup = rind_key)]
    fn rind(signing_key: &Dit<rind::ed448::KeyPair>) {
        rind_sign(signing_key);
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
