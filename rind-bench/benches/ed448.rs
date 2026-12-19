// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

mod common;
#[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
mod ossl_evp;

use std::hint::black_box;

use common::{Dit, dit};
use ed448_goldilocks::{Signature, SigningKey, VerifyingKey, elliptic_curve::Generate};

// RFC 8032 section 7.4 test vector 2 (empty context, message = [0x03]).
const PUBLIC_KEY: &[u8; 57] = &[
    0x43, 0xba, 0x28, 0xf4, 0x30, 0xcd, 0xff, 0x45, 0x6a, 0xe5, 0x31, 0x54, 0x5f, 0x7e, 0xcd, 0x0a,
    0xc8, 0x34, 0xa5, 0x5d, 0x93, 0x58, 0xc0, 0x37, 0x2b, 0xfa, 0x0c, 0x6c, 0x67, 0x98, 0xc0, 0x86,
    0x6a, 0xea, 0x01, 0xeb, 0x00, 0x74, 0x28, 0x02, 0xb8, 0x43, 0x8e, 0xa4, 0xcb, 0x82, 0x16, 0x9c,
    0x23, 0x51, 0x60, 0x62, 0x7b, 0x4c, 0x3a, 0x94, 0x80,
];
const MESSAGE: &[u8] = &[0x03];
const SIGNATURE: &[u8; 114] = &[
    0x26, 0xb8, 0xf9, 0x17, 0x27, 0xbd, 0x62, 0x89, 0x7a, 0xf1, 0x5e, 0x41, 0xeb, 0x43, 0xc3, 0x77,
    0xef, 0xb9, 0xc6, 0x10, 0xd4, 0x8f, 0x23, 0x35, 0xcb, 0x0b, 0xd0, 0x08, 0x78, 0x10, 0xf4, 0x35,
    0x25, 0x41, 0xb1, 0x43, 0xc4, 0xb9, 0x81, 0xb7, 0xe1, 0x8f, 0x62, 0xde, 0x8c, 0xcd, 0xf6, 0x33,
    0xfc, 0x1b, 0xf0, 0x37, 0xab, 0x7c, 0xd7, 0x79, 0x80, 0x5e, 0x0d, 0xbc, 0xc0, 0xaa, 0xe1, 0xcb,
    0xce, 0xe1, 0xaf, 0xb2, 0xe0, 0x27, 0xdf, 0x36, 0xbc, 0x04, 0xdc, 0xec, 0xbf, 0x15, 0x43, 0x36,
    0xc1, 0x9f, 0x0a, 0xf7, 0xe0, 0xa6, 0x47, 0x29, 0x05, 0xe7, 0x99, 0xf1, 0x95, 0x3d, 0x2a, 0x0f,
    0xf3, 0x34, 0x8a, 0xb2, 0x1a, 0xa4, 0xad, 0xaf, 0xd1, 0xd2, 0x34, 0x44, 0x1c, 0xf8, 0x07, 0xc0,
    0x3a, 0x00,
];

mod ed448_keygen {
    use swole::bench;

    use super::*;

    #[bench]
    fn rustcrypto() {
        use ed448_goldilocks::pkcs8::EncodePrivateKey;
        black_box(SigningKey::generate().to_pkcs8_der().unwrap());
    }

    #[bench(setup = dit)]
    fn rind(_dit: &Dit<()>) {
        let our_private_key = rind::ed448::KeyPair::generate().unwrap();
        black_box(our_private_key.to_pkcs8());
    }

    #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
    fn openssl_keygen() -> ossl_evp::Keygen {
        let mut keygen = ossl_evp::Keygen::new(c"ED448");
        let key = keygen.generate();
        let pkcs8 = key.private_key_to_pkcs8().unwrap();
        let rind_key = rind::ed448::KeyPair::from_pkcs8(&pkcs8).unwrap();
        assert_eq!(
            ossl_evp::raw_public_key::<57, _>(&key),
            *rind_key.public_key().as_ref()
        );
        keygen
    }

    #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
    #[bench(setup = openssl_keygen)]
    fn openssl(keygen: &mut ossl_evp::Keygen) {
        let key = keygen.generate();
        black_box(key.private_key_to_pkcs8().unwrap());
    }
}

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

    fn goldilocks_key() -> VerifyingKey {
        VerifyingKey::from_bytes(PUBLIC_KEY).unwrap()
    }

    #[bench(setup = goldilocks_key)]
    fn rustcrypto(public_key: &VerifyingKey) {
        public_key
            .verify_raw(&Signature::from_bytes(SIGNATURE), MESSAGE)
            .unwrap();
    }

    #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
    fn openssl_verifier() -> ossl_evp::DigestVerifier<openssl::pkey::Public> {
        let key =
            openssl::pkey::PKey::public_key_from_raw_bytes(PUBLIC_KEY, openssl::pkey::Id::ED448)
                .unwrap();
        let mut verifier = ossl_evp::DigestVerifier::new(key, None);
        verifier.verify(MESSAGE, SIGNATURE);
        verifier.verify(MESSAGE, SIGNATURE);
        verifier
    }

    #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
    #[bench(setup = openssl_verifier)]
    fn openssl(verifier: &mut ossl_evp::DigestVerifier<openssl::pkey::Public>) {
        verifier.verify(MESSAGE, SIGNATURE);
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
        black_box(signing_key.sign(MESSAGE));
    }

    #[bench(setup = SigningKey::generate)]
    fn rustcrypto(signing_key: &SigningKey) {
        black_box(signing_key.sign_raw(MESSAGE));
    }

    #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
    fn openssl_signer() -> ossl_evp::DigestSigner<openssl::pkey::Private> {
        let key = ossl_evp::Keygen::new(c"ED448").generate();
        let mut signer = ossl_evp::DigestSigner::new(key, None);
        let pub_key = ossl_evp::raw_public_key::<57, _>(signer.key());
        let sig1 = signer.sign_array::<114>(MESSAGE);
        let sig2 = signer.sign_array::<114>(MESSAGE);
        assert_eq!(sig1, sig2);
        rind::ed448::PublicKey::new(&pub_key)
            .unwrap()
            .verify(MESSAGE, &sig1)
            .unwrap();
        signer
    }

    #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
    #[bench(setup = openssl_signer)]
    fn openssl(signer: &mut ossl_evp::DigestSigner<openssl::pkey::Private>) {
        black_box(signer.sign_array::<114>(MESSAGE));
    }
}

fn main() {
    swole::main();
}
