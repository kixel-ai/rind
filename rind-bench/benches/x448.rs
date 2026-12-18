// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

mod common;
#[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
mod ossl_evp;

mod x448_ecdh {
    use std::hint::black_box;

    use swole::bench;

    use super::common::{Dit, dit};

    // Bob's public key from RFC 7748 section 6.2.
    pub(super) const PEER: [u8; 56] = [
        0x3e, 0xb7, 0xa8, 0x29, 0xb0, 0xcd, 0x20, 0xf5, 0xbc, 0xfc, 0xb, 0x59, 0x9b, 0x6f, 0xec,
        0xcf, 0x6d, 0xa4, 0x62, 0x71, 0x7, 0xbd, 0xb0, 0xd4, 0xf3, 0x45, 0xb4, 0x30, 0x27, 0xd8,
        0xb9, 0x72, 0xfc, 0x3e, 0x34, 0xfb, 0x42, 0x32, 0xa1, 0x3c, 0xa7, 0x6, 0xdc, 0xb5, 0x7a,
        0xec, 0x3d, 0xae, 0x7, 0xbd, 0xc1, 0xc6, 0x7b, 0xf3, 0x36, 0x9,
    ];

    #[bench(setup = dit)]
    fn rind(_dit: &Dit<()>) {
        use rind::agreement::*;
        let key = PrivateKey::generate(&X448).unwrap();
        black_box(key.public_key());
        black_box(key.agree(&PublicKey::new(&X448, &PEER).unwrap()).unwrap());
    }

    #[bench]
    fn rustcrypto() {
        use ed448_goldilocks::elliptic_curve::{bigint::U448, scalar::FromUintUnchecked};
        use ed448_goldilocks::{EdwardsScalar, MontgomeryPoint};
        let mut bytes = [0; 56];
        getrandom::fill(&mut bytes).unwrap();
        bytes[0] &= 252;
        bytes[55] |= 128;
        // The Montgomery ladder reads all 448 clamped bits. Reducing modulo
        // the Edwards subgroup order would undo the clamping.
        let scalar = EdwardsScalar::from_uint_unchecked(U448::from_le_slice(&bytes));
        black_box(&MontgomeryPoint::GENERATOR * &scalar);
        let shared = &MontgomeryPoint(PEER) * &scalar;
        assert_ne!(shared.as_bytes(), &[0; 56]);
        black_box(shared);
    }

    #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
    fn openssl_keygen() -> super::ossl_evp::Keygen {
        use openssl::derive::Deriver;
        use openssl::pkey::{Id, PKey};
        let scalar = [1u8; 56];
        let priv_key = PKey::private_key_from_raw_bytes(&scalar, Id::X448).unwrap();
        let peer = PKey::public_key_from_raw_bytes(&PEER, Id::X448).unwrap();
        let rind_key =
            rind::agreement::PrivateKey::from_scalar(&rind::agreement::X448, &scalar).unwrap();
        assert_eq!(
            super::ossl_evp::raw_public_key::<56, _>(&priv_key),
            *rind_key.public_key().as_ref()
        );
        let mut deriver = Deriver::new(&priv_key).unwrap();
        deriver.set_peer(&peer).unwrap();
        let mut secret = [0u8; 56];
        assert_eq!(deriver.derive(&mut secret).unwrap(), 56);
        assert_eq!(
            secret,
            *rind_key
                .agree(&rind::agreement::PublicKey::new(&rind::agreement::X448, &PEER).unwrap())
                .unwrap()
                .as_ref()
        );
        super::ossl_evp::Keygen::new(c"X448")
    }

    #[cfg(all(feature = "__bench_openssl", target_family = "unix"))]
    #[bench(setup = openssl_keygen)]
    fn openssl(keygen: &mut super::ossl_evp::Keygen) {
        use openssl::derive::Deriver;
        use openssl::pkey::{Id, PKey};

        let key = keygen.generate();
        black_box(super::ossl_evp::raw_public_key::<56, _>(&key));
        let peer = PKey::public_key_from_raw_bytes(&PEER, Id::X448).unwrap();
        let mut deriver = Deriver::new(&key).unwrap();
        deriver.set_peer(&peer).unwrap();
        let mut secret = [0u8; 56];
        assert_eq!(deriver.derive(&mut secret).unwrap(), 56);
        black_box(secret);
    }
}

mod x448_public {
    use std::hint::black_box;

    use rind::agreement::{PrivateKey, X448};
    use swole::bench;

    use super::common::{Dit, dit};

    // Construction derives the public key. The accessor only borrows cached bytes.
    #[bench(setup = dit)]
    fn rind(_dit: &Dit<()>) {
        let key = PrivateKey::from_scalar(&X448, black_box(&[1; 56])).unwrap();
        black_box(key.public_key());
    }
}

mod x448_agree {
    use std::hint::black_box;

    use rind::agreement::{PrivateKey, X448};
    use swole::bench;

    use super::common::Dit;

    fn key() -> Dit<PrivateKey> {
        Dit::hold(PrivateKey::from_scalar(&X448, &[1; 56]).unwrap())
    }

    #[bench(setup = key)]
    fn rind(key: &Dit<PrivateKey>) {
        black_box(
            key.agree(&rind::agreement::PublicKey::new(&X448, &super::x448_ecdh::PEER).unwrap())
                .unwrap(),
        );
    }
}

fn main() {
    swole::main();
}
