// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

mod common;

mod x448_ecdh {
    use std::hint::black_box;

    use swole::bench;

    use super::common::{Dit, dit};

    // Bob's public key from RFC 7748 section 6.2.
    const PEER: [u8; 56] = [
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
        black_box(key.agree(&PEER).unwrap());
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
    #[bench]
    fn openssl() {
        use openssl::derive::Deriver;
        use openssl::pkey::{Id, PKey};

        let key = PKey::generate_x448().unwrap();
        black_box(key.raw_public_key().unwrap());
        let peer = PKey::public_key_from_raw_bytes(&PEER, Id::X448).unwrap();
        let mut deriver = Deriver::new(&key).unwrap();
        deriver.set_peer(&peer).unwrap();
        let mut secret = [0; 56];
        deriver.derive(&mut secret).unwrap();
        black_box(secret);
    }
}

fn main() {
    swole::main();
}
