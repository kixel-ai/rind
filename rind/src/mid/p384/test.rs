// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

// The key's Debug, which no public type's Debug reaches, shows nothing of it.
#[test]
fn private_key_debug() {
    let key = PrivateKey::new_random().unwrap();
    assert_eq!(format!("{key:?}"), "PrivateKey { .. }");
}

use super::*;

const CURVE_GENERATOR: AffineMontPoint = AffineMontPoint {
    xy: [
        0x3dd0_7566_49c0_b528,
        0x20e3_78e2_a0d6_ce38,
        0x879c_3afc_541b_4d6e,
        0x6454_8684_59a3_0eff,
        0x812f_f723_614e_de2b,
        0x4d3a_adc2_299e_1513,
        0x2304_3dad_4b03_a4fe,
        0xa1bf_a8bf_7bb4_a9ac,
        0x8bad_e756_2e83_b050,
        0xc6c3_5219_68f4_ffd9,
        0xdd80_0226_3969_a840,
        0x2b78_abc2_5a15_c5e9,
    ],
};

// pyca/verified-garbage's `d·G`, for ECDSA's and agreement's keys,
// against rind's comb, at the ends of the scalar range and at random
// scalars.
#[cfg(any(rind_backend = "x86_64", rind_backend = "aarch64"))]
#[test]
fn vg_public_key_matches_comb() {
    let n_minus_1 = Scalar::small_u64(1).neg();
    let mut scalars = vec![Scalar::small_u64(1), Scalar::small_u64(2), n_minus_1];
    scalars.extend((0..64).map(|_| PrivateKey::new_random().unwrap().scalar));
    for scalar in scalars {
        let key = StaticPrivateKey::from_bytes(&scalar.as_bytes()).unwrap();
        let comb = key.0.public_point();
        assert_eq!(key.public_key_uncompressed(), comb.as_bytes_uncompressed());
        assert_eq!(
            key.0.public_key().as_bytes_uncompressed(),
            comb.as_bytes_uncompressed()
        );
        assert_eq!(key.public_key_x_scalar().as_bytes(), {
            let x = &comb.as_bytes_uncompressed()[1..49];
            Scalar::from_bytes_reduced(x).unwrap().as_bytes()
        });
    }
}

// pyca/verified-garbage's verification against rind's, for signatures
// that verify and ones with each input changed, on a key verified with
// more than once, so it runs both.
#[cfg(any(rind_backend = "x86_64", rind_backend = "aarch64"))]
#[test]
fn vg_verify_matches_rind() {
    for _ in 0..16 {
        let d = StaticPrivateKey::new_random().unwrap();
        let key = VerifyingKey::from_x962_uncompressed(&d.public_key_uncompressed()).unwrap();
        // Public, as rind's verification takes them.
        let e = low::ct::into_public(PrivateKey::new_random().unwrap().scalar);
        let k = StaticPrivateKey::new_random().unwrap();
        let r = k.public_key_x_scalar();
        let s = d.raw_ecdsa_sign(&k, &e, &r);
        let other = low::ct::into_public(PrivateKey::new_random().unwrap().scalar);
        for (r, s, e) in [
            (&r, &s, &e),
            (&other, &s, &e),
            (&r, &other, &e),
            (&r, &s, &other),
        ] {
            let odd_multiples = key.point.public_odd_multiples();
            let s_inv = s.inv().as_mont();
            let u1 = s_inv.mont_mul(&e.as_mont()).demont();
            let u2 = s_inv.mont_mul(&r.as_mont()).demont();
            let point = JacobianMontPoint::public_twin_multiply(&u1, &u2, &odd_multiples);
            let rind = !point.public_is_infinity() && {
                let x = point.as_affine().as_bytes_uncompressed();
                Scalar::from_bytes_reduced(&x[1..49]).unwrap().as_bytes() == r.as_bytes()
            };
            if let Some(vg) = low::p384_vg::Verify::check() {
                assert_eq!(key.vg_ecdsa_verify(vg, r, s, e).is_ok(), rind);
            }
            for _ in 0..3 {
                assert_eq!(key.raw_ecdsa_verify(r, s, e).is_ok(), rind);
            }
        }
    }
}

#[test]
fn generator_on_curve() {
    assert!(CURVE_GENERATOR.on_curve());
}

fn n_minus(k: u64) -> Scalar {
    let mut s = CURVE_ORDER;
    s[0] -= k;
    Scalar(s)
}

#[test]
fn twin_multiply_exceptional() {
    // The accumulator meets the point it adds: equal, which must double,
    // or opposite, which must give infinity. With P = G it meets G's
    // multiples, and with P = 2G, P's.
    let slices = CURVE_GENERATOR.build_slices();
    for (g, p) in [
        (Scalar::small_u64(1), Scalar::small_u64(1)),
        (Scalar::small_u64(3), Scalar::small_u64(3)),
        (Scalar::small_u64(2), Scalar::small_u64(1)),
        (Scalar::small_u64(1), n_minus(1)),
        (n_minus(5), Scalar::small_u64(5)),
        (n_minus(1), n_minus(1)),
    ] {
        let sum = g.add(&p);
        let expected = CURVE_GENERATOR.slow_multiply(&sum).xy;
        for table in [None, Some(&slices)] {
            let result = CURVE_GENERATOR.public_mul_base_add(&g, &p, table);
            assert_eq!(result.as_affine().xy, expected);
            // Verification refuses a sum at infinity by this check.
            assert_eq!(result.public_is_infinity(), sum.0 == [0; 6]);
        }
    }

    let p2 = JacobianMontPoint::from_affine(&CURVE_GENERATOR)
        .double()
        .as_affine();
    let slices = p2.build_slices();
    for (g, p) in [
        (Scalar::small_u64(2), Scalar::small_u64(1)),
        (Scalar::small_u64(6), Scalar::small_u64(3)),
    ] {
        let expected = CURVE_GENERATOR.slow_multiply(&g.add(&p).add(&p)).xy;
        for table in [None, Some(&slices)] {
            assert_eq!(
                p2.public_mul_base_add(&g, &p, table).as_affine().xy,
                expected
            );
        }
    }
}

/// The sum of equal or opposite points, which `public_add_affine` finds
/// by the zero z the mixed addition leaves, with a z other than one.
#[test]
fn public_add_affine_edges() {
    let g = JacobianMontPoint::from_affine(&CURVE_GENERATOR);
    let g2 = g.double();
    let negate = |p: &JacobianMontPoint| {
        let mut r = *p;
        r.xyz[JacobianMontPoint::Y].copy_from_slice(&p.y().negate_mod_p().0);
        r
    };
    // 2G again, as 4G - 2G, with another z.
    let g2_again = g2.double().add(&negate(&g2));
    assert_ne!(g2_again.z().0, g2.z().0);
    let infinity = JacobianMontPoint::infinity();
    let mut neg_g = CURVE_GENERATOR;
    neg_g.negate_y();

    assert_eq!(
        g.public_add_affine(&CURVE_GENERATOR).as_affine().xy,
        g2.as_affine().xy
    );
    assert_eq!(
        g2_again.public_add_affine(&g2.as_affine()).as_affine().xy,
        g2.double().as_affine().xy
    );
    assert!(
        negate(&g2_again)
            .public_add_affine(&g2.as_affine())
            .public_is_infinity()
    );
    assert!(g.public_add_affine(&neg_g).public_is_infinity());
    assert_eq!(infinity.public_add_affine(&CURVE_GENERATOR).xyz, g.xyz);
    // Unequal points, one with a z other than one.
    assert_eq!(
        g2_again.public_add_affine(&CURVE_GENERATOR).as_affine().xy,
        g2.add(&g).as_affine().xy
    );
}

#[test]
fn private_key_in_range() {
    assert_eq!(
        PrivateKey::from_bytes(&[0u8; 48]).unwrap_err(),
        Error::from(KeyFormatError::ScalarOutOfRange)
    );

    // order rejected
    assert_eq!(PrivateKey::from_bytes(b"\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xc7\x63\x4d\x81\xf4\x37\x2d\xdf\x58\x1a\x0d\xb2\x48\xb0\xa7\x7a\xec\xec\x19\x6a\xcc\xc5\x29\x73").unwrap_err(), Error::from(KeyFormatError::ScalarOutOfRange));

    // order + 1 rejected
    assert_eq!(PrivateKey::from_bytes(b"\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xc7\x63\x4d\x81\xf4\x37\x2d\xdf\x58\x1a\x0d\xb2\x48\xb0\xa7\x7a\xec\xec\x19\x6a\xcc\xc5\x29\x74").unwrap_err(), Error::from(KeyFormatError::ScalarOutOfRange));

    // order - 1 is ok
    PrivateKey::from_bytes(b"\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xff\xc7\x63\x4d\x81\xf4\x37\x2d\xdf\x58\x1a\x0d\xb2\x48\xb0\xa7\x7a\xec\xec\x19\x6a\xcc\xc5\x29\x72").unwrap();
}

/// A draw out of range, zero or at least the order, is drawn again, up to
/// 64 draws, and a source that fails one fails the key.
#[test]
fn random_scalars_retry_until_in_range() {
    use crate::mid::rng::SliceRandomSource;

    let in_range = [1u8; Scalar::BYTES];
    let (zero, ones) = ([0u8; Scalar::BYTES], [0xffu8; Scalar::BYTES]);
    let draw = |rng: &mut SliceRandomSource<'_>| {
        PrivateKey::generate(rng).map(|key| key.scalar.as_bytes())
    };
    let drawn = draw(&mut SliceRandomSource(&[zero, ones, in_range].concat()));
    assert_eq!(low::ct::into_public(drawn.unwrap()), in_range);
    for short in [&[][..], &zero, &[ones, ones].concat()[1..]] {
        let failed = draw(&mut SliceRandomSource(short));
        assert_eq!(failed.unwrap_err(), Error::RngFailed);
    }
    // The 65th draw is never made.
    let late = [[ones; 64].concat(), in_range.to_vec()].concat();
    let failed = draw(&mut SliceRandomSource(&late));
    assert_eq!(failed.unwrap_err(), Error::RngFailed);
}

#[test]
fn decompress_needs_room_for_the_point() {
    let mut private = [0u8; Scalar::BYTES];
    private[Scalar::BYTES - 1] = 7;
    let public = PrivateKey::from_bytes(&private).unwrap();
    let public = public.public_key().as_bytes_uncompressed();
    let mut compressed = public[..49].to_vec();
    compressed[0] = 2 | public[97 - 1] & 1;
    let mut output = [0u8; PublicKey::BYTES];
    let short = &mut output[..PublicKey::BYTES - 1];
    assert_eq!(
        PublicKey::decompress(&compressed, short).unwrap_err(),
        Error::WrongLength
    );
    assert_eq!(
        PublicKey::decompress(&compressed, &mut output).unwrap(),
        public
    );
}

#[test]
fn decompress_rejects_missing_or_wrong_tag() {
    let mut out = [0; PublicKey::BYTES];
    assert_eq!(
        PublicKey::decompress(&[], &mut out),
        Err(KeyFormatError::WrongLength.into())
    );
    assert_eq!(
        PublicKey::decompress(&[4; Scalar::BYTES + 1], &mut out),
        Err(KeyFormatError::PointEncoding.into())
    );
}

#[test]
fn scalar_accepts_only_zero_extension() {
    let mut bytes = [0; 49];
    *bytes.last_mut().unwrap() = 1;
    assert_eq!(
        Scalar::from_bytes_checked(&bytes).unwrap().as_bytes(),
        Scalar::small_u64(1).as_bytes()
    );
    bytes[0] = 1;
    assert_eq!(
        Scalar::from_bytes_checked(&bytes).err(),
        Some(KeyFormatError::ScalarOutOfRange.into())
    );
    assert!(matches!(
        Scalar::from_bytes_reduced(&bytes),
        Err(Error::WrongLength)
    ));
}
