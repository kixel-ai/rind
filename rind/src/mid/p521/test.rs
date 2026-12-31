// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::*;

// The key's Debug, which no public type's Debug reaches, shows nothing of it.
#[test]
fn private_key_debug() {
    let key = PrivateKey::new_random().unwrap();
    assert_eq!(format!("{key:?}"), "PrivateKey { .. }");
}

const CURVE_GENERATOR: AffinePoint = AffinePoint {
    xy: [
        0xf97e_7e31_c2e5_bd66,
        0x3348_b3c1_856a_429b,
        0xfe1d_c127_a2ff_a8de,
        0xa14b_5e77_efe7_5928,
        0xf828_af60_6b4d_3dba,
        0x9c64_8139_053f_b521,
        0x9e3e_cb66_2395_b442,
        0x858e_06b7_0404_e9cd,
        0x0000_0000_0000_00c6,
        0x88be_9476_9fd1_6650,
        0x353c_7086_a272_c240,
        0xc550_b901_3fad_0761,
        0x97ee_7299_5ef4_2640,
        0x17af_bd17_273e_662c,
        0x98f5_4449_579b_4468,
        0x5c8a_5fb4_2c7d_1bd9,
        0x3929_6a78_9a3b_c004,
        0x0000_0000_0000_0118,
    ],
};

fn n_minus(k: u64) -> Scalar {
    let mut s = CURVE_ORDER;
    s[0] -= k;
    Scalar(s)
}

#[test]
fn generator_on_curve() {
    assert!(CURVE_GENERATOR.on_curve());
}

#[test]
fn public_add_affine_edges() {
    let g = JacobianPoint::from_affine(&CURVE_GENERATOR);
    let g2 = g.double();
    let negate = |p: &JacobianPoint| {
        let mut r = *p;
        r.xyz[JacobianPoint::Y].copy_from_slice(&p.y().negate().0);
        r
    };
    // 2G again, as 4G - 2G, with another z.
    let g2_again = g2.double().add(&negate(&g2));
    assert_ne!(g2_again.z().0, g2.z().0);
    let infinity = JacobianPoint::infinity();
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
}

#[test]
fn public_x_is_either_x() {
    // (x * l^2, y * l^3, l), so that z is not one.
    let jacobian = |p: &AffinePoint| {
        let l = FieldElement([7, 0, 0, 0, 0, 0, 0, 0, 0]);
        let mut r = JacobianPoint::infinity();
        r.xyz[JacobianPoint::X].copy_from_slice(&p.x().mul(&l.sqr()).0);
        r.xyz[JacobianPoint::Y].copy_from_slice(&p.y().mul(&l.sqr().mul(&l)).0);
        r.xyz[JacobianPoint::Z].copy_from_slice(&l.0);
        r
    };
    let plus = |s: &Scalar, k: u64| {
        Scalar([
            s.0[0] + k,
            s.0[1],
            s.0[2],
            s.0[3],
            s.0[4],
            s.0[5],
            s.0[6],
            s.0[7],
            s.0[8],
        ])
    };

    let g = jacobian(&CURVE_GENERATOR);
    let gx = Scalar(CURVE_GENERATOR.x().0);
    assert!(g.public_x_is(&gx));
    assert!(!g.public_x_is(&plus(&gx, 1)));

    // A point whose x is n + k, at or above n, which reduces to k: the
    // first x above n + 1 whose y² is a square, whose root is y²'s
    // (p + 1) / 4 = 2^519th power.
    let point = (2..).find_map(|k| {
        let x = FieldElement(plus(&Scalar(CURVE_ORDER), k).0);
        let y2 = x.sqr().add(&CURVE_A).mul(&x).add(&CURVE_B);
        let y = (0..519).fold(y2, |y, _| y.sqr());
        y.sqr()
            .public_eq(&y2)
            .then(|| (k, AffinePoint::from_xy(x, y)))
    });
    let (k, point) = point.unwrap();
    assert!(point.on_curve());
    let p = jacobian(&point);
    assert!(p.public_x_is(&Scalar::small_u64(k)));
    assert!(!p.public_x_is(&Scalar::small_u64(k - 1)));
    assert!(!p.public_x_is(&Scalar::small_u64(k + 1)));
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
        for rows in [None, Some(&slices)] {
            let result = CURVE_GENERATOR.public_mul_base_add(&g, &p, rows);
            assert_eq!(result.as_affine().xy, expected);
            // Verification refuses a sum at infinity by this check, and the
            // constant-time multiplications keep infinity by the other.
            let infinity = sum.0 == [0; 9];
            assert_eq!(result.public_is_infinity(), infinity);
            assert_eq!(result.is_infinity(), u8::from(infinity));
        }
    }

    let p2 = JacobianPoint::from_affine(&CURVE_GENERATOR)
        .double()
        .as_affine();
    let slices = p2.build_slices();
    for (g, p) in [
        (Scalar::small_u64(2), Scalar::small_u64(1)),
        (Scalar::small_u64(6), Scalar::small_u64(3)),
    ] {
        let expected = CURVE_GENERATOR.slow_multiply(&g.add(&p).add(&p)).xy;
        for rows in [None, Some(&slices)] {
            assert_eq!(
                p2.public_mul_base_add(&g, &p, rows).as_affine().xy,
                expected
            );
        }
    }
}

#[test]
fn generate_takes_leftmost_521_bits() {
    // RFC6979's bits2int: the top 7 of 528 bits drawn are dropped.
    let mut drawn = [0xffu8; Scalar::BYTES];
    drawn[0] = 0x00;
    drawn[1] = 0x80;
    let key = PrivateKey::generate(&mut crate::mid::rng::SliceRandomSource(&drawn)).unwrap();
    let mut expected = [0xffu8; Scalar::BYTES];
    expected[0] = 0x00;
    expected[1] = 0x01;
    expected[2] = 0x01;
    assert_eq!(low::ct::into_public(key.scalar.as_bytes()), expected);
}

#[test]
fn private_key_in_range() {
    assert_eq!(
        PrivateKey::from_bytes(&[0u8; 66]).unwrap_err(),
        Error::from(KeyFormatError::ScalarOutOfRange)
    );

    let order = Scalar(CURVE_ORDER).as_bytes();
    assert_eq!(
        PrivateKey::from_bytes(&order).unwrap_err(),
        Error::from(KeyFormatError::ScalarOutOfRange)
    );
    let mut order_plus_1 = order;
    order_plus_1[65] += 1;
    assert_eq!(
        PrivateKey::from_bytes(&order_plus_1).unwrap_err(),
        Error::from(KeyFormatError::ScalarOutOfRange)
    );
    PrivateKey::from_bytes(&n_minus(1).as_bytes()).unwrap();
}

/// A draw out of range, zero or at least the order, is drawn again, up to
/// 64 draws, and a source that fails one fails the key.
#[test]
fn random_scalars_retry_until_in_range() {
    use crate::mid::rng::SliceRandomSource;

    // The top 7 of a draw's 528 bits are dropped, so this is one.
    let mut in_range = [0u8; Scalar::BYTES];
    in_range[Scalar::BYTES - 1] = 0x80;
    let mut expected = [0u8; Scalar::BYTES];
    expected[Scalar::BYTES - 1] = 1;
    let (zero, ones) = ([0u8; Scalar::BYTES], [0xffu8; Scalar::BYTES]);
    let draw = |rng: &mut SliceRandomSource<'_>| {
        PrivateKey::generate(rng).map(|key| key.scalar.as_bytes())
    };
    {
        let drawn = draw(&mut SliceRandomSource(&[zero, ones, in_range].concat()));
        assert_eq!(low::ct::into_public(drawn.unwrap()), expected);
        for short in [&[][..], &zero, &[ones, ones].concat()[1..]] {
            let failed = draw(&mut SliceRandomSource(short));
            assert_eq!(failed.unwrap_err(), Error::RngFailed);
        }
        // The 65th draw is never made.
        let late = [[ones; 64].concat(), in_range.to_vec()].concat();
        let failed = draw(&mut SliceRandomSource(&late));
        assert_eq!(failed.unwrap_err(), Error::RngFailed);
    }
}

#[test]
fn decompress_needs_room_for_the_point() {
    let mut private = [0u8; Scalar::BYTES];
    private[Scalar::BYTES - 1] = 7;
    let public = PrivateKey::from_bytes(&private).unwrap();
    let public = public.public_key().as_bytes_uncompressed();
    let mut compressed = public[..67].to_vec();
    compressed[0] = 2 | public[133 - 1] & 1;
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
    let mut bytes = [0; 73];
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
