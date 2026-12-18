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

/// Scalars at the edges of the windowed multiplications: small ones,
/// one top bit and values near n.
fn edge_scalars() -> impl Iterator<Item = Scalar> {
    [1, 2, 3, 16, 17, 31, 32, 33, 99999999]
        .into_iter()
        .map(Scalar::small_u64)
        .chain([Scalar([0, 0, 0, 0, 0, 0, 0, 0, 0x100])])
        .chain((1..=34).map(n_minus))
}

#[test]
fn generator_on_curve() {
    assert!(CURVE_GENERATOR.on_curve());
}

/// [`AffinePoint::slow_multiply`] of one point by many scalars, which share
/// its doublings: they depend on the point alone.
struct Doublings(Vec<AffinePoint>);

impl Doublings {
    fn new(point: &AffinePoint) -> Self {
        let double = |p: &AffinePoint| Some(JacobianPoint::from_affine(p).double().as_affine());
        let doublings = core::iter::successors(Some(*point), double);
        Self(doublings.take(521).collect())
    }

    fn multiply(&self, scalar: &Scalar) -> AffinePoint {
        assert!(scalar.bits().skip(self.0.len()).all(|bit| bit == 0));
        let mut result = JacobianPoint::infinity();
        for (bit, doubling) in scalar.bits().zip(&self.0) {
            if bit == 1 {
                result = result.public_add_affine(doubling);
            }
        }
        result.as_affine()
    }
}

const MULTIPLICATION_SCALARS: usize = 50;

mod multiplications_match_double_and_add {
    crate::test::sharded! {
        super::MULTIPLICATION_SCALARS, super::multiplications_match_double_and_add;
        #[test] fn shard_0(0);
        #[test] fn shard_1(1);
        #[test] fn shard_2(2);
        #[test] fn shard_3(3);
    }
}

fn multiplications_match_double_and_add(cases: impl Iterator<Item = usize>, _test_name: &str) {
    let point = CURVE_GENERATOR.slow_multiply(&Scalar::small_u64(5));
    let slices = point.build_slices();
    let point_doublings = Doublings::new(&point);
    let generator_doublings = Doublings::new(&CURVE_GENERATOR);
    // 16 recodes as -16 in the first window, the last comb entry.
    assert_eq!(Scalar::small_u64(16).booth_w5()[0], (16, 1));
    let both = [None, Some(&slices)];
    let boundaries = [131, 262, 393].into_iter().flat_map(|bit| {
        let mut words = [0; 9];
        words[bit / 64] = 1 << (bit % 64);
        let mut below = words;
        below[bit / 64] -= 1;
        below[..bit / 64].fill(u64::MAX);
        [Scalar(words), Scalar(below)]
    });
    let scalars: Vec<_> = edge_scalars().chain(boundaries).collect();
    assert_eq!(scalars.len(), MULTIPLICATION_SCALARS);
    for case in cases {
        let scalar = &scalars[case];
        let expected = point_doublings.multiply(scalar).xy;
        assert_eq!(
            JacobianPoint::multiply(scalar, &point).as_affine().xy,
            expected
        );
        let zero = Scalar::default();
        for rows in both {
            assert_eq!(
                point
                    .public_mul_base_add(&zero, scalar, rows)
                    .as_affine()
                    .xy,
                expected
            );
        }

        let expected = generator_doublings.multiply(scalar).xy;
        assert_eq!(
            JacobianPoint::base_multiply(scalar).as_affine().xy,
            expected
        );
        for rows in both {
            assert_eq!(
                point
                    .public_mul_base_add(scalar, &zero, rows)
                    .as_affine()
                    .xy,
                expected
            );
        }
    }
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
fn generate_key_known_answer() {
    // From RFC6979 A.2.7.
    let private = PrivateKey::from_bytes(&hex::decode("00fad06daa62ba3b25d2fb40133da757205de67f5bb0018fee8c86e1b68c7e75caa896eb32f1f47c70855836a6d16fcc1466f6d8fbec67db89ec0c08b0e996b83538").unwrap()).unwrap();
    let public = private.public_key().as_bytes_uncompressed();
    assert_eq!(
        hex::encode(public),
        "04\
         01894550d0785932e00eaa23b694f213f8c3121f86dc97a04e5a7167db4e5bcd371123d46e45db6b5d5370a7f20fb633155d38ffa16d2bd761dcac474b9a2f5023a4\
         00493101c962cd4d2fddf782285e64584139c2f91b47f87ff82354d6630f746a28a0db25741b5b34a828008b22acc23f924faafbd4d33f81ea66956dfeaa2bfdfcf5"
    );
    PublicKey::from_x962_uncompressed(&public).unwrap();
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

#[test]
fn montifier() {
    assert_eq!(Scalar::montifier().0, CURVE_ORDER_MM);
}

/// Checks each point of `admin/p521-precomp`'s table, which uses
/// Python's integers, against rind's own arithmetic.
#[test]
fn base_point_precomp_comb() {
    let mut base = JacobianPoint::from_affine(&CURVE_GENERATOR);
    for table in &precomp::CURVE_GENERATOR_PRECOMP_COMB {
        let mut multiple = base;
        for (i, entry) in (1..).zip(table.as_chunks::<18>().0) {
            assert_eq!(&multiple.as_affine().xy, entry);
            multiple = match i {
                1 => multiple.double(),
                _ => multiple.add(&base),
            };
        }
        base.double_inplace_n(20);
    }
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
