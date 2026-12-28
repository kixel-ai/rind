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
        0x79e7_30d4_18a9_143c,
        0x75ba_95fc_5fed_b601,
        0x79fb_732b_7762_2510,
        0x1890_5f76_a537_55c6,
        0xddf2_5357_ce95_560a,
        0x8b4a_b8e4_ba19_e45c,
        0xd2e8_8688_dd21_f325,
        0x8571_ff18_2588_5d85,
    ],
};

#[test]
fn generator_on_curve() {
    assert!(CURVE_GENERATOR.on_curve());
}

fn n_minus(k: u64) -> Scalar {
    let mut s = CURVE_ORDER;
    s[0] -= k;
    Scalar(s)
}

#[cfg(rind_backend = "x86_64")]
#[test]
fn booth_recoding_sums_to_scalar() {
    let mut n_minus_1 = CURVE_ORDER;
    n_minus_1[0] -= 1;
    // The third has every 7-bit window 64, the largest digit.
    for words in [
        [0; 4],
        [1, 0, 0, 0],
        [
            0x4081_0204_0810_2040,
            0x2040_8102_0408_1020,
            0x1020_4081_0204_0810,
            0x0810_2040_8102_0408,
        ],
        n_minus_1,
        [u64::MAX; 4],
    ] {
        // Each digit at bit 7i, as a byte's multiple at byte 7i / 8.
        let mut sum = [0i64; 33];
        let mut windows = 0;
        for (i, (digit, sign)) in Scalar(words).booth_w7().into_iter().enumerate() {
            let digit = i64::from(digit) * if sign == 1 { -1 } else { 1 };
            sum[7 * i / 8] += digit << (7 * i % 8);
            windows += 1;
        }
        for i in 0..32 {
            sum[i + 1] += sum[i] >> 8;
            sum[i] &= 0xff;
        }
        let bytes: Vec<i64> = words
            .iter()
            .flat_map(|w| w.to_le_bytes())
            .map(i64::from)
            .collect();
        assert_eq!(sum[..32], bytes[..], "{words:x?}");
        assert_eq!(sum[32], 0, "{words:x?}");
        // One window for each row of the generator table.
        assert_eq!(windows, precomp::CURVE_GENERATOR_PRECOMP.0.len());
    }
}

#[test]
fn twin_multiply_exceptional() {
    // The accumulator meets the point it adds: equal, which must double,
    // or opposite, which must give infinity. With P = G it meets G's
    // multiples, and with P = 2G, P's.
    let odd_multiples = CURVE_GENERATOR.public_odd_multiples();
    let table = CURVE_GENERATOR.build_slices();
    for (g, p) in [
        (Scalar::small_u64(1), Scalar::small_u64(1)),
        (Scalar::small_u64(3), Scalar::small_u64(3)),
        (Scalar::small_u64(2), Scalar::small_u64(1)),
        (Scalar::small_u64(1), n_minus(1)),
        (n_minus(5), Scalar::small_u64(5)),
        (n_minus(1), n_minus(1)),
        (Scalar([0, 0, 0, 1 << 63]), Scalar([0, 0, 0, 1 << 63])),
    ] {
        let sum = g.add(&p);
        let expected = CURVE_GENERATOR.slow_multiply(&sum).xy;
        for result in [
            JacobianMontPoint::public_twin_multiply(&g, &p, &odd_multiples),
            JacobianMontPoint::public_sliced_multiply(&g, &p, &table),
        ] {
            assert_eq!(result.as_affine().xy, expected);
            // Verification refuses a sum at infinity by this check.
            assert_eq!(result.public_is_infinity(), sum.0 == [0; 4]);
        }
    }

    let p2 = JacobianMontPoint::from_affine(&CURVE_GENERATOR)
        .double()
        .as_affine();
    let odd_multiples = p2.public_odd_multiples();
    let table = p2.build_slices();
    for (g, p) in [
        (Scalar::small_u64(2), Scalar::small_u64(1)),
        (Scalar::small_u64(6), Scalar::small_u64(3)),
    ] {
        let expected = CURVE_GENERATOR.slow_multiply(&g.add(&p).add(&p)).xy;
        for result in [
            JacobianMontPoint::public_twin_multiply(&g, &p, &odd_multiples),
            JacobianMontPoint::public_sliced_multiply(&g, &p, &table),
        ] {
            assert_eq!(result.as_affine().xy, expected);
        }
    }
}

#[test]
fn private_key_in_range() {
    assert_eq!(
        PrivateKey::from_bytes(&[0u8; 32]).unwrap_err(),
        Error::from(KeyFormatError::ScalarOutOfRange)
    );

    // order rejected
    assert_eq!(PrivateKey::from_bytes(b"\xff\xff\xff\xff\x00\x00\x00\x00\xff\xff\xff\xff\xff\xff\xff\xff\xbc\xe6\xfa\xad\xa7\x17\x9e\x84\xf3\xb9\xca\xc2\xfc\x63\x25\x51").unwrap_err(), Error::from(KeyFormatError::ScalarOutOfRange));

    // order + 1 rejected
    assert_eq!(PrivateKey::from_bytes(b"\xff\xff\xff\xff\x00\x00\x00\x00\xff\xff\xff\xff\xff\xff\xff\xff\xbc\xe6\xfa\xad\xa7\x17\x9e\x84\xf3\xb9\xca\xc2\xfc\x63\x25\x52").unwrap_err(), Error::from(KeyFormatError::ScalarOutOfRange));

    // order - 1 is ok
    PrivateKey::from_bytes(b"\xff\xff\xff\xff\x00\x00\x00\x00\xff\xff\xff\xff\xff\xff\xff\xff\xbc\xe6\xfa\xad\xa7\x17\x9e\x84\xf3\xb9\xca\xc2\xfc\x63\x25\x50").unwrap();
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
    let mut compressed = public[..33].to_vec();
    compressed[0] = 2 | public[65 - 1] & 1;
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
