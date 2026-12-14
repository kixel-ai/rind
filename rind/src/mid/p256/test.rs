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

#[test]
fn multiply_matches_double_and_add() {
    // Every 6-bit window 32, and every 7-bit window 64, so each Booth
    // digit is a full row's last entry, on aarch64 and x86_64.
    let all_32 = Scalar([0x0820_8208_2082_0820; 4]);
    let all_64 = Scalar([
        0x4081_0204_0810_2040,
        0x2040_8102_0408_1020,
        0x1020_4081_0204_0810,
        0x0810_2040_8102_0408,
    ]);
    for scalar in [
        Scalar::small_u64(1),
        Scalar::small_u64(2),
        Scalar::small_u64(3),
        Scalar::small_u64(32),
        Scalar::small_u64(33),
        Scalar::small_u64(99999999),
        Scalar([0, 0, 0, 1 << 63]),
        all_32,
        all_64,
        n_minus(1),
        n_minus(2),
    ] {
        let expected = CURVE_GENERATOR.slow_multiply(&scalar).xy;
        assert_eq!(AffineMontPoint::base_multiply(&scalar).xy, expected);
        let odd_multiples = CURVE_GENERATOR.public_odd_multiples();
        let table = CURVE_GENERATOR.build_slices();
        let zero = Scalar::default();
        for (g, p) in [(&scalar, &zero), (&zero, &scalar)] {
            for result in [
                JacobianMontPoint::public_twin_multiply(g, p, &odd_multiples),
                JacobianMontPoint::public_sliced_multiply(g, p, &table),
            ] {
                assert_eq!(result.as_affine().xy, expected);
            }
        }
        assert_eq!(CURVE_GENERATOR.multiply(&scalar).xy, expected);
    }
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
        assert_eq!(windows, generator_rows().len());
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
fn generate_key_known_answer() {
    let bytes = b"\x1F\x55\x45\x23\x08\x50\x8C\x6B\x24\x37\x0F\x22\x1E\xF1\xB3\xF9\x54\x46\xBE\x4F\x8A\x4B\x42\x8A\x5B\x51\xB7\x10\xC2\x68\x4C\x03";
    let private = PrivateKey::from_bytes(bytes).unwrap();
    let public = private.public_key().as_bytes_uncompressed();
    const EXPECTED: &[u8; 65] = b"\x04\xcb\x8a\x14\x1c\xd7\xe4\x07\xaf\x69\xa5\x01\x88\xe9\x1c\xe5\x5d\xcc\xfd\x33\x48\xda\xba\x4a\x9c\x46\x64\x33\x2e\x95\x59\xb6\x81\x44\xfc\x1a\x61\xd8\x41\xe4\xdb\x80\x1b\x33\x51\x20\x12\x1d\x0b\xa4\x84\xb3\xc9\x53\xb3\x1d\x35\x1d\x7f\xa2\x13\x97\xd1\x25\x47";
    assert_eq!(&public, EXPECTED);
    PublicKey::from_x962_uncompressed(&public).unwrap();
}

#[test]
fn test_raw_ecdsa_sign() {
    let private = StaticPrivateKey::from_bytes(b"\xd1\xf6\xbc\xcc\x3e\x5a\x40\x1b\xcc\x2c\x21\xbe\x34\x90\xed\x38\xde\xf4\x93\x7f\x78\x06\x03\xf5\x2b\x23\xb9\xa6\xfa\x9c\xf6\x0e").unwrap();
    let k = StaticPrivateKey::from_bytes(b"\xe7\x95\x37\xa1\xd7\x55\x45\x1f\x8c\x3c\xbf\xf7\x84\xea\x5c\x1c\xdf\xe1\x6b\x1d\x13\xe7\xbf\xbb\x04\xd7\xfd\x90\x57\xee\xee\xf7").unwrap();
    let e = Scalar::from_bytes_checked(b"\x2c\xf2\x4d\xba\x5f\xb0\xa3\x0e\x26\xe8\x3b\x2a\xc5\xb9\xe2\x9e\x1b\x16\x1e\x5c\x1f\xa7\x42\x5e\x73\x04\x33\x62\x93\x8b\x98\x24").unwrap();
    let r = Scalar::from_bytes_checked(b"\x78\xee\x34\xc8\xb6\x52\x29\x54\x96\x19\x79\x45\x2e\x6e\x0c\xe0\x68\x5d\x40\x42\x38\x41\xef\xeb\x06\xfe\x3e\x3f\xf7\xb6\x5d\xf5").unwrap();
    let s = private.raw_ecdsa_sign(&k, &e, &r);
    let _entry = low::Entry::new_secret();
    let key = VerifyingKey::from_x962_uncompressed(&private.public_key_uncompressed()).unwrap();
    // Check the same vector on first use, during table construction and
    // after publication. A clone must keep the table paired with its point.
    for _ in 0..3 {
        key.raw_ecdsa_verify(&r, &s, &e).unwrap();
    }
    let clone = key.clone();
    assert_eq!(
        clone.raw_ecdsa_verify(&r, &s, &Scalar::default()),
        Err(Error::BadSignature)
    );
    clone.raw_ecdsa_verify(&r, &s, &e).unwrap();
    assert_eq!(
        format!("{:02x?}", s.as_bytes()),
        "[5b, c9, 8e, 7d, 28, 74, d0, 9d, e8, fb, da, 22, 34, 83, 24, 4f, a1, ba, a2, 6a, 71, 91, 4e, 8e, d4, 8f, 88, b8, 2d, 17, 0b, 4b]"
    );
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

#[test]
fn montifier() {
    assert_eq!(Scalar::montifier().0, CURVE_ORDER_MM);
}

/// The generator table's rows, which x86_64 wraps to align.
fn generator_rows() -> &'static [impl AsRef<[u64]> + 'static] {
    #[cfg(rind_backend = "x86_64")]
    return &precomp::CURVE_GENERATOR_PRECOMP.0;
    #[cfg(not(rind_backend = "x86_64"))]
    return &precomp::CURVE_GENERATOR_PRECOMP;
}

#[test]
fn base_point_precomp() {
    let mut base = JacobianMontPoint::from_affine(&CURVE_GENERATOR);
    for row in generator_rows() {
        let mut multiple = base;
        let row = row.as_ref();
        for (i, entry) in (1..).zip(row.as_chunks::<8>().0) {
            assert_eq!(&multiple.as_affine().xy, entry);
            multiple = match i {
                1 => multiple.double(),
                _ => multiple.add(&base),
            };
        }
        // A row of 2^(w - 1) multiples spans a w-bit window.
        let window = row.as_chunks::<8>().0.len().ilog2() + 1;
        base.double_inplace_n(window as usize);
    }
}

/// `from_be_reduced` keeps the scalar secret. These tests check it
/// against public values, so they declassify the encoding first.
fn public_bytes(scalar: &Scalar) -> [u8; Scalar::BYTES] {
    let mut bytes = scalar.as_bytes();
    low::ct::public_slice(&mut bytes);
    bytes
}

#[test]
fn be_reduced_mod_n() {
    let one = Scalar::from_be_reduced(&[1]).unwrap();
    assert_eq!(public_bytes(&one)[31], 1);

    let mut n = [0u8; 32];
    n.copy_from_slice(&util::u64x4_to_big_endian(&CURVE_ORDER));
    // n and 0x00 || n both reduce to 0. The residue is returned; the mask
    // is the secret zero bit, declassified here because the input is a
    // public test vector.
    let reduced_n = Scalar::from_be_reduced(&n).unwrap();
    assert_eq!(public_bytes(&reduced_n), [0u8; 32]);
    assert_eq!(low::ct::into_public(reduced_n.zero_mask()), 1);
    let mut wide = [0u8; 33];
    wide[1..].copy_from_slice(&n);
    let reduced_wide = Scalar::from_be_reduced(&wide).unwrap();
    assert_eq!(public_bytes(&reduced_wide), [0u8; 32]);
    assert_eq!(low::ct::into_public(reduced_wide.zero_mask()), 1);
    assert_eq!(
        low::ct::into_public(Scalar::from_be_reduced(&[1]).unwrap().zero_mask()),
        0
    );
    // Adding one to n's last byte (it ends in 0x51, so nothing carries)
    // gives n + 1.
    wide[32] = wide[32].wrapping_add(1);
    assert_eq!(
        public_bytes(&Scalar::from_be_reduced(&wide).unwrap()),
        public_bytes(&one)
    );

    // 2^256 mod n is `as_mont` of 1, and a 33-byte 0x01 followed by 32 zeros.
    let mut pow = [0u8; 33];
    pow[0] = 1;
    let got = Scalar::from_be_reduced(&pow).unwrap();
    let expect = Scalar::from_bytes_checked(&[1]).unwrap().as_mont();
    assert_eq!(public_bytes(&got), public_bytes(&expect));

    assert!(Scalar::from_be_reduced(&[]).is_err());
    assert!(Scalar::from_be_reduced(&[0u8; 129]).is_err());
}

/// Lengths 1 through 128, including 128 itself, lengths past 33 that are
/// not multiples of 32, and `n - 1`, against aws-lc's `BN_div`.
///
/// `aws-lc-sys` is a dev-dependency only outside Miri and wasm.
#[test]
#[cfg(not(any(miri, target_family = "wasm")))]
fn be_reduced_matches_aws_lc() {
    let order = util::u64x4_to_big_endian(&CURVE_ORDER);
    let mut n_minus_1 = order;
    n_minus_1[31] -= 1;
    assert_eq!(
        public_bytes(&Scalar::from_be_reduced(&n_minus_1).unwrap()),
        n_minus_1
    );
    assert_eq!(aws_reduce(&n_minus_1), n_minus_1);

    let mut wide_n = [0u8; 40];
    wide_n[8..].copy_from_slice(&n_minus_1);
    assert_eq!(
        public_bytes(&Scalar::from_be_reduced(&wide_n).unwrap()),
        n_minus_1
    );

    let max = [0xffu8; 128];
    assert_eq!(
        public_bytes(&Scalar::from_be_reduced(&max).unwrap()),
        aws_reduce(&max)
    );

    for len in 1..=128 {
        let zeroes = vec![0u8; len];
        let ones = vec![0xffu8; len];
        let mut high = vec![0u8; len];
        high[0] = 1;
        let mut low_n = vec![0u8; len];
        let copy = len.min(32);
        low_n[len - copy..].copy_from_slice(&n_minus_1[32 - copy..]);
        for bytes in [&zeroes, &ones, &high, &low_n] {
            assert_eq!(
                public_bytes(&Scalar::from_be_reduced(bytes).unwrap()),
                aws_reduce(bytes),
                "len {len}"
            );
        }
    }
}

/// `bytes mod n` by aws-lc, including a zero residue.
#[cfg(not(any(miri, target_family = "wasm")))]
#[allow(unsafe_code, reason = "aws-lc's C bignum API is the oracle")]
fn aws_reduce(bytes: &[u8]) -> [u8; 32] {
    use aws_lc_sys::{BN_CTX_free, BN_CTX_new, BN_bin2bn, BN_bn2binpad, BN_div, BN_free, BN_new};

    struct Owned(*mut aws_lc_sys::BIGNUM);
    impl Drop for Owned {
        fn drop(&mut self) {
            // SAFETY: `self.0` was allocated by aws-lc and is not used after this.
            #[allow(unsafe_code, reason = "frees the aws-lc bignum this owns")]
            unsafe {
                BN_free(self.0)
            }
        }
    }

    // SAFETY: each bignum is freed by `Owned`, and the context by the
    // explicit free below. The inputs are the caller's bytes and n.
    unsafe {
        let value = Owned(BN_bin2bn(
            bytes.as_ptr(),
            bytes.len(),
            core::ptr::null_mut(),
        ));
        let order = util::u64x4_to_big_endian(&CURVE_ORDER);
        let n = Owned(BN_bin2bn(
            order.as_ptr(),
            order.len(),
            core::ptr::null_mut(),
        ));
        let rem = Owned(BN_new());
        let ctx = BN_CTX_new();
        assert!(!value.0.is_null() && !n.0.is_null() && !rem.0.is_null() && !ctx.is_null());
        assert_eq!(BN_div(core::ptr::null_mut(), rem.0, value.0, n.0, ctx,), 1);
        BN_CTX_free(ctx);
        let mut out = [0u8; 32];
        assert_eq!(BN_bn2binpad(rem.0, out.as_mut_ptr(), 32), 32);
        out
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

/// `p256_montjadd` is unspecified for equal or opposite points. Addition
/// has to double, return infinity, and pass infinity through.
#[test]
fn affine_add_handles_equal_opposite_and_infinity() {
    let g = Affine(CURVE_GENERATOR);
    let doubled = Affine(
        JacobianMontPoint::from_affine(&CURVE_GENERATOR)
            .double()
            .as_affine(),
    );
    assert_eq!(g.add(g).to_uncompressed(), doubled.to_uncompressed());

    let two_g = doubled;
    let four_g = Affine(
        JacobianMontPoint::from_affine(&two_g.0)
            .double()
            .as_affine(),
    );
    assert_eq!(two_g.add(two_g).to_uncompressed(), four_g.to_uncompressed());

    let opposite = g.add(g.negate());
    let mut identity = [0u8; 65];
    identity[0] = 0x04;
    assert_eq!(opposite.to_uncompressed(), identity);
    assert!(!opposite.on_curve());
    // `(0, 0)` from a sum of opposites is the identity when added again.
    assert_eq!(opposite.add(g).to_uncompressed(), g.to_uncompressed());
    assert_eq!(
        two_g.add(opposite).to_uncompressed(),
        two_g.to_uncompressed()
    );
    assert_eq!(opposite.add(opposite).to_uncompressed(), identity);

    let jacobian = JacobianMontPoint::from_affine(&CURVE_GENERATOR);
    let infinity = JacobianMontPoint::infinity();
    assert_eq!(
        jacobian.complete_add(&infinity).as_affine().xy,
        jacobian.as_affine().xy
    );
    assert_eq!(
        infinity.complete_add(&jacobian).as_affine().xy,
        jacobian.as_affine().xy
    );
    assert!(infinity.complete_add(&infinity).public_is_infinity());
}

/// A draw out of range, zero or at least the order, is drawn again, up to
/// 64 draws, and a source that fails one fails the key.
#[test]
fn random_scalars_retry_until_in_range() {
    use crate::mid::rng::SliceRandomSource;

    let in_range = [1u8; Scalar::BYTES];
    let (zero, ones) = ([0u8; Scalar::BYTES], [0xffu8; Scalar::BYTES]);
    type Draw = fn(&mut SliceRandomSource<'_>) -> Result<[u8; Scalar::BYTES], Error>;
    let sources: [Draw; 2] = [
        |rng| PrivateKey::generate(rng).map(|key| key.scalar.as_bytes()),
        |rng| Scalar::random_from(rng).map(|scalar| scalar.as_bytes()),
    ];
    for draw in sources {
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
