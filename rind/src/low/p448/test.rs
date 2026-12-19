// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::Field;
use crate::low::Entry;

#[test]
fn field_boundaries() {
    let _entry = Entry::new_secret();
    let mut p = [0xff; 56];
    p[28] = 0xfe;
    assert!(Field::canonical(&p).is_none());
    assert_eq!(Field::decode(&p).is_zero(), 1);
    let one = Field::small(1);
    p[0] -= 1;
    let minus_one = Field::canonical(&p).unwrap();
    assert_eq!(minus_one.ct_eq(one.neg()), 1);
    assert_eq!(minus_one.sqrt().1, 0);
    for x in [Field::ZERO, one, minus_one, Field::decode(&[0xff; 56])] {
        let (root, square) = x.mul(x).sqrt();
        assert_eq!(square, 1);
        assert_eq!(root.ct_eq(x) | root.ct_eq(x.neg()), 1);
        assert_eq!(x.mul(x.invert()).ct_eq(one), 1 - x.is_zero());
    }
}

#[cfg(rind_limb = "64")]
/// Check both the residue and the bound required by the next fiat operation.
#[test]
fn products_match_fiat() {
    use super::*;
    let radix = 1 << (448 / LIMBS);
    let inputs = [
        Loose([0; LIMBS]),
        Loose([radix - 1; LIMBS]),
        Loose([3 * radix; LIMBS]),
        // The first ladder step's u + 1 for a peer whose square
        // carries across the low limb after folding the high half.
        Loose([1, 0, 0, radix - 1, 0, 1, 0, radix - 1]),
        Loose(core::array::from_fn(
            |i| if i % 3 == 0 { 3 * radix } else { 1 },
        )),
        Field::decode(&[0xa5; 56]).sub(Field::decode(&[0x3c; 56])),
    ];
    let check = |got: Field, expected: Field| {
        assert!(got.0.iter().all(|&x| x <= radix));
        assert_eq!(got.encode(), expected.encode());
    };
    for a in inputs {
        let mut expected = Field::ZERO;
        fiat_p448_carry_square(&mut expected, &a);
        check(a.square(), expected);
        for b in inputs {
            fiat_p448_carry_mul(&mut expected, &a, &b);
            check(a.mul(b), expected);
        }
    }
}

#[test]
fn ladder_sum_matches_fiat() {
    use super::*;
    let radix = 1 << (448 / LIMBS);
    for aa in [Field::ZERO, Field([radix; LIMBS])] {
        for e in [
            Loose([0; LIMBS]),
            Loose([3 * radix; LIMBS]),
            Loose([3 * radix - 1; LIMBS]),
            Loose(core::array::from_fn(|i| {
                if i % 2 == 0 { radix - 1 } else { 3 * radix }
            })),
        ] {
            let sum = aa.add_a24(e);
            assert!(sum.0.iter().all(|&x| x <= 3 * radix));
            let mut scaled = Field::ZERO;
            fiat_p448_carry_mul(&mut scaled, &e, &Field::small(39081).loose());
            let reduce = |x: Loose| {
                let mut y = Field::ZERO;
                fiat_p448_carry(&mut y, &x);
                y.encode()
            };
            assert_eq!(reduce(sum), reduce(aa.add(scaled)));
        }
    }
}

#[test]
fn limbs_encode_little_endian() {
    let limbs = core::array::from_fn(|i| (1u64 << 55) + (i as u64 + 1) * 0x0102_0304_0506);
    let encoded = Field::from_u56_limbs(limbs).encode();
    for (chunk, limb) in encoded.as_chunks::<7>().0.iter().zip(limbs) {
        assert_eq!(chunk, &limb.to_le_bytes()[..7]);
    }
}
