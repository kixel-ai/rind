// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use num_bigint::BigUint;

use super::*;
use crate::low::ct::{into_public, into_secret};

fn integer(words: &[u64; 4]) -> BigUint {
    BigUint::from_bytes_le(&to_bytes(words))
}

// Exercise both sides of every 252-bit boundary, including the high byte
// of a 512-bit digest. Give ctgrind the original, unreduced inputs.
#[test]
fn scalar_edges() {
    let order = (BigUint::from(1u8) << 252usize)
        + BigUint::from(27742317777372353535851937790883648493u128);
    let mut edges = vec![[0; 4], [u64::MAX; 4]];
    for boundary in [BigUint::from(1u8) << 252usize, order.clone()] {
        for n in [&boundary - 1u8, boundary.clone(), &boundary + 1u8] {
            edges.push(from_bytes(&n.to_bytes_le().try_into().unwrap()));
        }
    }
    for x in &edges {
        for y in &edges {
            let mut wide = [0; 8];
            wide[..4].copy_from_slice(x);
            wide[4..].copy_from_slice(y);
            let mut out = [0; 4];
            bignum_mod_n25519(&mut out, &into_secret(wide));
            let expected = (integer(x) + (integer(y) << 256usize)) % &order;
            assert_eq!(integer(&into_public(out)), expected);

            let c = [u64::MAX; 4];
            bignum_madd_n25519(
                &mut out,
                &into_secret(*x),
                &into_secret(*y),
                &into_secret(c),
            );
            let expected = (integer(x) * integer(y) + integer(&c)) % &order;
            assert_eq!(integer(&into_public(out)), expected);
        }
    }
}

// Repeating each nibble drives the comb through both digit signs, zero,
// and the long carry into the final window. The ladder has no table.
#[test]
fn comb_matches_ladder() {
    let base = [9, 0, 0, 0];
    for nibble in 0..16 {
        let k = into_secret([nibble * 0x1111_1111_1111_1111; 4]);
        let mut comb = [0; 4];
        let mut ladder = [0; 4];
        curve25519_x25519base(&mut comb, &k);
        curve25519_x25519(&mut ladder, &k, &base);
        assert_eq!(into_public(comb), into_public(ladder));
    }
}
