// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::{bignum_aff_point_select_p384, bignum_aff_point_select_p521};
use crate::low::ct::{into_public, into_secret};

#[test]
fn all_indices() {
    check(bignum_aff_point_select_p384);
    check(bignum_aff_point_select_p521);
}

fn check<const N: usize>(select: fn(&mut [u64; N], &[u64], u8)) {
    let rows: [[u64; N]; 16] = core::array::from_fn(|row| {
        core::array::from_fn(|col| ((row as u64 + 1) << 32) | (col as u64 + 1))
    });
    for index in u8::MIN..=u8::MAX {
        let mut point = [u64::MAX; N];
        select(&mut point, rows.as_flattened(), into_secret(index));
        let expected = match index {
            1..=16 => rows[usize::from(index - 1)],
            _ => [0; N],
        };
        assert_eq!(into_public(point), expected, "index {index}");
    }
}
