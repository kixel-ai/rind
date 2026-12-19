// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::bignum_copy_row_from_table::bignum_copy_row_from_table;

/// Viewing `table` as rows of `N` words, copy the row selected by the
/// one-based `index` into `z`. Invalid indices produce the point at infinity.
fn select<const N: usize>(z: &mut [u64; N], table: &[u64], height: u64, index: u8) {
    // The public selector uses one-based indices. Keep invalid public indices on
    // the zero point path, and call the audited row-copy routine only with its
    // required in-range zero-based index.
    if index == 0 || u64::from(index) > height {
        z.fill(0);
    } else {
        bignum_copy_row_from_table(z, table, height, N as u64, u64::from(index.wrapping_sub(1)));
    }
}

/// Select an affine P-384 point from its precomputed table.
pub(crate) fn bignum_aff_point_select_p384(z: &mut [u64; 12], table: &[u64], index: u8) {
    select(z, table, 16, index)
}

/// Select an affine P-256 point from its precomputed table.
pub(crate) fn bignum_aff_point_select_p256(z: &mut [u64; 8], table: &[u64], index: u8) {
    select(z, table, 64, index)
}

/// Select an affine P-521 point from its precomputed table.
pub(crate) fn bignum_aff_point_select_p521(z: &mut [u64; 18], table: &[u64], index: u8) {
    select(z, table, 16, index)
}
