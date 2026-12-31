// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::bignum_copy_row_from_table::bignum_copy_row_from_table;
use super::bignum_copy_row_from_table_avx2::copy_row;
use super::cpu::HaveAvx2;
use crate::low::ct::opaque;

/// Viewing `table` as rows of `N` words, copy the row selected by the
/// one-based `index` into `z`. Invalid indices produce the point at infinity.
fn select<const N: usize>(z: &mut [u64; N], table: &[u64], height: u64, index: u8) {
    // Derive all-ones exactly when the one-based index is in range. The
    // arithmetic is branchless so malformed indices cannot affect control flow,
    // and `opaque` keeps LLVM from branching on the mask after the copy.
    let index64 = u64::from(index);
    let nonzero_mask = 0u64.wrapping_sub((index64 | 0u64.wrapping_sub(index64)) >> 63);
    let le_mask = 0u64.wrapping_sub(1 ^ (height.wrapping_sub(index64) >> 63));
    let mask = opaque(nonzero_mask & le_mask);
    let safe_idx = u64::from(index.wrapping_sub(1)) & mask;
    if N < 16 {
        bignum_copy_row_from_table(z, table, height, N as u64, safe_idx);
    } else if let Some(token) = HaveAvx2::check() {
        copy_row(z, table, height, safe_idx, token);
    } else {
        bignum_copy_row_from_table(z, table, height, N as u64, safe_idx);
    }
    for word in z {
        *word &= mask;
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
