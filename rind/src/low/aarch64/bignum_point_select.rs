// Written for Graviola by Joe Birr-Pixton, 2024.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

use super::bignum_copy_row_from_table::bignum_copy_row_from_table;
use crate::low::ct::opaque;

/// Select an affine P-384 point from its precomputed table.
pub(crate) fn bignum_aff_point_select_p384(z: &mut [u64; 12], table: &[u64], index: u8) {
    // Derive all-ones exactly when the one-based index is in range. The
    // arithmetic is branchless so malformed indices cannot affect control flow.
    let index64 = u64::from(index);
    let nonzero_mask = 0u64.wrapping_sub((index64 | 0u64.wrapping_sub(index64)) >> 63);
    let le_mask = 0u64.wrapping_sub(1 ^ (16u64.wrapping_sub(index64) >> 63));
    let mask = opaque(nonzero_mask & le_mask);
    let safe_idx = u64::from(index.wrapping_sub(1)) & mask;

    // This is s2n-bignum's audited constant-time row copy. It reads every row
    // and masks the selected one, so the table index never affects its trace.
    bignum_copy_row_from_table(z, table, 16, 12, safe_idx);
    for word in z {
        *word &= mask;
    }
}

/// Select an affine P-521 point from its precomputed table.
pub(crate) fn bignum_aff_point_select_p521(z: &mut [u64; 18], table: &[u64], index: u8) {
    assert!(table.len() == 288);
    // SAFETY: `z` is the 18 words the routine writes and `table` the 288 it
    // reads, and rind requires NEON.
    unsafe {
        asm_call!(unsafe extern "C" bignum_aff_point_select_p521_neon(z, table.as_ptr(), u64::from(index)))
    }
}

// Copies the one-based row `index` of a 16-row table of 18-word affine P-521
// points to `z`, or zeros if no row has that index. Every row is loaded, and
// the comparison with the row counter picks it with BIT, so the index reaches
// neither a branch nor an address. Nine accumulators hold the point until one
// store. Only caller-saved registers are used, and with no alignment
// directive the bytes are the same wherever Mach-O or ELF places the entry.
#[unsafe(naked)]
unsafe extern "C" fn bignum_aff_point_select_p521_neon(
    z: *mut [u64; 18],
    table: *const u64,
    index: u64,
) {
    core::arch::naked_asm!(
        "dup v16.2d, x2",
        "mov x3, #1",
        "dup v17.2d, x3",
        "dup v18.2d, x3",
        "movi v0.2d, #0",
        "movi v1.2d, #0",
        "movi v2.2d, #0",
        "movi v3.2d, #0",
        "movi v4.2d, #0",
        "movi v5.2d, #0",
        "movi v6.2d, #0",
        "movi v7.2d, #0",
        "movi v19.2d, #0",
        "mov x3, #16",
        "2:",
        "cmeq v20.2d, v17.2d, v16.2d",
        "add v17.2d, v17.2d, v18.2d",
        "ldr q29, [x1, #128]",
        "ldp q27, q28, [x1, #96]",
        "ldp q25, q26, [x1, #64]",
        "ldp q23, q24, [x1, #32]",
        "ldp q21, q22, [x1], #144",
        "bit v0.16b, v21.16b, v20.16b",
        "bit v1.16b, v22.16b, v20.16b",
        "bit v2.16b, v23.16b, v20.16b",
        "bit v3.16b, v24.16b, v20.16b",
        "bit v4.16b, v25.16b, v20.16b",
        "bit v5.16b, v26.16b, v20.16b",
        "bit v6.16b, v27.16b, v20.16b",
        "bit v7.16b, v28.16b, v20.16b",
        "bit v19.16b, v29.16b, v20.16b",
        "sub x3, x3, #1",
        "cbnz x3, 2b",
        "str q0, [x0]",
        "str q1, [x0, #16]",
        "str q2, [x0, #32]",
        "str q3, [x0, #48]",
        "str q4, [x0, #64]",
        "str q5, [x0, #80]",
        "str q6, [x0, #96]",
        "str q7, [x0, #112]",
        "str q19, [x0, #128]",
        "ret",
    )
}

#[cfg(test)]
mod test;
