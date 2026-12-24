// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! GHASH on NEON alone, using aws-lc's `ghash-neon-armv8` routines, for CPUs
//! without PMULL's 64-bit carry-less multiply.
//!
//! The assembly is aws-lc's, imported by `admin/import-aws-lc`. It builds the
//! 128-bit product from NEON's 8-bit polynomial multiplies, so its timing is
//! independent of the key and data. `Rind/Aarch64/GhashNeonInit.lean` and
//! `GhashNeon.lean` prove that the emitted routines build the twisted key
//! and compute SP 800-38D's GHASH. `GhashNeonCt.lean` proves that their
//! branch and address traces depend only on public arguments and machine
//! addresses.

use crate::low;

/// A GHASH key, twisted as the routines read it: the first entry of aws-lc's
/// `u128 Htable[16]`, the only one they use.
#[repr(C, align(16))]
#[derive(Clone)]
pub(crate) struct NeonTable([u64; 2]);

impl NeonTable {
    /// Precomputes for the GHASH key `h`, AES's encryption of the zero block.
    pub(crate) fn new(h: &[u8; 16]) -> Self {
        let h = u128::from_be_bytes(*h);
        let h = [(h >> 64) as u64, h as u64];
        let mut r = Self([0; 2]);
        // SAFETY: `r` is one `u128` of `Htable` and `h` two words. The
        // routine needs only NEON, which rind requires.
        unsafe { init_asm(&mut r, &h) };
        r
    }

    /// Folds whole blocks of `input` into the GHASH state `xi`, held in the
    /// byte order of a block.
    pub(crate) fn ghash(&self, xi: &mut [u8; 16], input: &[[u8; 16]]) {
        // aws-lc loads the first block before checking the length.
        if input.is_empty() {
            return;
        }
        // SAFETY: `input` is `size_of_val(input)` readable bytes, a multiple
        // of 16, and `self` a twisted key.
        unsafe { ghash_asm(xi, self, input) }
    }
}

impl Drop for NeonTable {
    fn drop(&mut self) {
        low::zeroise_value(self);
    }
}

// SAFETY: integers only.
unsafe impl low::generic::zeroise::Zeroable for NeonTable {}

/// The masks the multiply splits its partial products with.
#[repr(C, align(16))]
struct Masks([u64; 4]);

static MASKS: Masks = Masks(include!("aws_lc/ghash-neon-armv8.masks.rs"));

#[unsafe(naked)]
unsafe extern "C" fn gcm_init_neon(htable: *mut NeonTable, h: *const [u64; 2]) {
    #[cfg(not(target_vendor = "apple"))]
    core::arch::naked_asm!(include_str!("aws_lc/gcm_init_neon.linux.s"));
    #[cfg(target_vendor = "apple")]
    core::arch::naked_asm!(include_str!("aws_lc/gcm_init_neon.apple.s"));
}

#[unsafe(naked)]
unsafe extern "C" fn gcm_ghash_neon(
    xi: *mut [u8; 16],
    htable: *const NeonTable,
    input: *const u8,
    len: usize,
) {
    #[cfg(not(target_vendor = "apple"))]
    core::arch::naked_asm!(
        include_str!("aws_lc/gcm_ghash_neon.linux.s"),
        masks = sym MASKS,
    );
    #[cfg(target_vendor = "apple")]
    core::arch::naked_asm!(
        include_str!("aws_lc/gcm_ghash_neon.apple.s"),
        masks = sym MASKS,
    );
}

#[inline(always)]
unsafe fn init_asm(out: &mut NeonTable, h: &[u64; 2]) {
    // SAFETY: `out` and `h` have the layouts required by the imported routine.
    unsafe { asm_call!(unsafe extern "C" gcm_init_neon(out, h)) }
}

/// # Safety
///
/// `input` must be non-empty: the routine loads its first block before it
/// checks the length.
#[inline(always)]
unsafe fn ghash_asm(xi: &mut [u8; 16], table: &NeonTable, input: &[[u8; 16]]) {
    // SAFETY: `input` is a non-empty whole-block slice and the routine permits in-place xi.
    unsafe {
        asm_call!(unsafe extern "C" gcm_ghash_neon(xi, table, input.as_ptr().cast(), size_of_val(input)))
    }
}
