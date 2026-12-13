// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! GHASH on NEON alone, for CPUs without the crypto extension's PMULL, using
//! aws-lc's `ghash-armv4` NEON routines.
//!
//! The assembly is aws-lc's, imported by `admin/import-aws-lc`. It builds the
//! 128-bit product from NEON's 8-bit polynomial multiplies, so its timing is
//! independent of the key and data. `proofs/hol-light/armv7/gcm_init_neon.ml`
//! and `gcm_ghash_neon.ml` prove, on s2n-bignum's AArch32 model, that the code
//! rind links computes SP 800-38D's GHASH. `GCM_INIT_NEON_SAFE` and
//! `GCM_GHASH_NEON_SAFE` prove that their branches and memory accesses are a
//! function of the addresses and block count, and stay inside the key, table,
//! state, and input. `proofs/Rind/Armv7/GhashNeon.lean` uses generated contracts from the
//! functional theorems to verify the Rust wrappers for AES-GCM.

use super::cpu::HaveNeon;
use crate::low;

unsafe extern "C" {
    #[link_name = aws_lc_symbol!("gcm_init_neon")]
    fn gcm_init_neon(htable: *mut NeonTable, h: *const [u64; 2]);

    #[link_name = aws_lc_symbol!("gcm_ghash_neon")]
    fn gcm_ghash_neon(xi: *mut [u8; 16], htable: *const NeonTable, input: *const u8, len: usize);
}

// As in `aesv8_armx`: ARM mode with NEON, then the target's `.fpu` again.
core::arch::global_asm!(
    ".text",
    ".fpu neon",
    ".code 32",
    include_str!("aws_lc/ghash-armv4.s"),
    ".fpu vfpv3",
    gcm_init_neon = sym gcm_init_neon,
    gcm_ghash_neon = sym gcm_ghash_neon,
);

/// A GHASH key, twisted as the routines read it: the first entry of aws-lc's
/// `u128 Htable[16]`, the only one they use, which only a `HaveNeon` token
/// builds.
#[repr(C, align(16))]
#[derive(Clone)]
pub(crate) struct NeonTable([u64; 2]);

impl NeonTable {
    /// Precomputes for the GHASH key `h`, AES's encryption of the zero block.
    pub(crate) fn new(h: &[u8; 16], token: HaveNeon) -> Self {
        let h = u128::from_be_bytes(*h);
        let h = [(h >> 64) as u64, h as u64];
        let mut r = Self([0; 2]);
        // SAFETY: `r` is one `u128` of `Htable` and `h` two words. The token
        // proves the CPU has NEON.
        unsafe { init(token, &mut r, &h) };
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
        // of 16. Only a `HaveNeon` token builds `self`.
        unsafe { ghash_blocks(xi, self, input) }
    }
}

#[inline]
unsafe fn init(_: HaveNeon, table: &mut NeonTable, key: &[u64; 2]) {
    // SAFETY: the token enables the instructions and the arrays match the C layout.
    unsafe { asm_call!(unsafe extern "C" gcm_init_neon(table, key)) }
}

#[inline]
unsafe fn ghash_blocks(xi: &mut [u8; 16], table: &NeonTable, input: &[[u8; 16]]) {
    // SAFETY: the caller guarantees nonempty input and the table's CPU feature.
    unsafe {
        asm_call!(unsafe extern "C" gcm_ghash_neon(xi, table, input.as_ptr().cast(), size_of_val(input)))
    }
}

impl Drop for NeonTable {
    fn drop(&mut self) {
        low::zeroise_value(self);
    }
}

impl low::generic::zeroise::Zeroable for NeonTable {}
