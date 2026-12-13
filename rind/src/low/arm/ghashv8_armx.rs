// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! GHASH with the AArch32 crypto extension's PMULL, using aws-lc's
//! `ghashv8-armx` routines.
//!
//! The assembly is aws-lc's, imported by `admin/import-aws-lc`.
//! `proofs/hol-light/armv7/gcm_init_v8.ml` and `gcm_ghash_v8.ml` prove, on
//! s2n-bignum's AArch32 model, that `gcm_init_v8` writes the powers of the
//! key that `gcm_ghash_v8` reads, and that `gcm_ghash_v8` folds whole blocks
//! into the hash as SP 800-38D's GHASH does. `GCM_INIT_V8_SAFE` and
//! `GCM_GHASH_V8_SAFE` prove that their branches and memory accesses are a
//! function of the addresses and block count, and stay inside the key, table,
//! state, input, and stack frame. rind also tests them against the portable
//! code, Wycheproof, and aws-lc-rs.

use super::cpu::HaveCryptoExt;
use crate::low;

#[expect(
    improper_ctypes,
    reason = "assembly only accesses the repr(C) table's leading array"
)]
unsafe extern "C" {
    #[link_name = aws_lc_symbol!("gcm_init_v8")]
    fn gcm_init_v8(htable: *mut GhashTable, h: *const [u64; 2]);

    #[link_name = aws_lc_symbol!("gcm_ghash_v8")]
    fn gcm_ghash_v8(xi: *mut [u8; 16], htable: *const GhashTable, input: *const u8, len: usize);
}

// As in `aesv8_armx`: ARM mode with NEON, then the target's `.fpu` again.
core::arch::global_asm!(
    ".text",
    ".fpu neon",
    ".code 32",
    include_str!("aws_lc/ghashv8-armx.s"),
    ".fpu vfpv3",
    gcm_init_v8 = sym gcm_init_v8,
    gcm_ghash_v8 = sym gcm_ghash_v8,
);

/// Powers of a GHASH key: aws-lc's `u128 Htable[16]`.
#[repr(C, align(16))]
pub(crate) struct GhashTable {
    val: [[u64; 2]; 16],
    // A zero-sized CPU token leaves the assembly table at offset zero.
    token: HaveCryptoExt,
}

impl GhashTable {
    /// Precomputes for the GHASH key `h`, AES's encryption of the zero block.
    pub(crate) fn new(h: &[u8; 16], token: HaveCryptoExt) -> Self {
        let h = u128::from_be_bytes(*h);
        let h = [(h >> 64) as u64, h as u64];
        let mut r = Self {
            val: [[0; 2]; 16],
            token,
        };
        // SAFETY: `r` is an `Htable` and `h` two words. The token proves the
        // CPU has PMULL.
        unsafe { init(token, &mut r, &h) };
        r
    }

    /// Folds whole blocks of `input` into the GHASH state `xi`.
    pub(crate) fn ghash(&self, xi: &mut [u8; 16], input: &[[u8; 16]]) {
        // aws-lc loads the first block before checking the length.
        if input.is_empty() {
            return;
        }
        // SAFETY: `input` is `size_of_val(input)` readable bytes, a multiple
        // of 16, and the empty-input check ensures there is at least one block.
        unsafe { ghash_blocks(self.token, xi, self, input) }
    }
}

/// Initializes the table from the two GHASH key words.
///
/// # Safety
/// The CPU token must be valid for the current CPU.
#[inline]
unsafe fn init(_: HaveCryptoExt, table: &mut GhashTable, key: &[u64; 2]) {
    // SAFETY: the token enables the instructions and the arrays match the C layout.
    unsafe { asm_call!(unsafe extern "C" gcm_init_v8(table, key)) }
}

/// Folds nonempty input into the GHASH state.
///
/// # Safety
/// The CPU token must be valid for the current CPU, and input must contain
/// at least one block.
#[inline]
unsafe fn ghash_blocks(
    _: HaveCryptoExt,
    xi: &mut [u8; 16],
    table: &GhashTable,
    input: &[[u8; 16]],
) {
    // SAFETY: the caller guarantees nonempty input and the token enables the instructions.
    unsafe {
        asm_call!(unsafe extern "C" gcm_ghash_v8(xi, table, input.as_ptr().cast(), size_of_val(input)))
    }
}

impl Clone for GhashTable {
    fn clone(&self) -> Self {
        Self {
            val: self.val,
            token: self.token,
        }
    }
}

impl Drop for GhashTable {
    fn drop(&mut self) {
        low::zeroise_value(self);
    }
}

impl low::generic::zeroise::Zeroable for GhashTable {}
