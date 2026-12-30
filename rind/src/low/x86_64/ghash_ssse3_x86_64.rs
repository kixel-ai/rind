// Copyright (c) 2008 The OpenSSL Project.  All rights reserved.
// SPDX-License-Identifier: Apache-2.0

//! GHASH on SSSE3 alone, using aws-lc's `ghash-ssse3-x86_64` routine, for
//! CPUs missing any of AES-NI, PCLMULQDQ or SSE4.1.
//!
//! The assembly is aws-lc's, imported by `admin/import-aws-lc`, and the table
//! setup ports aws-lc's `gcm_init_ssse3` from `crypto/fipsmodule/modes/gcm.c`
//! at the commit the importer pins.
//! The routine multiplies by H four bits at a time, selecting each multiple
//! with `pshufb` from rows it reads in a fixed order, so its timing is
//! independent of the key and data. The Lean proofs in
//! `proofs/Rind/X86_64/GhashSsse3*.lean` cover the table constructor and
//! assembly against SP 800-38D. The assembly also has a proof that the
//! branch and address traces are independent of the key and data.

use super::cpu::HaveSsse3;
use crate::low;

/// A GHASH key as the routine reads it: aws-lc's `u128 Htable[16]`, holding
/// the multiples 0, H, 2H, ... 15H transposed, so row `i` holds byte `i` of
/// each multiple.
#[repr(C, align(16))]
#[derive(Clone)]
pub(crate) struct Ssse3Table([[u8; 16]; 16]);

impl Ssse3Table {
    /// Precomputes for the GHASH key `h`, AES's encryption of the zero block.
    #[expect(
        clippy::arithmetic_side_effects,
        clippy::indexing_slicing,
        reason = "every index is below 16, the tables' length, and i >= 3 where i - 1 is taken"
    )]
    pub(crate) fn new(h: &[u8; 16], _: HaveSsse3) -> Self {
        // aws-lc's `u128` is `{ hi, lo }`, and `gcm_init_ssse3` starts from
        // `{ H[1], H[0] }`, with the key's halves read big-endian as `H`.
        let h = u128::from_be_bytes(*h);
        let mut v = [h as u64, (h >> 64) as u64];
        // Multiplying by x three times gives the multiples for single bits,
        // and their sums the rest.
        let mut multiples = [[0u64; 2]; 16];
        for i in 0..4usize {
            multiples[8 >> i] = v;
            v = times_x(v);
        }
        for i in 3..16usize {
            multiples[i] = xor(
                multiples[i & (i - 1)],
                multiples[i & 0usize.wrapping_sub(i)],
            );
        }

        let mut rows = [[0u8; 16]; 16];
        for j in 0..16 {
            let [hi, lo] = multiples[j];
            let (hi, lo) = (hi.to_le_bytes(), lo.to_le_bytes());
            for i in 0..8 {
                rows[i][j] = hi[i];
                rows[i + 8][j] = lo[i];
            }
        }
        Self(rows)
    }

    /// Folds whole blocks of `input` into the GHASH state `xi`, held in the
    /// byte order of a block.
    pub(crate) fn ghash(&self, xi: &mut [u8; 16], input: &[[u8; 16]]) {
        // aws-lc's loop runs at least once.
        if input.is_empty() {
            return;
        }
        // SAFETY: `input` is not empty, and only a `HaveSsse3` token builds
        // `self`.
        unsafe { ghash_call(xi, self, input) }
    }
}

/// Folds `input`, which must not be empty, into `xi`, on a CPU with SSSE3.
unsafe fn ghash_call(xi: &mut [u8; 16], table: &Ssse3Table, input: &[[u8; 16]]) {
    // SAFETY: `input` is `size_of_val(input)` readable bytes, a multiple of
    // 16, and `table` is aligned. The caller proved SSSE3, all the routine
    // needs.
    unsafe {
        asm_call!(unsafe extern "sysv64" gcm_ghash_ssse3(xi, table, input.as_ptr(), size_of_val(input)))
    }
}

impl Drop for Ssse3Table {
    fn drop(&mut self) {
        low::zeroise_value(self);
    }
}

// SAFETY: integers only.
unsafe impl low::generic::zeroise::Zeroable for Ssse3Table {}

/// aws-lc's `gcm_reduce_1bit`: `v` times x in GHASH's bit-reflected field.
fn times_x([hi, lo]: [u64; 2]) -> [u64; 2] {
    let carry = 0xe100_0000_0000_0000 & low::ct::opaque(0u64.wrapping_sub(hi & 1));
    [(lo << 63) | (hi >> 1), (lo >> 1) ^ carry]
}

fn xor([a0, a1]: [u64; 2], [b0, b1]: [u64; 2]) -> [u64; 2] {
    [a0 ^ b0, a1 ^ b1]
}

#[repr(C, align(16))]
struct Bytes([u8; 16]);

#[repr(C, align(16))]
struct Words([u64; 2]);

static REVERSE_BYTES: Bytes = Bytes(include!("aws_lc/ghash-ssse3-x86_64.reverse_bytes.rs"));
static LOW4_MASK: Words = Words(include!("aws_lc/ghash-ssse3-x86_64.low4_mask.rs"));

// It takes the System V ABI on every OS, since its text is aws-lc's ELF and
// Mach-O flavors, which read their arguments from its registers.
#[unsafe(naked)]
unsafe extern "sysv64" fn gcm_ghash_ssse3(
    xi: *mut [u8; 16],
    htable: *const Ssse3Table,
    input: *const [u8; 16],
    len: usize,
) {
    #[cfg(not(target_vendor = "apple"))]
    core::arch::naked_asm!(
        include_str!("aws_lc/gcm_ghash_ssse3.linux.s"),
        reverse_bytes = sym REVERSE_BYTES,
        low4_mask = sym LOW4_MASK,
        options(att_syntax),
    );
    #[cfg(target_vendor = "apple")]
    core::arch::naked_asm!(
        include_str!("aws_lc/gcm_ghash_ssse3.apple.s"),
        reverse_bytes = sym REVERSE_BYTES,
        low4_mask = sym LOW4_MASK,
        options(att_syntax),
    );
}
