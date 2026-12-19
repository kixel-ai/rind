// Ported from the Argon2 reference implementation, Copyright 2015 Daniel
// Dinu, Dmitry Khovratovich, Jean-Philippe Aumasson, and Samuel Neves, under
// CC0-1.0.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Argon2's compression function on x86_64: AVX-512F where the CPU has it
//! (`argon2_avx512`), then AVX2, here, then SSSE3 (`argon2_ssse3`), then the
//! portable G.
//!
//! The AVX2 fill is a port of the Argon2 reference implementation's `blamka-round-opt.h`,
//! whose layout holds a block's 128 words in 32 vectors
//! of four: one row's step of P is one call on four vectors, and so is two
//! columns', after their words are moved into place. It runs adds,
//! 32-by-32-bit multiplies, xors, shuffles, and blends, none of which take
//! time that depends on their values.

use super::super::generic::argon2::{Argon2Block, Argon2Out, argon2_compress as portable};
use super::argon2_avx2_impl;
use super::cpu::{HaveAvx2, HaveAvx512ForArgon2, HaveSsse3};

unsafe extern "C" {
    #[link_name = "rind_argon2_avx2"]
    fn compress_asm(
        dst: *mut [u64; 128],
        a: *const [u64; 128],
        b: *const [u64; 128],
        xor_dst: bool,
    );
}

core::arch::global_asm!(
    ".text",
    ".globl rind_argon2_avx2",
    ".p2align 4",
    "rind_argon2_avx2:",
    "call {implementation}",
    "ret",
    implementation = sym compress_impl,
);

#[inline(never)]
unsafe extern "C" fn compress_impl(
    dst: *mut [u64; 128],
    a: *const [u64; 128],
    b: *const [u64; 128],
    xor_dst: bool,
) {
    unsafe { argon2_avx2_impl::compress_raw(dst, a, b, xor_dst) };
}

unsafe fn compress_asm_block(x: &Argon2Block, y: &Argon2Block, out: Argon2Out<'_>) {
    let (dst, xor_dst) = match out {
        Argon2Out::Set(dst) => (dst.as_mut_ptr().cast(), false),
        Argon2Out::Xor(dst) => (core::ptr::from_mut(dst).cast(), true),
    };
    unsafe { compress_asm(dst, x.0.as_ptr().cast(), y.0.as_ptr().cast(), xor_dst) };
}

/// Argon2's compression function, as `low::generic::argon2` defines it, on
/// the fastest code this CPU runs.
#[derive(Clone, Copy)]
pub(crate) enum Argon2Kernel {
    Avx512(HaveAvx512ForArgon2),
    Avx2(HaveAvx2),
    Ssse3(HaveSsse3),
    Portable,
}

impl Argon2Kernel {
    /// The fastest G this CPU runs, picked once so no block checks again.
    ///
    /// AVX-512F measured 1.56x and 1.14x AVX2 on a Ryzen 9 9950X (Zen 5) at
    /// 16 MiB and 64 MiB, and 1.29x and 1.22x on a Xeon 6975P-C (Granite
    /// Rapids). SSSE3 measured 1.12x to 1.22x the portable G with AVX2
    /// denied.
    pub(crate) fn new() -> Self {
        if let Some(token) = HaveAvx512ForArgon2::check() {
            Self::Avx512(token)
        } else if let Some(token) = HaveAvx2::check() {
            Self::Avx2(token)
        } else if let Some(token) = HaveSsse3::check() {
            Self::Ssse3(token)
        } else {
            Self::Portable
        }
    }

    /// Writes G(`x`, `y`) to `out`.
    #[inline(always)]
    pub(in crate::low) fn compress(self, x: &Argon2Block, y: &Argon2Block, out: Argon2Out<'_>) {
        match self {
            // SAFETY: the token proves AVX-512F
            Self::Avx512(_) => unsafe { super::argon2_avx512::compress(x, y, out) },
            // SAFETY: the token proves AVX2
            Self::Avx2(_) => unsafe { compress_asm_block(x, y, out) },
            // SAFETY: the token proves SSSE3
            Self::Ssse3(_) => unsafe { super::argon2_ssse3::compress(x, y, out) },
            Self::Portable => portable(x, y, out),
        }
    }

    /// Fetches `block`'s 16 cache lines toward L1, whatever its kernel.
    #[inline(always)]
    pub(in crate::low) fn prefetch(self, block: *const Argon2Block) {
        argon2_avx2_impl::prefetch(block);
    }
}
