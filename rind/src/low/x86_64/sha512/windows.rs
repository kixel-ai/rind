// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! The Win64 flavor of OpenSSL's `sha512_block_data_order_avx2`, imported by
//! `admin/import-openssl`. Its ELF flavor writes below the stack pointer, where
//! Windows may write at any time. No proof covers this one.

use super::K512;
use crate::low::x86_64::cpu::HaveAvx2;

/// Compresses `blocks`, a whole number of them, into `state` with the AVX2
/// routine.
///
/// # Safety
///
/// `blocks` must hold at least one whole block.
pub(super) unsafe fn compress_avx2(_: HaveAvx2, state: &mut [u64; 8], blocks: &[u8]) {
    // SAFETY: `blocks` is `len / 128` readable blocks, at least one, and the
    // token proves AVX2, BMI1, and BMI2.
    unsafe {
        asm_call!(unsafe extern "win64" sha512_block_data_order_avx2(state, blocks.as_ptr(), blocks.len() / 128))
    }
}

// The routine's exception handler calls `RtlVirtualUnwind`.
#[link(name = "kernel32")]
unsafe extern "system" {}

#[unsafe(naked)]
unsafe extern "win64" fn sha512_block_data_order_avx2(
    state: *mut [u64; 8],
    data: *const u8,
    blocks: usize,
) {
    core::arch::naked_asm!(
        include_str!("../openssl/sha512_block_data_order_avx2.windows.s"),
        K512 = sym K512,
        options(att_syntax),
    );
}

#[cfg(all(test, rind_std))]
mod tests {
    use super::*;
    use crate::low::x86_64::win64_unwind;

    // Three blocks take the routine's loop, which hashes two at once, twice,
    // the second time with one block.
    #[test]
    fn unwinds_from_every_instruction() {
        if HaveAvx2::check().is_none() {
            return;
        }
        let blocks = [0x5a; 3 * 128];
        let mut state = [0; 8];
        win64_unwind::check(sha512_block_data_order_avx2 as *const () as usize, || {
            // SAFETY: `blocks` is three readable blocks, and the CPU has AVX2,
            // BMI1, and BMI2.
            unsafe { sha512_block_data_order_avx2(&mut state, blocks.as_ptr(), 3) }
        });
    }
}
