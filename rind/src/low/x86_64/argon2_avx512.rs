// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Assembly boundary for the avx512f Argon2 compression kernel.

use crate::low::generic::argon2::{Argon2Block, Argon2Out};

unsafe extern "C" {
    #[link_name = "rind_argon2_avx512"]
    fn compress_asm(
        dst: *mut [u64; 128],
        a: *const [u64; 128],
        b: *const [u64; 128],
        xor_dst: bool,
    );
}

core::arch::global_asm!(
    ".text",
    ".globl rind_argon2_avx512",
    ".p2align 4",
    "rind_argon2_avx512:",
    "call {implementation}",
    "ret",
    implementation = sym compress_impl,
);

/// Writes G(`x`, `y`) to `out`.
///
/// # Safety
/// The dispatch token proves the required CPU feature and all pointers name
/// complete, suitably aligned blocks.
#[target_feature(enable = "avx512f")]
pub(crate) unsafe fn compress(x: &Argon2Block, y: &Argon2Block, out: Argon2Out<'_>) {
    let (dst, xor_dst) = match out {
        Argon2Out::Set(dst) => (dst.as_mut_ptr().cast(), false),
        Argon2Out::Xor(dst) => (core::ptr::from_mut(dst).cast(), true),
    };
    unsafe { compress_asm(dst, x.0.as_ptr().cast(), y.0.as_ptr().cast(), xor_dst) };
}

#[inline(never)]
unsafe extern "C" fn compress_impl(
    dst: *mut [u64; 128],
    a: *const [u64; 128],
    b: *const [u64; 128],
    xor_dst: bool,
) {
    unsafe { super::argon2_avx512_impl::compress_raw(dst, a, b, xor_dst) };
}
