// Ported from the Argon2 reference implementation, Copyright 2015 Daniel
// Dinu, Dmitry Khovratovich, Jean-Philippe Aumasson, and Samuel Neves, under
// CC0-1.0.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Argon2's compression function on x86_64.
//!
//! The AVX2 kernel is a fixed-schedule naked assembly routine. It keeps the
//! 32 vectors of the working block and the pre-permutation value on a
//! 32-byte-aligned stack, so the Rust side contains no secret-dependent SIMD
//! code and the ABI boundary is small enough to audit directly.

use super::super::generic::argon2::{Argon2Block, Argon2Out, argon2_compress as portable};
use super::argon2_avx512::compress_avx512_asm;
use super::argon2_ssse3::compress_ssse3_asm;
use super::cpu::{HaveAvx2, HaveAvx512ForArgon2, HaveSsse3};

#[repr(C, align(32))]
pub(super) struct ShuffleMask([u8; 32]);

pub(super) static ROT24: ShuffleMask = ShuffleMask([
    3, 4, 5, 6, 7, 0, 1, 2, 11, 12, 13, 14, 15, 8, 9, 10, 3, 4, 5, 6, 7, 0, 1, 2, 11, 12, 13, 14,
    15, 8, 9, 10,
]);
pub(super) static ROT16: ShuffleMask = ShuffleMask([
    2, 3, 4, 5, 6, 7, 0, 1, 10, 11, 12, 13, 14, 15, 8, 9, 2, 3, 4, 5, 6, 7, 0, 1, 10, 11, 12, 13,
    14, 15, 8, 9,
]);

#[unsafe(naked)]
unsafe extern "sysv64" fn compress_avx2_asm(
    dst: *mut [u64; 128],
    a: *const [u64; 128],
    b: *const [u64; 128],
    xor_dst: usize,
) {
    core::arch::naked_asm!(
        r#"
.macro blamka_g a,b,c,d,t,u
    vpmuludq \b, \a, \u
    vpaddq \b, \a, \a
    vpaddq \u, \u, \u
    vpaddq \u, \a, \a
    vpxor \a, \d, \d
    vpshufd $177, \d, \d
    vpmuludq \d, \c, \u
    vpaddq \d, \c, \c
    vpaddq \u, \u, \u
    vpaddq \u, \c, \c
    vpxor \c, \b, \b
    vpshufb %ymm10, \b, \b
    vpmuludq \b, \a, \u
    vpaddq \b, \a, \a
    vpaddq \u, \u, \u
    vpaddq \u, \a, \a
    vpxor \a, \d, \d
    vpshufb %ymm11, \d, \d
    vpmuludq \d, \c, \u
    vpaddq \d, \c, \c
    vpaddq \u, \u, \u
    vpaddq \u, \c, \c
    vpxor \c, \b, \b
    vpsrlq $63, \b, \t
    vpaddq \b, \b, \b
    vpxor \t, \b, \b
.endm

.macro blend_swap x,y,mask,out
    vpblendd $\mask, \y, \x, \out
    vpermq $177, \out, \out
.endm

    pushq %rbp
    movq %rsp, %rbp
    andq $-32, %rsp
    subq $2048, %rsp
    vmovdqa {ROT24}(%rip), %ymm10
    vmovdqa {ROT16}(%rip), %ymm11

    # Each pair of rows starts as x ^ y. Save the feed-forward value
    # before permuting the eight registers, reading dst only in Xor mode.
    xorl %eax, %eax
2:
.macro load_pair n,off
    vmovdqa \off(%rsi,%rax), %ymm\n
    vpxor \off(%rdx,%rax), %ymm\n, %ymm\n
.endm
    load_pair 0,0
    load_pair 1,32
    load_pair 2,64
    load_pair 3,96
    load_pair 4,128
    load_pair 5,160
    load_pair 6,192
    load_pair 7,224
    testq %rcx, %rcx
    jne 3f
    vmovdqa %ymm0, 1024(%rsp,%rax)
    vmovdqa %ymm1, 1056(%rsp,%rax)
    vmovdqa %ymm2, 1088(%rsp,%rax)
    vmovdqa %ymm3, 1120(%rsp,%rax)
    vmovdqa %ymm4, 1152(%rsp,%rax)
    vmovdqa %ymm5, 1184(%rsp,%rax)
    vmovdqa %ymm6, 1216(%rsp,%rax)
    vmovdqa %ymm7, 1248(%rsp,%rax)
    jmp 4f
3:
.macro save_xor n,off
    vpxor \off(%rdi,%rax), %ymm\n, %ymm8
    vmovdqa %ymm8, 1024+\off(%rsp,%rax)
.endm
    save_xor 0,0
    save_xor 1,32
    save_xor 2,64
    save_xor 3,96
    save_xor 4,128
    save_xor 5,160
    save_xor 6,192
    save_xor 7,224
4:
    blamka_g %ymm0,%ymm1,%ymm2,%ymm3,%ymm8,%ymm9
    blamka_g %ymm4,%ymm5,%ymm6,%ymm7,%ymm8,%ymm9
    vpermq $57, %ymm1, %ymm1
    vpermq $78, %ymm2, %ymm2
    vpermq $147, %ymm3, %ymm3
    vpermq $57, %ymm5, %ymm5
    vpermq $78, %ymm6, %ymm6
    vpermq $147, %ymm7, %ymm7
    blamka_g %ymm0,%ymm1,%ymm2,%ymm3,%ymm8,%ymm9
    blamka_g %ymm4,%ymm5,%ymm6,%ymm7,%ymm8,%ymm9
    vpermq $147, %ymm1, %ymm1
    vpermq $78, %ymm2, %ymm2
    vpermq $57, %ymm3, %ymm3
    vpermq $147, %ymm5, %ymm5
    vpermq $78, %ymm6, %ymm6
    vpermq $57, %ymm7, %ymm7
    vmovdqa %ymm0,   0(%rsp,%rax)
    vmovdqa %ymm1,  32(%rsp,%rax)
    vmovdqa %ymm2,  64(%rsp,%rax)
    vmovdqa %ymm3,  96(%rsp,%rax)
    vmovdqa %ymm4, 128(%rsp,%rax)
    vmovdqa %ymm5, 160(%rsp,%rax)
    vmovdqa %ymm6, 192(%rsp,%rax)
    vmovdqa %ymm7, 224(%rsp,%rax)
    addq $256, %rax
    cmpq $1024, %rax
    jne 2b

    # P over each pair of columns. The four groups are strided by four
    # vectors, so the eight loads below are contiguous in each column pair.
    xorl %eax, %eax
5:
    vmovdqa   0(%rsp,%rax), %ymm0
    vmovdqa 128(%rsp,%rax), %ymm1
    vmovdqa 256(%rsp,%rax), %ymm2
    vmovdqa 384(%rsp,%rax), %ymm3
    vmovdqa 512(%rsp,%rax), %ymm4
    vmovdqa 640(%rsp,%rax), %ymm5
    vmovdqa 768(%rsp,%rax), %ymm6
    vmovdqa 896(%rsp,%rax), %ymm7
    blamka_g %ymm0,%ymm2,%ymm4,%ymm6,%ymm8,%ymm9
    blamka_g %ymm1,%ymm3,%ymm5,%ymm7,%ymm8,%ymm9
    vmovdqa %ymm2, %ymm8
    vmovdqa %ymm3, %ymm9
    blend_swap %ymm8,%ymm9,0x33,%ymm2
    blend_swap %ymm8,%ymm9,0xcc,%ymm3
    vmovdqa %ymm4, %ymm8
    vmovdqa %ymm5, %ymm4
    vmovdqa %ymm8, %ymm5
    vmovdqa %ymm6, %ymm8
    vmovdqa %ymm7, %ymm9
    blend_swap %ymm8,%ymm9,0xcc,%ymm6
    blend_swap %ymm8,%ymm9,0x33,%ymm7
    blamka_g %ymm0,%ymm2,%ymm4,%ymm6,%ymm8,%ymm9
    blamka_g %ymm1,%ymm3,%ymm5,%ymm7,%ymm8,%ymm9
    vmovdqa %ymm2, %ymm8
    vmovdqa %ymm3, %ymm9
    blend_swap %ymm8,%ymm9,0xcc,%ymm2
    blend_swap %ymm8,%ymm9,0x33,%ymm3
    vmovdqa %ymm4, %ymm8
    vmovdqa %ymm5, %ymm4
    vmovdqa %ymm8, %ymm5
    vmovdqa %ymm6, %ymm8
    vmovdqa %ymm7, %ymm9
    blend_swap %ymm8,%ymm9,0x33,%ymm6
    blend_swap %ymm8,%ymm9,0xcc,%ymm7
    # Feed forward as each column pair leaves the registers.
.macro finish_pair n,off
    vpxor 1024+\off(%rsp,%rax), %ymm\n, %ymm\n
    vmovdqa %ymm\n, \off(%rdi,%rax)
.endm
    finish_pair 0,0
    finish_pair 1,128
    finish_pair 2,256
    finish_pair 3,384
    finish_pair 4,512
    finish_pair 5,640
    finish_pair 6,768
    finish_pair 7,896
    addq $32, %rax
    cmpq $128, %rax
    jne 5b
    vzeroupper
    movq %rbp, %rsp
    popq %rbp
    ret
"#,
        ROT24 = sym ROT24,
        ROT16 = sym ROT16,
        options(att_syntax),
    );
}

/// Argon2's compression function, as `low::generic::argon2` defines it, on the fastest code this CPU runs.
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

    #[inline(always)]
    pub(in crate::low) fn compress(self, x: &Argon2Block, y: &Argon2Block, out: Argon2Out<'_>) {
        match self {
            Self::Avx512(_) => {
                let (dst, xor_dst) = match out {
                    Argon2Out::Set(dst) => (dst.as_mut_ptr().cast(), 0usize),
                    Argon2Out::Xor(dst) => (core::ptr::from_mut(dst).cast(), 1usize),
                };
                // SAFETY: the dispatch token proves AVX-512F and all pointers name full blocks.
                unsafe {
                    compress_avx512_asm(dst, x.0.as_ptr().cast(), y.0.as_ptr().cast(), xor_dst)
                };
            }
            Self::Avx2(_) => {
                let (dst, xor_dst) = match out {
                    Argon2Out::Set(dst) => (dst.as_mut_ptr().cast(), 0usize),
                    Argon2Out::Xor(dst) => (core::ptr::from_mut(dst).cast(), 1usize),
                };
                // SAFETY: the dispatch token proves AVX2 and all pointers name full blocks.
                unsafe {
                    compress_avx2_asm(dst, x.0.as_ptr().cast(), y.0.as_ptr().cast(), xor_dst)
                };
            }
            Self::Ssse3(_) => {
                let (dst, xor_dst) = match out {
                    Argon2Out::Set(dst) => (dst.as_mut_ptr().cast(), 0usize),
                    Argon2Out::Xor(dst) => (core::ptr::from_mut(dst).cast(), 1usize),
                };
                // SAFETY: the dispatch token proves SSSE3 and all pointers name full blocks.
                unsafe {
                    compress_ssse3_asm(dst, x.0.as_ptr().cast(), y.0.as_ptr().cast(), xor_dst)
                };
            }
            Self::Portable => portable(x, y, out),
        }
    }

    #[inline(always)]
    pub(in crate::low) fn prefetch(self, block: *const Argon2Block) {
        for offset in (0..size_of::<Argon2Block>()).step_by(64) {
            #[allow(
                unused_unsafe,
                reason = "prefetch is safe on newer Rust but unsafe on the 1.90 MSRV"
            )]
            // SAFETY: a prefetch never faults and is not architecturally visible.
            unsafe {
                core::arch::x86_64::_mm_prefetch(
                    block.cast::<i8>().wrapping_add(offset),
                    core::arch::x86_64::_MM_HINT_T0,
                )
            };
        }
    }
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::low::generic::argon2::assert_matches_portable;

    #[test]
    fn matches_portable() {
        let Some(_) = HaveAvx2::check() else { return };
        assert_matches_portable(|x, y, out| {
            let (dst, xor_dst) = match out {
                Argon2Out::Set(dst) => (dst.as_mut_ptr().cast(), 0usize),
                Argon2Out::Xor(dst) => (core::ptr::from_mut(dst).cast(), 1usize),
            };
            // SAFETY: AVX2 was checked above and the test owns complete blocks.
            unsafe {
                asm_call!(unsafe extern "sysv64" compress_avx2_asm(
                    dst, x.0.as_ptr().cast(), y.0.as_ptr().cast(), xor_dst
                ));
            }
        });
    }
}
