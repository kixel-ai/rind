// Ported from the Argon2 reference implementation, Copyright 2015 Daniel
// Dinu, Dmitry Khovratovich, Jean-Philippe Aumasson, and Samuel Neves, under
// CC0-1.0.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Argon2's compression function on x86_64.
//!
//! The AVX2 kernel is written as one fixed-schedule assembly routine. It keeps
//! the 32 vectors of the working block and the pre-permutation value on a
//! 32-byte-aligned stack, so the Rust side contains no secret-dependent SIMD
//! code and the ABI boundary is small enough to audit directly.

use super::super::generic::argon2::{Argon2Block, Argon2Out, argon2_compress as portable};
use super::cpu::{HaveAvx2, HaveAvx512ForArgon2, HaveSsse3};

unsafe extern "C" {
    #[link_name = "rind_argon2_compress_avx2"]
    fn compress_avx2_asm(
        dst: *mut [u64; 128],
        a: *const [u64; 128],
        b: *const [u64; 128],
        xor_dst: bool,
    );
    #[link_name = "rind_argon2_prefetch"]
    fn prefetch_asm(block: *const Argon2Block);
}

core::arch::global_asm!(
    r#"
.text
.macro blamka_g a,b,c,d,t,u
    vmovdqa \a, \t
    vpaddq \b, \a, \a
    vpmuludq \b, \t, \u
    vpaddq \u, \u, \u
    vpaddq \u, \a, \a
    vpxor \a, \d, \d
    vpshufd $0xb1, \d, \d
    vmovdqa \c, \t
    vpaddq \d, \c, \c
    vpmuludq \d, \t, \u
    vpaddq \u, \u, \u
    vpaddq \u, \c, \c
    vpxor \c, \b, \b
    vpshufb .Lrot24(%rip), \b, \b
    vmovdqa \a, \t
    vpaddq \b, \a, \a
    vpmuludq \b, \t, \u
    vpaddq \u, \u, \u
    vpaddq \u, \a, \a
    vpxor \a, \d, \d
    vpshufb .Lrot16(%rip), \d, \d
    vmovdqa \c, \t
    vpaddq \d, \c, \c
    vpmuludq \d, \t, \u
    vpaddq \u, \u, \u
    vpaddq \u, \c, \c
    vpxor \c, \b, \b
    vmovdqa \b, \t
    vpaddq \b, \b, \b
    vpsrlq $63, \t, \t
    vpxor \t, \b, \b
.endm

.macro blamka_round_rows
    blamka_g %ymm0,%ymm1,%ymm2,%ymm3,%ymm8,%ymm9
    blamka_g %ymm4,%ymm5,%ymm6,%ymm7,%ymm8,%ymm9
    vpermq $0x39, %ymm1, %ymm1
    vpermq $0x4e, %ymm2, %ymm2
    vpermq $0x93, %ymm3, %ymm3
    vpermq $0x39, %ymm5, %ymm5
    vpermq $0x4e, %ymm6, %ymm6
    vpermq $0x93, %ymm7, %ymm7
    blamka_g %ymm0,%ymm1,%ymm2,%ymm3,%ymm8,%ymm9
    blamka_g %ymm4,%ymm5,%ymm6,%ymm7,%ymm8,%ymm9
    vpermq $0x93, %ymm1, %ymm1
    vpermq $0x4e, %ymm2, %ymm2
    vpermq $0x39, %ymm3, %ymm3
    vpermq $0x93, %ymm5, %ymm5
    vpermq $0x4e, %ymm6, %ymm6
    vpermq $0x39, %ymm7, %ymm7
.endm

.macro blend_swap x,y,mask,out,t
    vpblendd $\mask, \y, \x, \out
    vpermq $0xb1, \out, \out
.endm

.macro blamka_round_columns
    blamka_g %ymm0,%ymm2,%ymm4,%ymm6,%ymm8,%ymm9
    blamka_g %ymm1,%ymm3,%ymm5,%ymm7,%ymm8,%ymm9
    vmovdqa %ymm2, %ymm8
    vmovdqa %ymm3, %ymm9
    blend_swap %ymm8,%ymm9,0x33,%ymm2,%ymm8
    blend_swap %ymm8,%ymm9,0xcc,%ymm3,%ymm8
    vmovdqa %ymm4, %ymm8
    vmovdqa %ymm5, %ymm4
    vmovdqa %ymm8, %ymm5
    vmovdqa %ymm6, %ymm8
    vmovdqa %ymm7, %ymm9
    blend_swap %ymm8,%ymm9,0xcc,%ymm6,%ymm8
    blend_swap %ymm8,%ymm9,0x33,%ymm7,%ymm8
    blamka_g %ymm0,%ymm2,%ymm4,%ymm6,%ymm8,%ymm9
    blamka_g %ymm1,%ymm3,%ymm5,%ymm7,%ymm8,%ymm9
    vmovdqa %ymm2, %ymm8
    vmovdqa %ymm3, %ymm9
    blend_swap %ymm8,%ymm9,0xcc,%ymm2,%ymm8
    blend_swap %ymm8,%ymm9,0x33,%ymm3,%ymm8
    vmovdqa %ymm4, %ymm8
    vmovdqa %ymm5, %ymm4
    vmovdqa %ymm8, %ymm5
    vmovdqa %ymm6, %ymm8
    vmovdqa %ymm7, %ymm9
    blend_swap %ymm8,%ymm9,0x33,%ymm6,%ymm8
    blend_swap %ymm8,%ymm9,0xcc,%ymm7,%ymm8
.endm


.p2align 4
.globl rind_argon2_compress_avx2
rind_argon2_compress_avx2:
    pushq %rbp
    movq %rsp, %rbp
    andq $-32, %rsp
    subq $2368, %rsp
    vmovdqa %ymm6, 2048(%rsp)
    vmovdqa %ymm7, 2080(%rsp)
    vmovdqa %ymm8, 2112(%rsp)
    vmovdqa %ymm9, 2144(%rsp)
    vmovdqa %ymm10, 2176(%rsp)
    vmovdqa %ymm11, 2208(%rsp)
    vmovdqa %ymm12, 2240(%rsp)
    vmovdqa %ymm13, 2272(%rsp)
    vmovdqa %ymm14, 2304(%rsp)
    vmovdqa %ymm15, 2336(%rsp)

    # state = a ^ b, and r = state ^ dst when xor_dst is set.
    xorl %eax, %eax
.Linit:
    vmovdqa (%rsi,%rax), %ymm0
    vpxor (%rdx,%rax), %ymm0, %ymm0
    vmovdqa %ymm0, (%rsp,%rax)
    testb %cl, %cl
    jz .Linit_no_xor
    vpxor (%rdi,%rax), %ymm0, %ymm0
.Linit_no_xor:
    vmovdqa %ymm0, 1024(%rsp,%rax)
    addq $32, %rax
    cmpq $1024, %rax
    jne .Linit

    # P over each pair of rows. Each group is eight contiguous vectors.
    xorl %eax, %eax
.Lrows:
    vmovdqa   0(%rsp,%rax), %ymm0
    vmovdqa  32(%rsp,%rax), %ymm1
    vmovdqa  64(%rsp,%rax), %ymm2
    vmovdqa  96(%rsp,%rax), %ymm3
    vmovdqa 128(%rsp,%rax), %ymm4
    vmovdqa 160(%rsp,%rax), %ymm5
    vmovdqa 192(%rsp,%rax), %ymm6
    vmovdqa 224(%rsp,%rax), %ymm7
    blamka_round_rows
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
    jne .Lrows

    # P over each pair of columns. The four groups are strided by four
    # vectors, so the eight loads below are contiguous in each column pair.
    xorl %eax, %eax
.Lcolumns:
    vmovdqa   0(%rsp,%rax), %ymm0
    vmovdqa 128(%rsp,%rax), %ymm1
    vmovdqa 256(%rsp,%rax), %ymm2
    vmovdqa 384(%rsp,%rax), %ymm3
    vmovdqa 512(%rsp,%rax), %ymm4
    vmovdqa 640(%rsp,%rax), %ymm5
    vmovdqa 768(%rsp,%rax), %ymm6
    vmovdqa 896(%rsp,%rax), %ymm7
    blamka_round_columns
    vmovdqa %ymm0,   0(%rsp,%rax)
    vmovdqa %ymm1, 128(%rsp,%rax)
    vmovdqa %ymm2, 256(%rsp,%rax)
    vmovdqa %ymm3, 384(%rsp,%rax)
    vmovdqa %ymm4, 512(%rsp,%rax)
    vmovdqa %ymm5, 640(%rsp,%rax)
    vmovdqa %ymm6, 768(%rsp,%rax)
    vmovdqa %ymm7, 896(%rsp,%rax)
    addq $32, %rax
    cmpq $128, %rax
    jne .Lcolumns

    # dst = state ^ r.
    xorl %eax, %eax
.Loutput:
    vmovdqa (%rsp,%rax), %ymm0
    vpxor 1024(%rsp,%rax), %ymm0, %ymm0
    vmovdqa %ymm0, (%rdi,%rax)
    addq $32, %rax
    cmpq $1024, %rax
    jne .Loutput
    vmovdqa 2048(%rsp), %ymm6
    vmovdqa 2080(%rsp), %ymm7
    vmovdqa 2112(%rsp), %ymm8
    vmovdqa 2144(%rsp), %ymm9
    vmovdqa 2176(%rsp), %ymm10
    vmovdqa 2208(%rsp), %ymm11
    vmovdqa 2240(%rsp), %ymm12
    vmovdqa 2272(%rsp), %ymm13
    vmovdqa 2304(%rsp), %ymm14
    vmovdqa 2336(%rsp), %ymm15
    vzeroupper
    movq %rbp, %rsp
    popq %rbp
    ret

.p2align 5
.Lrot24:
.byte 3,4,5,6,7,0,1,2,11,12,13,14,15,8,9,10
.byte 3,4,5,6,7,0,1,2,11,12,13,14,15,8,9,10
.Lrot16:
.byte 2,3,4,5,6,7,0,1,10,11,12,13,14,15,8,9
.byte 2,3,4,5,6,7,0,1,10,11,12,13,14,15,8,9

.text
.p2align 4
.globl rind_argon2_prefetch
rind_argon2_prefetch:
    xorl %eax, %eax
.Lprefetch:
    prefetcht0 (%rdi,%rax)
    addq $64, %rax
    cmpq $1024, %rax
    jne .Lprefetch
    ret
"#,
    options(att_syntax)
);

/// Argon2's compression function, as `low::generic::argon2` defines it, on the fastest code this CPU runs.
#[derive(Clone, Copy)]
pub(crate) enum Argon2Kernel {
    Avx512(HaveAvx512ForArgon2),
    Avx2(HaveAvx2),
    Ssse3(HaveSsse3),
    Portable,
}

impl Argon2Kernel {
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
            // SAFETY: the dispatch token proves AVX-512F.
            Self::Avx512(_) => unsafe { super::argon2_avx512::compress(x, y, out) },
            Self::Avx2(_) => {
                let (dst, xor_dst) = match out {
                    Argon2Out::Set(dst) => (dst.as_mut_ptr().cast(), false),
                    Argon2Out::Xor(dst) => (core::ptr::from_mut(dst).cast(), true),
                };
                // SAFETY: the dispatch token proves AVX2 and all pointers name full blocks.
                unsafe {
                    compress_avx2_asm(dst, x.0.as_ptr().cast(), y.0.as_ptr().cast(), xor_dst)
                };
            }
            // SAFETY: the dispatch token proves SSSE3.
            Self::Ssse3(_) => unsafe { super::argon2_ssse3::compress(x, y, out) },
            Self::Portable => portable(x, y, out),
        }
    }

    #[inline(always)]
    pub(in crate::low) fn prefetch(self, block: *const Argon2Block) {
        // SAFETY: prefetch has no architecturally visible result and never faults.
        unsafe { prefetch_asm(block) };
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
                Argon2Out::Set(dst) => (dst.as_mut_ptr().cast(), false),
                Argon2Out::Xor(dst) => (core::ptr::from_mut(dst).cast(), true),
            };
            // SAFETY: AVX2 was checked above and the test owns complete blocks.
            unsafe { compress_avx2_asm(dst, x.0.as_ptr().cast(), y.0.as_ptr().cast(), xor_dst) };
        });
    }
}
