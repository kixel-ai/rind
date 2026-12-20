// Ported from the Argon2 reference implementation, Copyright 2015 Daniel
// Dinu, Dmitry Khovratovich, Jean-Philippe Aumasson, and Samuel Neves, under
// CC0-1.0.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! SSSE3 compression processes one row or column in eight XMM registers.
//! The first KiB of the frame holds permuted rows, the second feed-forward.

use super::argon2::{ROT16, ROT24};

/// Requires SSSE3 and three aligned blocks. Only Xor reads the destination.
#[unsafe(naked)]
pub(super) unsafe extern "sysv64" fn compress_ssse3_asm(
    dst: *mut [u64; 128],
    a: *const [u64; 128],
    b: *const [u64; 128],
    xor_dst: usize,
) {
    core::arch::naked_asm!(
        r#"
.macro ssse3_add a,b,t
    movdqa \a, \t
    pmuludq \b, \t
    paddq \b, \a
    paddq \t, \t
    paddq \t, \a
.endm
.macro ssse3_g a,b,c,d,t
    ssse3_add \a,\b,\t
    pxor \a, \d
    pshufd $177, \d, \d
    ssse3_add \c,\d,\t
    pxor \c, \b
    pshufb %xmm10, \b
    ssse3_add \a,\b,\t
    pxor \a, \d
    pshufb %xmm11, \d
    ssse3_add \c,\d,\t
    pxor \c, \b
    movdqa \b, \t
    psrlq $63, \t
    paddq \b, \b
    pxor \t, \b
.endm
.macro ssse3_align a,b
    movdqa \a, %xmm8
    palignr $8, \b, \a
    palignr $8, %xmm8, \b
.endm
.macro ssse3_unalign a,b
    movdqa \a, %xmm8
    palignr $8, \b, %xmm8
    palignr $8, \a, \b
    movdqa \b, \a
    movdqa %xmm8, \b
.endm
.macro ssse3_round
    ssse3_g %xmm0,%xmm2,%xmm4,%xmm6,%xmm8
    ssse3_g %xmm1,%xmm3,%xmm5,%xmm7,%xmm9
    ssse3_align %xmm2,%xmm3
    ssse3_align %xmm6,%xmm7
    # Exchange the B and C halves by register assignment.
    ssse3_g %xmm0,%xmm3,%xmm5,%xmm6,%xmm8
    ssse3_g %xmm1,%xmm2,%xmm4,%xmm7,%xmm9
    ssse3_unalign %xmm2,%xmm3
    ssse3_unalign %xmm6,%xmm7
.endm
    pushq %rbp
    movq %rsp, %rbp
    andq $-32, %rsp
    subq $2048, %rsp
    movdqa {ROT24}(%rip), %xmm10
    movdqa {ROT16}(%rip), %xmm11
    xorl %eax, %eax
2:
.macro ssse3_fetch n,off
    movdqa \off(%rsi,%rax), %xmm\n
    pxor \off(%rdx,%rax), %xmm\n
.endm
    ssse3_fetch 0,0
    ssse3_fetch 1,16
    ssse3_fetch 2,32
    ssse3_fetch 3,48
    ssse3_fetch 4,64
    ssse3_fetch 5,80
    ssse3_fetch 6,96
    ssse3_fetch 7,112
    testq %rcx, %rcx
    jne 3f
    movdqa %xmm0, 1024(%rsp,%rax)
    movdqa %xmm1, 1040(%rsp,%rax)
    movdqa %xmm2, 1056(%rsp,%rax)
    movdqa %xmm3, 1072(%rsp,%rax)
    movdqa %xmm4, 1088(%rsp,%rax)
    movdqa %xmm5, 1104(%rsp,%rax)
    movdqa %xmm6, 1120(%rsp,%rax)
    movdqa %xmm7, 1136(%rsp,%rax)
    jmp 4f
3:
.macro ssse3_save n,off
    movdqa %xmm\n, %xmm8
    pxor \off(%rdi,%rax), %xmm8
    movdqa %xmm8, 1024+\off(%rsp,%rax)
.endm
    ssse3_save 0,0
    ssse3_save 1,16
    ssse3_save 2,32
    ssse3_save 3,48
    ssse3_save 4,64
    ssse3_save 5,80
    ssse3_save 6,96
    ssse3_save 7,112
4:
    ssse3_round
    movdqa %xmm0, 0(%rsp,%rax)
    movdqa %xmm1, 16(%rsp,%rax)
    movdqa %xmm2, 32(%rsp,%rax)
    movdqa %xmm3, 48(%rsp,%rax)
    movdqa %xmm4, 64(%rsp,%rax)
    movdqa %xmm5, 80(%rsp,%rax)
    movdqa %xmm6, 96(%rsp,%rax)
    movdqa %xmm7, 112(%rsp,%rax)
    addq $128, %rax
    cmpq $1024, %rax
    jne 2b
    xorl %eax, %eax
5:
    movdqa 0(%rsp,%rax), %xmm0
    movdqa 128(%rsp,%rax), %xmm1
    movdqa 256(%rsp,%rax), %xmm2
    movdqa 384(%rsp,%rax), %xmm3
    movdqa 512(%rsp,%rax), %xmm4
    movdqa 640(%rsp,%rax), %xmm5
    movdqa 768(%rsp,%rax), %xmm6
    movdqa 896(%rsp,%rax), %xmm7
    ssse3_round
.macro ssse3_emit n,off
    pxor 1024+\off(%rsp,%rax), %xmm\n
    movdqa %xmm\n, \off(%rdi,%rax)
.endm
    ssse3_emit 0,0
    ssse3_emit 1,128
    ssse3_emit 2,256
    ssse3_emit 3,384
    ssse3_emit 4,512
    ssse3_emit 5,640
    ssse3_emit 6,768
    ssse3_emit 7,896
    addq $16, %rax
    cmpq $128, %rax
    jne 5b
    movq %rbp, %rsp
    popq %rbp
    ret
"#,
        ROT24 = sym ROT24,
        ROT16 = sym ROT16,
        options(att_syntax),
    );
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::low::generic::argon2::Argon2Out;
    use crate::low::generic::argon2::assert_matches_portable;
    use crate::low::x86_64::cpu::HaveSsse3;

    #[test]
    fn matches_portable() {
        let Some(_) = HaveSsse3::check() else { return };
        assert_matches_portable(|x, y, out| {
            let (dst, xor_dst) = match out {
                Argon2Out::Set(dst) => (dst.as_mut_ptr().cast(), 0usize),
                Argon2Out::Xor(dst) => (core::ptr::from_mut(dst).cast(), 1usize),
            };
            // SAFETY: SSSE3 was checked above and the test owns complete blocks.
            unsafe {
                asm_call!(unsafe extern "sysv64" compress_ssse3_asm(
                    dst, x.0.as_ptr().cast(), y.0.as_ptr().cast(), xor_dst
                ));
            }
        });
    }
}
