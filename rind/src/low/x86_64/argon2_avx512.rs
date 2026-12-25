// Ported from the Argon2 reference implementation, Copyright 2015 Daniel
// Dinu, Dmitry Khovratovich, Jean-Philippe Aumasson, and Samuel Neves, under
// CC0-1.0.
// SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

//! Argon2's AVX-512F compression kernel.
//!
//! The fixed-schedule kernel is naked assembly. It keeps the working block and
//! feed-forward value on a 64-byte-aligned stack, leaving no SIMD intrinsics in
//! Rust or LLVM's constant-time TCB.

use core::mem::MaybeUninit;

use super::super::generic::argon2::Argon2Block;

/// Writes the compression of `x` and `y` to `out`.
///
/// # Safety
/// The caller must have checked AVX-512F.
pub(super) unsafe fn set(x: &Argon2Block, y: &Argon2Block, out: &mut MaybeUninit<Argon2Block>) {
    // SAFETY: the caller checked AVX-512F, and each pointer names a full block.
    unsafe { compress_avx512_asm(out.as_mut_ptr(), x, y, 0) }
}

/// XORs the compression of `x` and `y` into `out`.
///
/// # Safety
/// The caller must have checked AVX-512F.
pub(super) unsafe fn xor(x: &Argon2Block, y: &Argon2Block, out: &mut Argon2Block) {
    // SAFETY: as `set`.
    unsafe { compress_avx512_asm(out, x, y, 1) }
}

/// Compresses two Argon2 blocks with AVX-512F.
///
/// # Safety
/// The caller must have checked AVX-512F and pass three complete blocks.
/// `xor_dst` is zero for set mode and nonzero for xor mode.
#[unsafe(naked)]
unsafe extern "sysv64" fn compress_avx512_asm(
    dst: *mut Argon2Block,
    a: *const Argon2Block,
    b: *const Argon2Block,
    xor_dst: usize,
) {
    core::arch::naked_asm!(
        r#"
.macro avx512_blamka_g a,b,c,d,u
    vpmuludq \b, \a, \u
    vpaddq \b, \a, \a
    vpaddq \u, \u, \u
    vpaddq \u, \a, \a
    vpxord \a, \d, \d
    vprorq $32, \d, \d
    vpmuludq \d, \c, \u
    vpaddq \d, \c, \c
    vpaddq \u, \u, \u
    vpaddq \u, \c, \c
    vpxord \c, \b, \b
    vprorq $24, \b, \b
    vpmuludq \b, \a, \u
    vpaddq \b, \a, \a
    vpaddq \u, \u, \u
    vpaddq \u, \a, \a
    vpxord \a, \d, \d
    vprorq $16, \d, \d
    vpmuludq \d, \c, \u
    vpaddq \d, \c, \c
    vpaddq \u, \u, \u
    vpaddq \u, \c, \c
    vpxord \c, \b, \b
    vprorq $63, \b, \b
.endm

# Exchange the low and high 256-bit halves of two ZMM registers.
.macro avx512_swap_halves a,b,t,u
    vshufi32x4 $68, \b, \a, \t
    vshufi32x4 $238, \b, \a, \u
    vmovdqa64 \t, \a
    vmovdqa64 \u, \b
.endm

# Interleave pairs of words from four columns.
.macro avx512_swap_quarters a,b,t,u
    vshufi32x4 $68, \b, \a, \t
    vshufi32x4 $238, \b, \a, \u
    vshufi32x4 $216, \t, \t, \a
    vshufi32x4 $216, \u, \u, \b
.endm

.macro avx512_unswap_quarters a,b,t,u
    vshufi32x4 $216, \a, \a, \t
    vshufi32x4 $216, \b, \b, \u
    vshufi32x4 $68, \u, \t, \a
    vshufi32x4 $238, \u, \t, \b
.endm

.macro avx512_blake_round a0,b0,c0,d0,a1,b1,c1,d1,u
    avx512_blamka_g \a0,\b0,\c0,\d0,\u
    avx512_blamka_g \a1,\b1,\c1,\d1,\u
    vpermq $57, \b0, \b0
    vpermq $57, \b1, \b1
    vpermq $78, \c0, \c0
    vpermq $78, \c1, \c1
    vpermq $147, \d0, \d0
    vpermq $147, \d1, \d1
    avx512_blamka_g \a0,\b0,\c0,\d0,\u
    avx512_blamka_g \a1,\b1,\c1,\d1,\u
    vpermq $147, \b0, \b0
    vpermq $147, \b1, \b1
    vpermq $78, \c0, \c0
    vpermq $78, \c1, \c1
    vpermq $57, \d0, \d0
    vpermq $57, \d1, \d1
.endm

    pushq %rbp
    movq %rsp, %rbp
    andq $-64, %rsp
    subq $2048, %rsp

    # The first pass operates on two groups of eight contiguous ZMM words.
    xorl %eax, %eax
2:
.macro avx512_load_pair n,off
    vmovdqu32 \off(%rsi,%rax), %zmm\n
    vpxord \off(%rdx,%rax), %zmm\n, %zmm\n
.endm
    avx512_load_pair 0,0
    avx512_load_pair 1,64
    avx512_load_pair 2,128
    avx512_load_pair 3,192
    avx512_load_pair 4,256
    avx512_load_pair 5,320
    avx512_load_pair 6,384
    avx512_load_pair 7,448
    testq %rcx, %rcx
    jne 3f
.macro avx512_save_set n,off
    vmovdqu32 %zmm\n, 1024+\off(%rsp,%rax)
.endm
    avx512_save_set 0,0
    avx512_save_set 1,64
    avx512_save_set 2,128
    avx512_save_set 3,192
    avx512_save_set 4,256
    avx512_save_set 5,320
    avx512_save_set 6,384
    avx512_save_set 7,448
    jmp 4f
3:
.macro avx512_save_xor n,off
    vpxord \off(%rdi,%rax), %zmm\n, %zmm8
    vmovdqu32 %zmm8, 1024+\off(%rsp,%rax)
.endm
    avx512_save_xor 0,0
    avx512_save_xor 1,64
    avx512_save_xor 2,128
    avx512_save_xor 3,192
    avx512_save_xor 4,256
    avx512_save_xor 5,320
    avx512_save_xor 6,384
    avx512_save_xor 7,448
4:
    avx512_swap_halves %zmm0,%zmm2,%zmm8,%zmm9
    avx512_swap_halves %zmm1,%zmm3,%zmm8,%zmm9
    avx512_swap_halves %zmm4,%zmm6,%zmm8,%zmm9
    avx512_swap_halves %zmm5,%zmm7,%zmm8,%zmm9
    avx512_blake_round %zmm0,%zmm2,%zmm1,%zmm3,%zmm4,%zmm6,%zmm5,%zmm7,%zmm9
    avx512_swap_halves %zmm0,%zmm2,%zmm8,%zmm9
    avx512_swap_halves %zmm1,%zmm3,%zmm8,%zmm9
    avx512_swap_halves %zmm4,%zmm6,%zmm8,%zmm9
    avx512_swap_halves %zmm5,%zmm7,%zmm8,%zmm9
.macro avx512_store_row n,off
    vmovdqu32 %zmm\n, \off(%rsp,%rax)
.endm
    avx512_store_row 0,0
    avx512_store_row 1,64
    avx512_store_row 2,128
    avx512_store_row 3,192
    avx512_store_row 4,256
    avx512_store_row 5,320
    avx512_store_row 6,384
    avx512_store_row 7,448
    addq $512, %rax
    cmpq $1024, %rax
    jne 2b

    # The second pass reads the eight interleaved columns for each half.
    xorl %eax, %eax
5:
    vmovdqu32   0(%rsp,%rax), %zmm0
    vmovdqu32 128(%rsp,%rax), %zmm1
    vmovdqu32 256(%rsp,%rax), %zmm2
    vmovdqu32 384(%rsp,%rax), %zmm3
    vmovdqu32 512(%rsp,%rax), %zmm4
    vmovdqu32 640(%rsp,%rax), %zmm5
    vmovdqu32 768(%rsp,%rax), %zmm6
    vmovdqu32 896(%rsp,%rax), %zmm7
    avx512_swap_quarters %zmm0,%zmm1,%zmm8,%zmm9
    avx512_swap_quarters %zmm2,%zmm3,%zmm8,%zmm9
    avx512_swap_quarters %zmm4,%zmm5,%zmm8,%zmm9
    avx512_swap_quarters %zmm6,%zmm7,%zmm8,%zmm9
    avx512_blake_round %zmm0,%zmm2,%zmm4,%zmm6,%zmm1,%zmm3,%zmm5,%zmm7,%zmm9
    avx512_unswap_quarters %zmm0,%zmm1,%zmm8,%zmm9
    avx512_unswap_quarters %zmm2,%zmm3,%zmm8,%zmm9
    avx512_unswap_quarters %zmm4,%zmm5,%zmm8,%zmm9
    avx512_unswap_quarters %zmm6,%zmm7,%zmm8,%zmm9
.macro avx512_finish n,off
    vpxord 1024+\off(%rsp,%rax), %zmm\n, %zmm\n
    vmovdqu32 %zmm\n, \off(%rdi,%rax)
.endm
    avx512_finish 0,0
    avx512_finish 1,128
    avx512_finish 2,256
    avx512_finish 3,384
    avx512_finish 4,512
    avx512_finish 5,640
    avx512_finish 6,768
    avx512_finish 7,896
    addq $64, %rax
    cmpq $128, %rax
    jne 5b
    vzeroupper
    movq %rbp, %rsp
    popq %rbp
    ret
"#,
        options(att_syntax),
    );
}

#[cfg(test)]
#[cfg_attr(coverage_nightly, coverage(off))]
mod tests {
    use super::*;
    use crate::low::generic::argon2::{Argon2Out, assert_matches_portable};
    use crate::low::x86_64::cpu::HaveAvx512ForArgon2;

    #[test]
    fn matches_portable() {
        let Some(_) = HaveAvx512ForArgon2::check() else {
            return;
        };
        assert_matches_portable(|x, y, out| {
            let (dst, xor_dst) = match out {
                Argon2Out::Set(dst) => (dst.as_mut_ptr(), 0usize),
                Argon2Out::Xor(dst) => (core::ptr::from_mut(dst), 1usize),
            };
            // SAFETY: the test checked AVX-512F and owns complete blocks.
            unsafe {
                asm_call!(unsafe extern "sysv64" compress_avx512_asm(dst, x, y, xor_dst));
            }
        });
    }

    #[test]
    #[ignore = "admin/ct-sde runs it under Intel SDE"]
    fn ct_sde_argon2_avx512() {
        use crate::low::x86_64::ct_sde;
        assert!(HaveAvx512ForArgon2::check().is_some(), "AVX-512F");
        let seed = ct_sde::seed();
        let mut x = Argon2Block::ZERO;
        let mut y = Argon2Block::ZERO;
        let mut out = Argon2Block::ZERO;
        for i in 0..128 {
            x.0[i] = (i as u64).wrapping_mul(seed);
            y.0[i] = (i as u64).wrapping_mul(seed ^ 0x1234_5678_9ABC_DEF0) ^ 0x00FF;
            out.0[i] = 0xFFFF_0000_FFFF_0000 ^ seed.wrapping_add(i as u64);
        }
        let word = ct_sde::traced(|| {
            // SAFETY: the assertion above proves AVX-512F.
            unsafe { xor(&x, &y, &mut out) };
            out.0[0]
        });
        core::hint::black_box(word);
    }
}
