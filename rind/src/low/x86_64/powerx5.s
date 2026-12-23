# Copyright 2011-2016 The OpenSSL Project Authors. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0
#
# rind's structured copy of aws-lc's `bn_powerx5`, from
# crypto/fipsmodule/bn/asm/x86_64-mont5.pl at aws-lc
# d313cb9ce0014174205d54dce2fbd70b694afb8f: aws-lc's instructions, in the
# structure of the program `proofs/verified-garbage/RindIsa/X86_64/Powerx5.lean`
# models, whose bytes `admin/prove lean` checks this assembles to. It calls
# rind's structured copies of the routines aws-lc's calls,
# `bn_sqrx8x_internal`, `bn_postx4x_internal`, and `bn_mulx4x_internal`,
# rather than carrying them. Before the first square it zeroes the two
# scratch words after the square's product, as rind's `bn_sqrx8x_mont` does:
# `bn_sqrx8x_internal` loads them, and they reach only the overflow flag
# before it is cleared, but memcheck carries them into every result and fails
# `admin/ctgrind`, and the square's contract takes them zero. The frame's
# alternative bound,
# `4096 - 320 + 2 r9`, is `lea` of `r9` twice rather than of no base, the same
# value in as many bytes, which rind's model can encode, as in
# `sqrx8x_mont.s`. The page walk's loop is aligned to 16 bytes, as
# `bn_sqr8x_mont`'s and `bn_mulx4x_mont`'s are, past a `jmp` that skips the
# padding, so their proven walk covers it. Instructions aws-lc writes as
# bytes are spelled out.
	movq	%rsp,%rax
.cfi_def_cfa_register	%rax
	pushq	%rbx
.cfi_offset	%rbx,-16
	pushq	%rbp
.cfi_offset	%rbp,-24
	pushq	%r12
.cfi_offset	%r12,-32
	pushq	%r13
.cfi_offset	%r13,-40
	pushq	%r14
.cfi_offset	%r14,-48
	pushq	%r15
.cfi_offset	%r15,-56
	shll	$3,%r9d
	leaq	(%r9,%r9,2),%r10
	negq	%r9
	movq	(%r8),%r8
	leaq	-320(%rsp,%r9,2),%r11
	movq	%rsp,%rbp
	subq	%rdi,%r11
	andq	$4095,%r11
	cmpq	%r11,%r10
	jb	1f
	subq	%r11,%rbp
	leaq	-320(%rbp,%r9,2),%rbp
	jmp	2f

	.p2align	5
1:
	leaq	4096-320(%r9,%r9,1),%r10
	leaq	-320(%rbp,%r9,2),%rbp
	subq	%r10,%r11
	movq	$0,%r10
	cmovcq	%r10,%r11
	subq	%r11,%rbp
2:
	andq	$-64,%rbp
	movq	%rsp,%r11
	subq	%rbp,%r11
	andq	$-4096,%r11
	leaq	(%r11,%rbp,1),%rsp
	movq	(%rsp),%r10
	cmpq	%rbp,%rsp
	ja	3f
	jmp	4f

	.p2align	4
3:
	leaq	-4096(%rsp),%rsp
	movq	(%rsp),%r10
	cmpq	%rbp,%rsp
	ja	3b
4:
	movq	%r9,%r10
	negq	%r9
	pxor	%xmm0,%xmm0
	movq	%rdi,%xmm1
	movq	%rcx,%xmm2
	movq	%r10,%xmm3
	movq	%rdx,%xmm4
	movq	%r8,32(%rsp)
	movq	%rax,40(%rsp)
.cfi_escape	0x0f,0x05,0x77,0x28,0x06,0x23,0x08
	movdqu	%xmm0,48(%rsp,%r9,2)
	call	{bn_sqrx8x_internal}
	call	{bn_postx4x_internal}
	call	{bn_sqrx8x_internal}
	call	{bn_postx4x_internal}
	call	{bn_sqrx8x_internal}
	call	{bn_postx4x_internal}
	call	{bn_sqrx8x_internal}
	call	{bn_postx4x_internal}
	call	{bn_sqrx8x_internal}
	call	{bn_postx4x_internal}
	movq	%r10,%r9
	movq	%rsi,%rdi
	movq	%xmm2,%rcx
	movq	%xmm4,%rdx
	movq	40(%rsp),%rax
	call	{bn_mulx4x_internal}
	movq	40(%rsp),%rsi
.cfi_def_cfa	%rsi,8
	movq	$1,%rax
	movq	-48(%rsi),%r15
.cfi_restore	%r15
	movq	-40(%rsi),%r14
.cfi_restore	%r14
	movq	-32(%rsi),%r13
.cfi_restore	%r13
	movq	-24(%rsi),%r12
.cfi_restore	%r12
	movq	-16(%rsi),%rbp
.cfi_restore	%rbp
	movq	-8(%rsi),%rbx
.cfi_restore	%rbx
	leaq	(%rsi),%rsp
.cfi_def_cfa_register	%rsp
	.byte	0xf3,0xc3
