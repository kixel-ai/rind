# Copyright 2011-2016 The OpenSSL Project Authors. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0
#
# rind's structured copy of aws-lc's `__bn_postx4x_internal`, from
# crypto/fipsmodule/bn/asm/x86_64-mont5.pl at aws-lc
# d313cb9ce0014174205d54dce2fbd70b694afb8f: aws-lc's instructions, in the
# structure of the program `proofs/verified-garbage/RindIsa/X86_64/Postx4x.lean`
# proves, whose bytes `admin/prove lean` checks this assembles to. aws-lc's
# text jumps from its setup into the middle of its loop, past the loop's
# loads; this copy runs that first pass's tail once after the setup, then
# the whole loop, which tests at its bottom, if words are left. Instructions
# aws-lc writes as bytes are spelled out.
	movq	0(%rbp),%r12
	movq	%rcx,%r10
	movq	%rcx,%r9
	negq	%rax
	sarq	$3+2,%rcx
	movq	%xmm1,%rdx
	movq	%xmm1,%rsi
	decq	%r12
	movq	8(%rbp),%r13
	xorq	%r8,%r8
	movq	16(%rbp),%r14
	movq	24(%rbp),%r15
	andnq	%rax,%r12,%r12
	leaq	32(%rbp),%rbp
	andnq	%rax,%r13,%r13
	andnq	%rax,%r14,%r14
	andnq	%rax,%r15,%r15
	negq	%r8
	adcq	0(%rdi),%r12
	adcq	8(%rdi),%r13
	adcq	16(%rdi),%r14
	adcq	24(%rdi),%r15
	movq	%r12,0(%rdx)
	leaq	32(%rdi),%rdi
	movq	%r13,8(%rdx)
	sbbq	%r8,%r8
	movq	%r14,16(%rdx)
	movq	%r15,24(%rdx)
	leaq	32(%rdx),%rdx
	incq	%rcx
	jz	2f

	.p2align	4
1:
	movq	0(%rbp),%r12
	movq	8(%rbp),%r13
	movq	16(%rbp),%r14
	movq	24(%rbp),%r15
	andnq	%rax,%r12,%r12
	leaq	32(%rbp),%rbp
	andnq	%rax,%r13,%r13
	andnq	%rax,%r14,%r14
	andnq	%rax,%r15,%r15
	negq	%r8
	adcq	0(%rdi),%r12
	adcq	8(%rdi),%r13
	adcq	16(%rdi),%r14
	adcq	24(%rdi),%r15
	movq	%r12,0(%rdx)
	leaq	32(%rdi),%rdi
	movq	%r13,8(%rdx)
	sbbq	%r8,%r8
	movq	%r14,16(%rdx)
	movq	%r15,24(%rdx)
	leaq	32(%rdx),%rdx
	incq	%rcx
	jnz	1b
2:
	negq	%r9
	.byte	0xf3,0xc3
