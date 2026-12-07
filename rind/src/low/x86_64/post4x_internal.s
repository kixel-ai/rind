# Copyright 2011-2016 The OpenSSL Project Authors. All Rights Reserved.
# SPDX-License-Identifier: Apache-2.0
#
# rind's structured copy of aws-lc's `__bn_post4x_internal`, from
# crypto/fipsmodule/bn/asm/x86_64-mont5.pl at aws-lc
# d313cb9ce0014174205d54dce2fbd70b694afb8f: aws-lc's instructions, in the
# structure of the program `proofs/verified-garbage/RindIsa/X86_64/Post4x.lean`
# models, whose bytes `admin/prove lean` checks this assembles to. aws-lc's
# text jumps from its setup into the middle of its loop, past the loop's
# loads; this copy runs that first pass's tail once after the setup, then
# the whole loop, which tests at its bottom, if words are left, as
# `postx4x_internal.s` does. Instructions aws-lc writes as bytes are spelled
# out.
	movq	0(%rbp),%r12
	leaq	(%rdi,%r9,1),%rbx
	movq	%r9,%rcx
	movq	%xmm1,%rdi
	negq	%rax
	movq	%xmm1,%rsi
	sarq	$3+2,%rcx
	decq	%r12
	xorq	%r10,%r10
	movq	8(%rbp),%r13
	movq	16(%rbp),%r14
	movq	24(%rbp),%r15
	leaq	32(%rbp),%rbp
	notq	%r12
	notq	%r13
	notq	%r14
	notq	%r15
	andq	%rax,%r12
	andq	%rax,%r13
	andq	%rax,%r14
	andq	%rax,%r15
	negq	%r10
	adcq	0(%rbx),%r12
	adcq	8(%rbx),%r13
	adcq	16(%rbx),%r14
	adcq	24(%rbx),%r15
	movq	%r12,0(%rdi)
	leaq	32(%rbx),%rbx
	movq	%r13,8(%rdi)
	sbbq	%r10,%r10
	movq	%r14,16(%rdi)
	movq	%r15,24(%rdi)
	leaq	32(%rdi),%rdi
	incq	%rcx
	jz	2f

	.p2align	4
1:
	movq	0(%rbp),%r12
	movq	8(%rbp),%r13
	movq	16(%rbp),%r14
	movq	24(%rbp),%r15
	leaq	32(%rbp),%rbp
	notq	%r12
	notq	%r13
	notq	%r14
	notq	%r15
	andq	%rax,%r12
	andq	%rax,%r13
	andq	%rax,%r14
	andq	%rax,%r15
	negq	%r10
	adcq	0(%rbx),%r12
	adcq	8(%rbx),%r13
	adcq	16(%rbx),%r14
	adcq	24(%rbx),%r15
	movq	%r12,0(%rdi)
	leaq	32(%rbx),%rbx
	movq	%r13,8(%rdi)
	sbbq	%r10,%r10
	movq	%r14,16(%rdi)
	movq	%r15,24(%rdi)
	leaq	32(%rdi),%rdi
	incq	%rcx
	jnz	1b
2:
	movq	%r9,%r10
	negq	%r9
	.byte	0xf3,0xc3
