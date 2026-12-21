-- Copyright 2011-2016 The OpenSSL Project Authors. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0

module
public import RindIsa.X86_64.Mul4x
@[expose] public section

/-!
# rind's structured copy of aws-lc's `__bn_postx4x_internal`

rind's naked function `low::x86_64::mont_exp::bn_postx4x_internal`, the step
aws-lc's `bn_powerx5` (`crypto/fipsmodule/bn/asm/x86_64-mont5.pl`) calls after
each `bn_sqrx8x_internal`, in rind's model of x86_64. It takes what that
routine leaves: `rdi` at the upper half `t` of its frame's product, `rax` the
reduction's carry bit, `rbp` at `np`, and `rcx` `-8 num`; and `rp` in `xmm1`.
It writes `t + (2^(64 num) - np)` into `rp` where `rax` is set and `t` where
it is clear, four words a pass, each of `np`'s words masked by BMI1's `andn`
with `-rax`; `np`'s first word less one, which is its negation's for an odd
`np`. It leaves `rsi` at `rp` and `r9` `8 num`, as the next
`bn_sqrx8x_internal` takes them.

aws-lc's text jumps from its setup into its loop past the loop's loads. This
copy, `rind-low/src/low/x86_64/postx4x_internal.s`, is aws-lc's instructions in
the structure `layout` lays out: the setup, the first pass's tail (`body`),
and, if words are left, the loop, which tests at its bottom. `admin/prove
lean` checks that `function prog` is its bytes as rind's Linux release build
emits it.
-/

namespace Rind.X86_64.Postx4x

open VG VG.X86_64 Rind.X86_64.Mul4x

/-- Load `np`'s first four words, the first less one; make `rax` the mask, count the passes in `rcx`, keep
`-8 num` in `r9` and `r10`, point `rdx` and `rsi` at `rp`, and clear the carry word `r8`. -/
def setup : List Instr :=
  [.vg (.mov .r12 (.mem (m .rbp 0))),
   .vg (.mov .r10 (.reg .rcx)),
   .vg (.mov .r9 (.reg .rcx)),
   .neg .rax,
   .sar .rcx 5,
   .vg (.movqR .rdx .xmm1),
   .vg (.movqR .rsi .xmm1),
   .dec .r12,
   .vg (.mov .r13 (.mem (m .rbp 8))),
   .vg (.alu .xor .r8 (.reg .r8)),
   .vg (.mov .r14 (.mem (m .rbp 16))),
   .vg (.mov .r15 (.mem (m .rbp 24)))]

/-- Load four words of `np`. -/
def loads : List Instr :=
  [.vg (.mov .r12 (.mem (m .rbp 0))),
   .vg (.mov .r13 (.mem (m .rbp 8))),
   .vg (.mov .r14 (.mem (m .rbp 16))),
   .vg (.mov .r15 (.mem (m .rbp 24)))]

/-- Four words of `t` plus the complements of `np`'s, masked, with the carry `r8` keeps as its negation, into
`rp`. -/
def body : List Instr :=
  [.vg (.andn .r12 .r12 .rax),
   .lea .rbp (m .rbp 32),
   .vg (.andn .r13 .r13 .rax),
   .vg (.andn .r14 .r14 .rax),
   .vg (.andn .r15 .r15 .rax),
   .neg .r8,
   .vg (.alu .adc .r12 (.mem (m .rdi 0))),
   .vg (.alu .adc .r13 (.mem (m .rdi 8))),
   .vg (.alu .adc .r14 (.mem (m .rdi 16))),
   .vg (.alu .adc .r15 (.mem (m .rdi 24))),
   .vg (.store (m .rdx 0) .r12),
   .lea .rdi (m .rdi 32),
   .vg (.store (m .rdx 8) .r13),
   .vg (.alu .sbb .r8 (.reg .r8)),
   .vg (.store (m .rdx 16) .r14),
   .vg (.store (m .rdx 24) .r15),
   .lea .rdx (m .rdx 32),
   .inc .rcx]

/-- The loop's pass: the loads, then `body`. -/
def pass : Prog isa :=
  .seq (.block [.align 16]) (.seq (.block loads) (.block body))

def prog : Prog isa :=
  .seq (.block setup) <|
  .seq (.block body) <|
  .seq (.ite (.vg .e) (.block []) (.loop pass (.vg .ne))) <|
  .block [.neg .r9]

end Rind.X86_64.Postx4x
