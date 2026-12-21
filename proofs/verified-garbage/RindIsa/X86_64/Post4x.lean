-- Copyright 2011-2016 The OpenSSL Project Authors. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0

module
public import RindIsa.X86_64.Postx4x
@[expose] public section

/-!
# rind's structured copy of aws-lc's `__bn_post4x_internal`

rind's naked function `low::x86_64::mont_exp::bn_post4x_internal`, the step
aws-lc's `bn_power5` (`crypto/fipsmodule/bn/asm/x86_64-mont5.pl`) calls after
each `bn_sqr8x_internal`, in rind's model of x86_64: `bn_postx4x_internal`
(`Postx4x.prog`) without BMI1. It takes what that routine leaves: `rdi` at
the end of its frame's `2 num` words, whose upper half is `t`, `r9` `-8 num`,
`rax` the reduction's carry bit, and `rbp` at `np`; and `rp` in `xmm1`. It
writes `t + (2^(64 num) - np)` into `rp` where `rax` is set and `t` where it
is clear, four words a pass, each of `np`'s words complemented by `not` and
masked by `and` with `-rax`; `np`'s first word less one, which is its
negation's for an odd `np`. It leaves `rsi` at `rp`, `r9` `8 num`, and `r10`
`-8 num`, as the next `bn_sqr8x_internal` takes them.

aws-lc's text jumps from its setup into its loop past the loop's loads. This
copy, `rind-low/src/low/x86_64/post4x_internal.s`, is aws-lc's instructions in
the structure `layout` lays out: the setup, the first pass's tail (`body`),
and, if words are left, the loop, which tests at its bottom. `admin/prove
lean` checks that `function prog` is its bytes as rind's Linux release build
emits it.
-/

namespace Rind.X86_64.Post4x

open VG VG.X86_64 Rind.X86_64.Mul4x

/-- Load `np`'s first four words, the first less one; point `rbx` at `t`, count the passes in `rcx`, make `rax` the
mask, point `rdi` and `rsi` at `rp`, and clear the carry word `r10`. -/
def setup : List Instr :=
  [.vg (.mov .r12 (.mem (m .rbp 0))),
   .lea .rbx (mx .rdi .r9 1 0),
   .vg (.mov .rcx (.reg .r9)),
   .vg (.movqR .rdi .xmm1),
   .neg .rax,
   .vg (.movqR .rsi .xmm1),
   .sar .rcx 5,
   .dec .r12,
   .vg (.alu .xor .r10 (.reg .r10)),
   .vg (.mov .r13 (.mem (m .rbp 8))),
   .vg (.mov .r14 (.mem (m .rbp 16))),
   .vg (.mov .r15 (.mem (m .rbp 24)))]

/-- Four words of `t` plus the complements of `np`'s, masked, with the carry `r10` keeps as its negation, into
`rp`. -/
def body : List Instr :=
  [.lea .rbp (m .rbp 32),
   .notReg .r12,
   .notReg .r13,
   .notReg .r14,
   .notReg .r15,
   .vg (.alu .and .r12 (.reg .rax)),
   .vg (.alu .and .r13 (.reg .rax)),
   .vg (.alu .and .r14 (.reg .rax)),
   .vg (.alu .and .r15 (.reg .rax)),
   .neg .r10,
   .vg (.alu .adc .r12 (.mem (m .rbx 0))),
   .vg (.alu .adc .r13 (.mem (m .rbx 8))),
   .vg (.alu .adc .r14 (.mem (m .rbx 16))),
   .vg (.alu .adc .r15 (.mem (m .rbx 24))),
   .vg (.store (m .rdi 0) .r12),
   .lea .rbx (m .rbx 32),
   .vg (.store (m .rdi 8) .r13),
   .vg (.alu .sbb .r10 (.reg .r10)),
   .vg (.store (m .rdi 16) .r14),
   .vg (.store (m .rdi 24) .r15),
   .lea .rdi (m .rdi 32),
   .inc .rcx]

/-- The loop's pass: `Postx4x.loads`, then `body`. -/
def pass : Prog isa :=
  .seq (.block [.align 16]) (.seq (.block Postx4x.loads) (.block body))

/-- Leave `-8 num` in `r10` and `8 num` in `r9`. -/
def tail : List Instr := [.vg (.mov .r10 (.reg .r9)), .neg .r9]

def prog : Prog isa :=
  .seq (.block setup) <|
  .seq (.block body) <|
  .seq (.ite (.vg .e) (.block []) (.loop pass (.vg .ne))) <|
  .block tail

end Rind.X86_64.Post4x
