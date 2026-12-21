-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

module
public import RindIsa.AArch64
@[expose] public section

/-! s2n-bignum's `bignum_demont.S` as a structured inline block. -/

namespace Rind.AArch64.BignumDemont
open VG

/-- The word-level negated inverse setup. -/
def inverse : List Instr :=
  [.vg (.ldr .x .x11 .x3 0), .vg (.lsl .x .x4 .x11 2), .vg (.sub .x .x4 .x11 .x4),
   .eorImm .x4 .x4 1 63, .vg (.movz .x .x5 1 0),
   .vg (.madd .x .x5 .x11 .x4 .x5), .vg (.mul .x .x6 .x5 .x5),
   .vg (.madd .x .x4 .x5 .x4 .x4), .vg (.mul .x .x5 .x6 .x6),
   .vg (.madd .x .x4 .x6 .x4 .x4), .vg (.mul .x .x6 .x5 .x5),
   .vg (.madd .x .x4 .x5 .x4 .x4), .vg (.madd .x .x4 .x6 .x4 .x4)]

/-- Copy `x` into `z`, with a public limb counter. -/
def copyLoop : Prog isa := .seq (.block [.movZero .x5]) (.loop (.block [
  .ldrRegShl .x11 .x2 .x5, .strRegShl .x11 .x1 .x5,
  .vg (.addImm .x .x5 .x5 1), .cmpReg .x5 .x0]) (.flags .lo))

/-- The inner Montgomery reduction over limbs after the zeroth limb. -/
def montLoop : Prog isa := .seq (.block [
  .vg (.ldr .x .x9 .x1 0), .vg (.mul .x .x7 .x9 .x4),
  .vg (.ldr .x .x11 .x3 0), .vg (.mul .x .x10 .x7 .x11), .vg (.umulh .x8 .x7 .x11),
  .vg (.adds .x .x9 .x9 .x10), .vg (.movz .x .x6 1 0), .vg (.subImm .x .x11 .x0 1)])
  (.seq (.ite (.vg (.zero .x .x11)) (.block [])
    (.loop (.block [
      .ldrRegShl .x11 .x3 .x6, .ldrRegShl .x9 .x1 .x6,
      .vg (.mul .x .x10 .x7 .x11), .vg (.adcs .x .x9 .x9 .x8),
      .vg (.umulh .x8 .x7 .x11), .adcZr .x8 .x8,
      .vg (.adds .x .x9 .x9 .x10), .vg (.subImm .x .x10 .x6 1),
      .strRegShl .x9 .x1 .x10, .vg (.addImm .x .x6 .x6 1),
      .vg (.sub .x .x11 .x6 .x0)]) (.vg (.nonzero .x .x11))))
    (.block [.adcZeroLeft .x8 .x8, .vg (.subImm .x .x10 .x6 1),
      .strRegShl .x8 .x1 .x10]))

/-- Restart the counter after the copy and reduce once per limb. -/
def outerLoop : Prog isa := .seq (.block [.movZero .x5])
  (.loop (.seq montLoop (.block [.vg (.addImm .x .x5 .x5 1), .cmpReg .x5 .x0])) (.flags .lo))

/-- Compare and conditionally subtract the modulus. -/
def correction : Prog isa := .seq (.block [.subsZeros .x6])
  (.seq (.loop (.block [
    .ldrRegShl .x11 .x1 .x6, .ldrRegShl .x9 .x3 .x6, .sbcsCmp .x11 .x9,
    .vg (.addImm .x .x6 .x6 1), .vg (.sub .x .x11 .x6 .x0)]) (.vg (.nonzero .x .x11)))
    (.seq (.block [.csetmCs .x8, .subsZeros .x6])
      (.loop (.block [
        .ldrRegShl .x11 .x1 .x6, .ldrRegShl .x9 .x3 .x6,
        .vg (.logic .and .x .x9 .x9 .x8), .vg (.sbcs .x .x11 .x11 .x9),
        .strRegShl .x11 .x1 .x6, .vg (.addImm .x .x6 .x6 1),
        .vg (.sub .x .x11 .x6 .x0)]) (.vg (.nonzero .x .x11)))))

/-- All 65 words before RET. The first CBZ skips the rest for k = 0. -/
def prog : Prog isa := .ite (.vg (.zero .x .x0)) (.block [])
  (.seq (.block inverse) (.seq copyLoop (.seq outerLoop correction)))

end Rind.AArch64.BignumDemont
