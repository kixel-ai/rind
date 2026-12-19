-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

module
public import RindIsa.AArch64
@[expose] public section

/-! s2n-bignum's `bignum_montmul.S` as a structured inline block. -/

namespace Rind.AArch64.BignumMontmul
open VG

/-- The word-level negated inverse setup. -/
def inverse : List Instr :=
  [.vg (.ldr .x .x14 .x4 0), .vg (.lsl .x .x5 .x14 2), .vg (.sub .x .x5 .x14 .x5),
   .eorImm .x5 .x5 2 60, .vg (.movz .x .x6 1 0),
   .vg (.madd .x .x6 .x14 .x5 .x6), .vg (.mul .x .x7 .x6 .x6),
   .vg (.madd .x .x5 .x6 .x14 .x5), .vg (.mul .x .x6 .x7 .x7),
   .vg (.madd .x .x5 .x7 .x14 .x5), .vg (.mul .x .x7 .x6 .x6),
   .vg (.madd .x .x5 .x6 .x14 .x5), .vg (.madd .x .x5 .x7 .x14 .x5)]

def zeroLoop : Prog isa := .seq (.block [.movZero .x8, .movZero .x14])
  (.loop (.block [
    .strRegShl .x14 .x1 .x8, .vg (.addImm .x .x8 .x8 1), Rind.AArch64.Instr.cmpReg .x8 .x0]) (.flags .lo))

def maddLoop : Prog isa := .seq (.block [
  .vg (.ldr .x .x9 .x2 0), .movZero .x10, .addsZeros .x11])
  (.seq (.loop (.block [
    .ldrRegShl .x14 .x3 .x10, .ldrRegShl .x12 .x1 .x10,
    .vg (.mul .x .x13 .x9 .x14), .vg (.adcs .x .x12 .x12 .x11),
    .vg (.umulh .x11 .x9 .x14), .adcZr .x11 .x11,
    .vg (.adds .x .x12 .x12 .x13), .strRegShl .x12 .x1 .x10,
    .vg (.addImm .x .x10 .x10 1), .vg (.sub .x .x14 .x10 .x0)]) (.vg (.nonzero .x .x14)))
    (.block [.vg (.adcs .x .x6 .x6 .x11), .adcZero .x7]))

def montLoop : Prog isa := .seq (.block [
  .vg (.ldr .x .x12 .x1 0), .vg (.mul .x .x9 .x12 .x5),
  .vg (.ldr .x .x14 .x4 0), .vg (.mul .x .x13 .x9 .x14), .vg (.umulh .x11 .x9 .x14),
  .vg (.adds .x .x12 .x12 .x13), .vg (.movz .x .x10 1 0), .vg (.subImm .x .x14 .x0 1)])
  (.ite (.vg (.zero .x .x14)) (.block [])
    (.seq (.loop (.block [
      .ldrRegShl .x14 .x4 .x10, .ldrRegShl .x12 .x1 .x10,
      .vg (.mul .x .x13 .x9 .x14), .vg (.adcs .x .x12 .x12 .x11),
      .vg (.umulh .x11 .x9 .x14), .adcZr .x11 .x11,
      .vg (.adds .x .x12 .x12 .x13), .vg (.subImm .x .x13 .x10 1),
      .strRegShl .x12 .x1 .x13, .vg (.addImm .x .x10 .x10 1),
      .vg (.sub .x .x14 .x10 .x0)]) (.vg (.nonzero .x .x14)))
      (.block [.vg (.adcs .x .x11 .x6 .x11), .adcZr .x6 .x7,
        .vg (.subImm .x .x13 .x10 1), .strRegShl .x11 .x1 .x13])))

def outerLoop : Prog isa := .seq (.block [.movZero .x8])
  (.loop (.seq maddLoop (.seq montLoop (.block [
    .vg (.addImm .x .x8 .x8 1), Rind.AArch64.Instr.cmpReg .x8 .x0]))) (.flags .lo))

def correction : Prog isa := .seq (.block [.subsZeros .x10])
  (.seq (.loop (.block [
    .ldrRegShl .x14 .x1 .x10, .ldrRegShl .x12 .x4 .x10, .sbcsCmp .x14 .x12,
    .vg (.addImm .x .x10 .x10 1), .vg (.sub .x .x14 .x10 .x0)]) (.vg (.nonzero .x .x14)))
    (.seq (.block [.sbcsFlags .x6, .csetmCc .x6, .subsZeros .x10])
      (.loop (.block [
        .ldrRegShl .x14 .x1 .x10, .ldrRegShl .x12 .x4 .x10,
        .vg (.logic .and .x .x12 .x12 .x6), .vg (.sbcs .x .x14 .x14 .x12),
        .strRegShl .x14 .x1 .x10, .vg (.addImm .x .x10 .x10 1),
        .vg (.sub .x .x14 .x10 .x0)]) (.vg (.nonzero .x .x14)))))

def prog : Prog isa := .seq (.block [.addsZr .x6 .x0])
  (.ite (.flags .eq) (.block [])
    (.seq (.block inverse) (.seq zeroLoop (.seq outerLoop correction))))

end Rind.AArch64.BignumMontmul
