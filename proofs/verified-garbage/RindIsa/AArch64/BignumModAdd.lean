-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

module
public import RindIsa.AArch64
@[expose] public section

/-! s2n-bignum's arm/generic/bignum_modadd.S as rind's inline block
`bignum_modadd_unchecked`. The length k arrives in x0 and the addresses of
z, x, y and m in x1 to x4. Each loop walks the byte offset x5 up while x6
counts the limbs down. -/

namespace Rind.AArch64.BignumModAdd
open VG

/-- z := x + y, the carry out in x9. -/
def addLoop : Prog isa := .loop (.block [
  .ldrReg .x7 (.reg .x2) .x5, .ldrReg .x8 (.reg .x3) .x5, .vg (.adcs .x .x7 .x7 .x8),
  .strReg .x7 .x1 .x5, .vg (.addImm .x .x5 .x5 8), .vg (.subImm .x .x6 .x6 1)]) (.vg (.nonzero .x .x6))

/-- The borrow of z - m. -/
def cmpLoop : Prog isa := .loop (.block [
  .ldrReg .x7 (.reg .x1) .x5, .ldrReg .x8 (.reg .x4) .x5, .sbcsCmp .x7 .x8,
  .vg (.addImm .x .x5 .x5 8), .vg (.subImm .x .x6 .x6 1)]) (.vg (.nonzero .x .x6))

/-- z := z - (m AND x9). -/
def subLoop : Prog isa := .loop (.block [
  .ldrReg .x7 (.reg .x1) .x5, .ldrReg .x8 (.reg .x4) .x5, .vg (.logic .and .x .x8 .x8 .x9),
  .vg (.sbcs .x .x7 .x7 .x8), .strReg .x7 .x1 .x5, .vg (.addImm .x .x5 .x5 8),
  .vg (.subImm .x .x6 .x6 1)]) (.vg (.nonzero .x .x6))

/-- The block's 31 words, all skipped when k = 0. x9 becomes the mask of
x + y ≥ m. -/
def prog : Prog isa :=
  .seq (.block [.addsZr .x6 .x0]) (.ite (.flags .eq) (.block [])
    (.seq (.block [.addsZeros .x5]) (.seq addLoop
      (.seq (.block [.csetCs .x9, .movReg .x6 .x0, .subsZeros .x5]) (.seq cmpLoop
        (.seq (.block [.sbcsZr .x9 .x9, .mvnReg .x9 .x9, .movReg .x6 .x0, .subsZeros .x5])
          subLoop))))))

end Rind.AArch64.BignumModAdd
