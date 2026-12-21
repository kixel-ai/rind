-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

module
public import RindIsa.AArch64
@[expose] public section

/-! s2n-bignum's arm/generic/bignum_eq.S as rind's inline block, which
ends at CSET, before RET. Lengths m and n arrive in x0 and x2, the limbs'
addresses in x1 and x3. -/

namespace Rind.AArch64.BignumEq
open VG

/-- `n > m`: fold y's top limbs into x5 until the lengths meet. -/
def yTop : Prog isa := .loop (.block [
  .vg (.subImm .x .x2 .x2 1), .ldrRegShl .x4 .x3 .x2, .vg (.logic .orr .x .x5 .x5 .x4),
  .cmpReg .x0 .x2]) (.flags .ne)

/-- `m ≥ n`: the same for x, entered at its test, which falls through for `m = n`. -/
def xTop : Prog isa := .ite (.flags .eq) (.block []) (.loop (.block [
  .vg (.subImm .x .x0 .x0 1), .ldrRegShl .x4 .x1 .x0, .vg (.logic .orr .x .x5 .x5 .x4),
  .cmpReg .x0 .x2]) (.flags .ne))

/-- The common `min(m, n)` limbs, skipped when there are none. x2 is reused. -/
def common : Prog isa := .ite (.vg (.zero .x .x0)) (.block []) (.loop (.block [
  .vg (.subImm .x .x0 .x0 1), .ldrRegShl .x4 .x1 .x0, .ldrRegShl .x2 .x3 .x0,
  .vg (.logic .eor .x .x4 .x4 .x2), .vg (.logic .orr .x .x5 .x5 .x4)]) (.vg (.nonzero .x .x0)))

/-- The 23 words up to the final RET's offset. -/
def prog : Prog isa :=
  .seq (.block [.movZero .x5, .cmpReg .x0 .x2])
    (.seq (.ite (.flags .hs) xTop yTop) (.seq common (.block [.cmpZr .x5, .csetEq .x0])))

end Rind.AArch64.BignumEq
