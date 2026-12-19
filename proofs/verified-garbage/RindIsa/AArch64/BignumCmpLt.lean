-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

module
public import RindIsa.AArch64
@[expose] public section

/-! s2n-bignum's arm/generic/bignum_lt.S as rind's inline block
`bignum_cmp_lt`, whose first RET is a B to the block's end and whose last
ends the block. Lengths m and n arrive in x0 and x2, the limbs' addresses
in x1 and x3. -/

namespace Rind.AArch64.BignumCmpLt
open VG VG.AArch64

/-- x - y over the common limbs from index x4, while `r` counts them down. -/
def common (r : Reg) : Prog isa := .loop (.block [
  .ldrRegShl .x5 .x1 .x4, .ldrRegShl .x6 .x3 .x4, .sbcsCmp .x5 .x6,
  .vg (.addImm .x .x4 .x4 1), .vg (.subImm .x r r 1)]) (.vg (.nonzero .x r))

/-- `m ≥ n`, with x0 = m - n: the n common limbs, skipped when there are
none, then x's top limbs against zero. CC is the borrow. -/
def xLonger : Prog isa :=
  .seq (.ite (.vg (.zero .x .x2)) (.block []) (common .x2))
    (.seq (.ite (.vg (.zero .x .x0)) (.block []) (.loop (.block [
      .ldrRegShl .x5 .x1 .x4, .sbcsFlags .x5,
      .vg (.addImm .x .x4 .x4 1), .vg (.subImm .x .x0 .x0 1)]) (.vg (.nonzero .x .x0))))
      (.block [.csetCc .x0]))

/-- `n > m`: restore m, then the m common limbs, skipped with n kept when
there are none, then zero against y's top n - m limbs, at least one. -/
def yLonger : Prog isa :=
  .seq (.block [.vg (.adds .x .x0 .x0 .x2)])
    (.seq (.ite (.vg (.zero .x .x0)) (.block []) (.seq (.block [.vg (.sub .x .x2 .x2 .x0)]) (common .x0)))
      (.seq (.loop (.block [
        .ldrRegShl .x5 .x3 .x4, .sbcsCmpZeroLeft .x5,
        .vg (.addImm .x .x4 .x4 1), .vg (.subImm .x .x2 .x2 1)]) (.vg (.nonzero .x .x2)))
        (.block [.csetCc .x0])))

/-- The block's 33 words. The B.CC skips `xLonger` and its B past `yLonger`. -/
def prog : Prog isa :=
  .seq (.block [.movZero .x4, .vg (.subs .x .x0 .x0 .x2)]) (.ite (.flags .lo) yLonger xLonger)

end Rind.AArch64.BignumCmpLt
