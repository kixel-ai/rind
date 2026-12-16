-- Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

module
public import RindIsa.AArch64
@[expose] public section

/-! s2n-bignum's arm/generic/bignum_mux.S as rind's inline block
`bignum_mux_unchecked`. The selector p arrives in x0, the length k in x1,
and the addresses of z, x and y in x2, x3 and x4. -/

namespace Rind.AArch64.BignumMux
open VG

/-- The block's 8 words: nothing when k = 0, else NE from p once, then
z[i] := NE ? x[i] : y[i] from the top limb down, reusing x0. -/
def prog : Prog isa :=
  .ite (.vg (.zero .x .x1)) (.block [])
    (.seq (.block [.cmpImm .x0 0]) (.loop (.block [
      .vg (.subImm .x .x1 .x1 1), .ldrRegShl .x5 .x3 .x1, .ldrRegShl .x0 .x4 .x1,
      .vg (.cselc .x .x5 .x5 .x0 .ne), .strRegShl .x5 .x2 .x1]) (.vg (.nonzero .x .x1))))

end Rind.AArch64.BignumMux
