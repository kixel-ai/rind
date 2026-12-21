-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module

public import VerifiedGarbage.TCB.AArch64.Isa

/-! # AArch64 byte copy

`copy` copies bytes between two non-overlapping regions and advances both pointers.
-/

@[expose] public section

namespace VG.Impl.ByteCopy.AArch64

open VG.AArch64

/-- `mov d, n` (as `add d, n, #0`). -/
def mov (d n : Reg) : Instr := .addImm .x d n 0

/-- One byte from `[src + so]` to `[dst + dd]`, advancing both pointers and
counting `cnt` down. -/
def copyBody (src : Reg) (so : Nat) (dst : Reg) (dd : Nat) (cnt : Reg) : List Instr :=
  [.ldrb .x9 src so, .strb .x9 dst dd, .addImm .x src src 1, .addImm .x dst dst 1,
    .subImm .x cnt cnt 1]

/-- Copies `cnt` bytes from `src + so` to `dst + dd`; afterwards `src` and
`dst` have advanced by the count and `cnt` is 0. -/
def copy (src : Reg) (so : Nat) (dst : Reg) (dd : Nat) (cnt : Reg) : Prog isa :=
  .ite (.zero .x cnt) (.block [])
    (.loop (.block (copyBody src so dst dd cnt)) (.nonzero .x cnt))

end VG.Impl.ByteCopy.AArch64
