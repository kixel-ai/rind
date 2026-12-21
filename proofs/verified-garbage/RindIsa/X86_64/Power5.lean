-- Copyright 2011-2016 The OpenSSL Project Authors. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0

module
public import RindIsa.X86_64.Sqr8x
public import RindIsa.X86_64.Mul4xInternal
public import RindIsa.X86_64.Powerx5
@[expose] public section

/-!
# rind's structured copy of aws-lc's `bn_power5`

rind's naked function `low::x86_64::mont_exp::bn_power5`, aws-lc's
`bn_power5` (`crypto/fipsmodule/bn/asm/x86_64-mont5.pl`), in rind's model of
x86_64: `bn_powerx5` (`Powerx5.prog`) without BMI1, BMI2, and ADX, for the
same arguments. It makes the same frame by the same instructions but the
first `lea` of the prologue, 32-bit here, keeps `rp`, `np`, `-8 num`, and
`table` in XMM registers and `n0` and the old stack pointer in the frame,
and zeroes no scratch word, which `bn_sqr8x_internal` does not read. It
squares five times, each by `bn_sqr8x_internal` (`Sqr8x.prog`) then
`bn_post4x_internal` (`Post4x.prog`), which leaves the square in `rp` and
`rsi` at it; then multiplies `rp` by the table's entry at `power` by
`bn_mul4x_internal` (`Mul4xInternal.prog`), into `rp`.

`rind-low/src/low/x86_64/power5.s` is aws-lc's text with each call of a routine
it carries made a call of rind's copy, the frame's alternative bound as
`Powerx5.spAlt` computes it, and its page walk aligned to 16 bytes, as
`bn_powerx5`'s is. `admin/prove lean` checks that `function prog` is the
function's bytes as rind's Linux release build emits it, with the calls'
relocations.
-/

namespace Rind.X86_64.Power5

open VG VG.X86_64 Rind.X86_64.Mul4x

/-- `Powerx5.prologue` with aws-lc's 32-bit `lea` of `3·8 num`. -/
def prologue : List Instr :=
  [.vg (.mov .rax (.reg .rsp)),
   .push .rbx,
   .push .rbp,
   .push .r12,
   .push .r13,
   .push .r14,
   .push .r15,
   .vg (.shift32 .shl .r9 3),
   .lea32 .r10 (mx .r9 .r9 2 0),
   .neg .r9,
   .vg (.mov .r8 (.mem (m .r8 0))),
   .lea .r11 (mx .rsp .r9 2 (-320)),
   .vg (.mov .rbp (.reg .rsp)),
   .vg (.alu .sub .r11 (.reg .rdi)),
   .vg (.alu .and .r11 (.imm 4095)),
   .vg (.alu .cmp .r10 (.reg .r11))]

/-- Save `n0` and the old stack pointer, and pass `rp`, `np`, `-8 num`, and `table` in XMM registers. -/
def setup : List Instr :=
  [.vg (.mov .r10 (.reg .r9)),
   .neg .r9,
   .vg (.store (m .rsp 32) .r8),
   .vg (.store (m .rsp 40) .rax),
   .vg (.xop (.movq .xmm1 .rdi)),
   .vg (.xop (.movq .xmm2 .rcx)),
   .vg (.xop (.movq .xmm3 .r10)),
   .vg (.xop (.movq .xmm4 .rdx))]

/-- Pass `np`, `table`, `rp` as both operands, the old stack pointer, and `n0`'s address in the frame to the
multiplication. -/
def mulArgs : List Instr :=
  [.vg (.movqR .rcx .xmm2),
   .vg (.movqR .rdx .xmm4),
   .vg (.mov .rdi (.reg .rsi)),
   .vg (.mov .rax (.mem (m .rsp 40))),
   .lea .r8 (m .rsp 32)]

/-- The Rust paths of the functions the routine calls, as `RindIsa/Proven.lean` names them. -/
def sqr : String := "rind_low::low::x86_64::mont::bn_sqr8x_internal"
def post : String := "rind_low::low::x86_64::mont_exp::bn_post4x_internal"
def mul : String := "rind_low::low::x86_64::mont_exp::bn_mul4x_internal"

/-- A square and its postprocessing. -/
def square : Prog isa := .seq (.call sqr Sqr8x.prog) (.call post Post4x.prog)

def prog : Prog isa :=
  .seq (.block prologue) <|
  .seq (.ite (.vg .b) (.seq (.block [.align 32]) (.block Powerx5.spAlt)) (.block Powerx5.spNear)) <|
  .seq (.block Powerx5.frame) <|
  .seq (.ite .a (.loop (.seq (.block [.align 16]) (.block Powerx5.walk)) .a) (.block [])) <|
  .seq (.block setup) <|
  .seq square <| .seq square <| .seq square <| .seq square <| .seq square <|
  .seq (.block mulArgs) <|
  .seq (.call mul Mul4xInternal.prog) <|
  .block Powerx5.epilogue

end Rind.X86_64.Power5
