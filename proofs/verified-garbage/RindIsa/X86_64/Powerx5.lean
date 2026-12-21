-- Copyright 2011-2016 The OpenSSL Project Authors. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0

module
public import RindIsa.X86_64.Sqrx8x
public import RindIsa.X86_64.Mulx4xInternal
@[expose] public section

/-!
# rind's structured copy of aws-lc's `bn_powerx5`

rind's naked function `low::x86_64::mont_exp::bn_powerx5`, aws-lc's
`bn_powerx5` (`crypto/fipsmodule/bn/asm/x86_64-mont5.pl`), in rind's model of
x86_64: `bn_powerx5(rp = rdi, ap = rsi, table = rdx, np = rcx, n0 = r8, num =
r9, power)`, `power` the stack's second word, for `num` a multiple of eight
from eight, given the word at `n0` is `-np^-1 mod 2^64`. It saves the
callee-saved registers and the stack pointer, moves `rsp` down to a frame of
`2 num + 40` words 64-byte aligned, nudged a page lower if it would share
`rp`'s offset within a page, probing each page; keeps `rp`, `np`, `-8 num`,
and `table` in XMM registers and `n0` and the old stack pointer in the frame,
and zeroes the square's two scratch words. It squares five times, each by
`bn_sqrx8x_internal` (`Sqrx8x.prog`) then `bn_postx4x_internal`
(`Postx4x.prog`), which leaves the square in `rp` and `rsi` at it; then
multiplies `rp` by the table's entry at `power` by `bn_mulx4x_internal`
(`Mulx4xInternal.prog`), into `rp`.

`rind-low/src/low/x86_64/powerx5.s` is aws-lc's text with each call of a routine
it carries made a call of rind's copy, and the frame's alternative bound
`4096 - 320 + 2 r9` as `lea r10, [r9 + r9 + 3776]` rather than aws-lc's `lea
r10, [r9 * 2 + 3776]`, which has no base, the same value in as many bytes,
and its page walk aligned to 16 bytes as `bn_sqr8x_mont`'s is.
`admin/prove lean` checks that `function prog` is the function's bytes as
rind's Linux release build emits it, with the calls' relocations.
-/

namespace Rind.X86_64.Powerx5

open VG VG.X86_64 Rind.X86_64.Mul4x

/-- Save the callee-saved registers and the stack pointer, scale `num` to bytes, load `n0`, and test whether the
frame below `rsp` would share `rp`'s offset within a page. -/
def prologue : List Instr :=
  [.vg (.mov .rax (.reg .rsp)),
   .push .rbx,
   .push .rbp,
   .push .r12,
   .push .r13,
   .push .r14,
   .push .r15,
   .vg (.shift32 .shl .r9 3),
   .lea .r10 (mx .r9 .r9 2 0),
   .neg .r9,
   .vg (.mov .r8 (.mem (m .r8 0))),
   .lea .r11 (mx .rsp .r9 2 (-320)),
   .vg (.mov .rbp (.reg .rsp)),
   .vg (.alu .sub .r11 (.reg .rdi)),
   .vg (.alu .and .r11 (.imm 4095)),
   .vg (.alu .cmp .r10 (.reg .r11))]

/-- The frame's bottom, `2 num + 40` words below `rsp`, moved below `rp`'s offset within the page. -/
def spNear : List Instr :=
  [.vg (.alu .sub .rbp (.reg .r11)),
   .lea .rbp (mx .rbp .r9 2 (-320))]

/-- The frame's bottom, moved down by what `rp`'s offset within the page exceeds the frame by, if it does. -/
def spAlt : List Instr :=
  [.lea .r10 (mx .r9 .r9 1 3776),
   .lea .rbp (mx .rbp .r9 2 (-320)),
   .vg (.alu .sub .r11 (.reg .r10)),
   .vg (.mov .r10 (.imm 0)),
   .vg (.cmov .b .r11 (.reg .r10)),
   .vg (.alu .sub .rbp (.reg .r11))]

/-- Align the frame's bottom to 64 bytes, and move `rsp` down to it, at most a page from where it was, probing
it. -/
def frame : List Instr :=
  [.vg (.alu .and .rbp (.imm (-64))),
   .vg (.mov .r11 (.reg .rsp)),
   .vg (.alu .sub .r11 (.reg .rbp)),
   .vg (.alu .and .r11 (.imm (-4096))),
   .leaRsp (mx .r11 .rbp 1 0),
   .vg (.mov .r10 (.mem (m .rsp 0))),
   .vg (.alu .cmp .rsp (.reg .rbp))]

/-- Move `rsp` down a page more, probing it. -/
def walk : List Instr :=
  [.leaRsp (m .rsp (-4096)),
   .vg (.mov .r10 (.mem (m .rsp 0))),
   .vg (.alu .cmp .rsp (.reg .rbp))]

/-- Pass `rp`, `np`, `-8 num`, and `table` in XMM registers, save `n0` and the old stack pointer, and zero the
square's two scratch words. -/
def setup : List Instr :=
  [.vg (.mov .r10 (.reg .r9)),
   .neg .r9,
   .vg (.xop (.bin .pxor .xmm0 .xmm0)),
   .vg (.xop (.movq .xmm1 .rdi)),
   .vg (.xop (.movq .xmm2 .rcx)),
   .vg (.xop (.movq .xmm3 .r10)),
   .vg (.xop (.movq .xmm4 .rdx)),
   .vg (.store (m .rsp 32) .r8),
   .vg (.store (m .rsp 40) .rax),
   .vg (.movdquStore (mx .rsp .r9 2 48) .xmm0)]

/-- Pass `-8 num`, `rp` as both operands, `np`, `table`, and the old stack pointer to the multiplication. -/
def mulArgs : List Instr :=
  [.vg (.mov .r9 (.reg .r10)),
   .vg (.mov .rdi (.reg .rsi)),
   .vg (.movqR .rcx .xmm2),
   .vg (.movqR .rdx .xmm4),
   .vg (.mov .rax (.mem (m .rsp 40)))]

/-- Return 1, restoring the callee-saved registers and the stack pointer. -/
def epilogue : List Instr :=
  [.vg (.mov .rsi (.mem (m .rsp 40))),
   .vg (.mov .rax (.imm 1)),
   .vg (.mov .r15 (.mem (m .rsi (-48)))),
   .vg (.mov .r14 (.mem (m .rsi (-40)))),
   .vg (.mov .r13 (.mem (m .rsi (-32)))),
   .vg (.mov .r12 (.mem (m .rsi (-24)))),
   .vg (.mov .rbp (.mem (m .rsi (-16)))),
   .vg (.mov .rbx (.mem (m .rsi (-8)))),
   .leaRsp (m .rsi 0)]

/-- The Rust paths of the functions the routine calls, as `RindIsa/Proven.lean` names them. -/
def sqr : String := "rind_low::low::x86_64::mont::bn_sqrx8x_internal"
def post : String := "rind_low::low::x86_64::mont_exp::bn_postx4x_internal"
def mul : String := "rind_low::low::x86_64::mont_exp::bn_mulx4x_internal"

/-- A square and its postprocessing. -/
def square : Prog isa := .seq (.call sqr Sqrx8x.prog) (.call post Postx4x.prog)

def prog : Prog isa :=
  .seq (.block prologue) <|
  .seq (.ite (.vg .b) (.seq (.block [.align 32]) (.block spAlt)) (.block spNear)) <|
  .seq (.block frame) <|
  .seq (.ite .a (.loop (.seq (.block [.align 16]) (.block walk)) .a) (.block [])) <|
  .seq (.block setup) <|
  .seq square <| .seq square <| .seq square <| .seq square <| .seq square <|
  .seq (.block mulArgs) <|
  .seq (.call mul Mulx4xInternal.prog) <|
  .block epilogue

end Rind.X86_64.Powerx5
