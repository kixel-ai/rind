-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0

module
public import RindIsa.X86_64
@[expose] public section

/-!
# The PCLMULQDQ GHASH of `ghash::hash_blocks` and `ghash::key_powers`

`prog` is `hash_blocks`. The state is at RDI, the key's powers H⁸ to H at RSI,
and RCX blocks, at least one, at RDX. XMM0 holds the byte reversal, XMM1 the
reduction's constant, and XMM2 the state. A `batch` multiplies the next eight
blocks, or those left, by the table's last powers, R8 pointing at the first of
them. It sums the products' low, middle and high halves in XMM3, XMM4 and
XMM5, and reduces them once.

`keyPowers` is `key_powers`. The table is at RDI, H in its last row, and the
seven rows before it are to fill. XMM0, XMM7, XMM8 and XMM9 hold H to H⁴,
which every later power is a product of.
-/

namespace Rind.X86_64.GhashClmul
open VG VG.X86_64

def m (b : Reg) (d : Int) : MemOp := { base := b, disp := d }

def x (op : XBinOp) (d r : XReg) : Instr := .vg (.xop (.bin op d r))
def clmul (d r : XReg) (sel : BitVec 8) : Instr := .vg (.xop (.pclmulqdq d r sel))
def swap (d r : XReg) : Instr := .vg (.xop (.pshufd d r 0x4e))
def alu (op : AluOp) (d : Reg) (src : Src) : Instr := .vg (.alu op d src)

/-- The byte reversal, the reduction's constant, and the state. -/
def enter : List Instr :=
  [.vg (.movImm64 .rax 0x08090a0b0c0d0e0f), .vg (.xop (.movq .xmm0 .rax)),
   .vg (.movImm64 .rax 0x0001020304050607), .vg (.xop (.movq .xmm1 .rax)),
   x .punpcklqdq .xmm0 .xmm1,
   .vg (.movImm64 .rax 0xc200000000000000), .vg (.xop (.movq .xmm1 .rax)),
   .vg (.movdquLoad .xmm2 (m .rdi 0)), x .pshufb .xmm2 .xmm0]

/-- Take `min 8 RCX` blocks into RAX, point R8 at the power for the first,
and clear the sums. -/
def group : List Instr :=
  [.vg (.mov32 .rax (.imm 8)), alu .cmp .rcx (.imm 8), .vg (.cmov .b .rax (.reg .rcx)),
   alu .sub .rcx (.reg .rax), .vg (.mov .r9 (.reg .rax)), .vg (.shift .shl .r9 4),
   .lea .r8 (m .rsi 128), alu .sub .r8 (.reg .r9),
   x .pxor .xmm3 .xmm3, x .pxor .xmm4 .xmm4, x .pxor .xmm5 .xmm5]

/-- The block at RDX, its bytes reversed. -/
def load : List Instr := [.vg (.movdquLoad .xmm6 (m .rdx 0)), x .pshufb .xmm6 .xmm0]

/-- Add XMM6 times the power at R8 to the sums, and move to the next block. -/
def step : List Instr :=
  [.vg (.movdquLoad .xmm7 (m .r8 0)),
   x .movdqa .xmm8 .xmm6, clmul .xmm8 .xmm7 0x00, x .pxor .xmm3 .xmm8,
   x .movdqa .xmm8 .xmm6, clmul .xmm8 .xmm7 0x11, x .pxor .xmm5 .xmm8,
   swap .xmm8 .xmm6, x .pxor .xmm8 .xmm6, swap .xmm6 .xmm7, x .pxor .xmm6 .xmm7,
   clmul .xmm8 .xmm6 0x00, x .pxor .xmm4 .xmm8,
   alu .add .rdx (.imm 16), alu .add .r8 (.imm 16), alu .sub .rax (.imm 1)]

/-- Reduce the sums to XMM2. -/
def fold : List Instr :=
  [x .pxor .xmm4 .xmm3, x .pxor .xmm4 .xmm5,
   swap .xmm2 .xmm3, clmul .xmm3 .xmm1 0x00, x .pxor .xmm4 .xmm2, x .pxor .xmm4 .xmm3,
   swap .xmm2 .xmm4, clmul .xmm4 .xmm1 0x00, x .pxor .xmm2 .xmm5, x .pxor .xmm2 .xmm4]

/-- Reduce the sums to the state, and test whether blocks remain. -/
def reduce : List Instr := fold ++ [alu .test .rcx (.reg .rcx)]

/-- Up to eight blocks, the first added to the state. -/
def batch : Prog isa :=
  .seq (.block (group ++ load ++ [x .pxor .xmm6 .xmm2] ++ step)) <|
  .seq (.ite (.vg .e) (.block []) (.loop (.block (load ++ step)) (.vg .ne))) <|
  .block reduce

def leave : List Instr := [x .pshufb .xmm2 .xmm0, .vg (.movdquStore (m .rdi 0) .xmm2)]

def prog : Prog isa := .seq (.block enter) <| .seq (.loop batch (.vg .ne)) (.block leave)

/-- XMM2 is `a` times `b`. -/
def mul (a b : XReg) : List Instr :=
  [x .movdqa .xmm3 a, clmul .xmm3 b 0x00, x .movdqa .xmm5 a, clmul .xmm5 b 0x11,
   swap .xmm4 a, x .pxor .xmm4 a, swap .xmm6 b, x .pxor .xmm6 b, clmul .xmm4 .xmm6 0x00] ++ fold

/-- XMM2 and row `i` are `a` times `b`. -/
def power (a b : XReg) (i : Nat) : List Instr := mul a b ++ [.vg (.movdquStore (m .rdi (16 * i)) .xmm2)]

/-- Keep the last power in `d`. -/
def keep (d : XReg) : List Instr := [x .movdqa d .xmm2]

/-- The reduction's constant, and H, loaded as the two words Rust stored. -/
def keyEnter : List Instr :=
  [.vg (.movImm64 .rax 0xc200000000000000), .vg (.xop (.movq .xmm1 .rax)),
   .vg (.mov .rax (.mem (m .rdi 112))), .vg (.xop (.movq .xmm0 .rax)),
   .vg (.mov .rax (.mem (m .rdi 120))), .vg (.xop (.movq .xmm2 .rax)),
   x .punpcklqdq .xmm0 .xmm2]

/-- H² to H⁸ in rows 6 to 0. -/
def keyPowers : Prog isa := .block <| keyEnter ++
  power .xmm0 .xmm0 6 ++ keep .xmm7 ++ power .xmm7 .xmm0 5 ++ keep .xmm8 ++ power .xmm7 .xmm7 4 ++ keep .xmm9 ++
  power .xmm9 .xmm0 3 ++ power .xmm9 .xmm7 2 ++ power .xmm9 .xmm8 1 ++ power .xmm9 .xmm9 0

/-- RSI and then RDX to the block at RDI, by one store. -/
def storeBlock : Prog isa := .block
  [.vg (.xop (.movq .xmm0 .rsi)), .vg (.xop (.movq .xmm1 .rdx)), x .punpcklqdq .xmm0 .xmm1,
   .vg (.movdquStore (m .rdi 0) .xmm0)]

end Rind.X86_64.GhashClmul
