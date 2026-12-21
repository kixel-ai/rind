-- Copyright (c) 2019, Google Inc.
-- SPDX-License-Identifier: ISC

module
public import RindIsa.X86_64
@[expose] public section

/-! aws-lc's `crypto/fipsmodule/modes/asm/ghash-ssse3-x86_64.pl`. The SysV
entry takes the state at RDI, the sixteen aligned table rows at RSI, the
input at RDX and a nonzero multiple of 16 bytes in RCX. -/

namespace Rind.X86_64.GhashSsse3
open VG VG.X86_64

def m (b : Reg) (d : Int) : MemOp := { base := b, disp := d }

def x (op : XBinOp) (d r : XReg) : Instr := .vg (.xop (.bin op d r))

def reverseName : String := "reverse_bytes"
def maskName : String := "low4_mask"

def reverseBytes : List (BitVec 64) := [0x08090a0b0c0d0e0f, 0x0001020304050607]
def low4Mask : List (BitVec 64) := [0x0f0f0f0f0f0f0f0f, 0x0f0f0f0f0f0f0f0f]

/-- Read a row in order and select both data nibbles in registers. -/
def row : List Instr :=
  [.movdqaLoad .xmm4 (m .rsi 0),
   .lea .rsi (m .rsi 16),
   x .movdqa .xmm6 .xmm2,
   .vg (.xop (.palignr .xmm6 .xmm3 1)),
   x .movdqa .xmm3 .xmm6,
   .vg (.xop (.shift .psrldq .xmm2 1)),
   x .movdqa .xmm5 .xmm4,
   x .pshufb .xmm4 .xmm0,
   x .pshufb .xmm5 .xmm1,
   x .pxor .xmm2 .xmm5,
   x .movdqa .xmm5 .xmm4,
   .vg (.xop (.shift .psllq .xmm5 60)),
   x .movdqa .xmm6 .xmm5,
   .vg (.xop (.shift .pslldq .xmm6 8)),
   x .pxor .xmm3 .xmm6,
   .vg (.xop (.shift .psrldq .xmm5 8)),
   x .pxor .xmm2 .xmm5,
   .vg (.xop (.shift .psrlq .xmm4 4)),
   x .pxor .xmm2 .xmm4,
   .vg (.alu .sub .rax (.imm 1))]

/-- Fold the carried bits into the partial product. -/
def reduce : List Instr :=
  [x .pxor .xmm2 .xmm3,
   .vg (.xop (.shift .psrlq .xmm3 1)),
   x .pxor .xmm2 .xmm3,
   .vg (.xop (.shift .psrlq .xmm3 1)),
   x .pxor .xmm2 .xmm3,
   .vg (.xop (.shift .psrlq .xmm3 5)),
   x .pxor .xmm2 .xmm3,
   x .pxor .xmm3 .xmm3]

/-- Five, five and six rows, reducing after each group. -/
def group (n : BitVec 32) : Prog isa :=
  .seq (.block [.vg (.mov .rax (.imm n))]) <|
  .seq (.loop (.block row) (.vg .ne)) (.block reduce)

/-- Fold a block, rewind the table and advance the input. -/
def block : Prog isa :=
  .seq (.block [.vg (.movdquLoad .xmm1 (m .rdx 0)),
   x .pshufb .xmm1 .xmm10,
   x .pxor .xmm0 .xmm1,
   x .movdqa .xmm1 .xmm11,
   x .pandn .xmm1 .xmm0,
   .vg (.xop (.shift .psrld .xmm1 4)),
   x .pand .xmm0 .xmm11,
   x .pxor .xmm2 .xmm2]) <|
  .seq (group 5) <|
  .seq (group 5) <|
  .seq (group 6) <|
  .block [x .movdqa .xmm0 .xmm2,
   .lea .rsi (m .rsi (-256)),
   .lea .rdx (m .rdx 16),
   .vg (.alu .sub .rcx (.imm 16))]

/-- The wrapper skips this do-while loop on empty input. -/
def prog : Prog isa :=
  .seq (.block [.vg (.movdquLoad .xmm0 (m .rdi 0)),
   .xload .movdqa .xmm10 (.sym ⟨reverseName, 0⟩),
   .xload .movdqa .xmm11 (.sym ⟨maskName, 0⟩),
   .vg (.alu .and .rcx (.imm (-16))),
   x .pshufb .xmm0 .xmm10,
   x .pxor .xmm3 .xmm3]) <|
  .seq (.loop block (.vg .ne)) <|
  .block [x .pshufb .xmm0 .xmm10,
   .vg (.movdquStore (m .rdi 0) .xmm0),
   x .pxor .xmm0 .xmm0,
   x .pxor .xmm1 .xmm1,
   x .pxor .xmm2 .xmm2,
   x .pxor .xmm3 .xmm3,
   x .pxor .xmm4 .xmm4,
   x .pxor .xmm5 .xmm5,
   x .pxor .xmm6 .xmm6]

end Rind.X86_64.GhashSsse3
