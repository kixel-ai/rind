-- Copyright 2013-2016 The OpenSSL Project Authors. All Rights Reserved.
-- Copyright (c) 2012, Intel Corporation. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0

module
public import RindIsa.X86_64
@[expose] public section

/-!
# aws-lc's `rsaz_1024_red2norm_avx2`

rind's naked function `low::x86_64::rsaz::rsaz_1024_red2norm_avx2`, aws-lc's
(`crypto/fipsmodule/bn/asm/rsaz-avx2.pl`), in rind's model of x86_64:
`rsaz_1024_red2norm_avx2(norm = rdi, red = rsi)`. It sums RSAZ's 36 29-bit
limbs of `red`, limb `k` shifted `29 k` bits, into `norm`'s 16 words: each
word adds its limbs' pieces to the part of the limb below it that spilled
over, in `rax`, keeping its last addition's carry with the part of its top
limb that spills into the next (`adc`), which it leaves in `rax`.

`admin/prove lean` checks that `function prog repRet` is the function's bytes
as rind's Linux release build emits it, from aws-lc's text, which `body`
follows line for line.
-/

namespace Rind.X86_64.RsazRed2Norm

open VG VG.X86_64

/-- `[b + d]` -/
def m (b : Reg) (d : Int) : MemOp := { base := b, disp := d }

/-- Word 0: limbs 0, 1, 2. -/
def w0 : List Instr :=
  [.vg (.alu .sub .rsi (.imm (-128))),
   .vg (.alu .xor .rax (.reg .rax)),
   .vg (.mov .r8 (.mem (m .rsi (-128)))),
   .vg (.mov .r9 (.mem (m .rsi (-120)))),
   .vg (.mov .r10 (.mem (m .rsi (-112)))),
   .shift0 .shl .r8,
   .vg (.shift .shl .r9 29),
   .vg (.mov .r11 (.reg .r10)),
   .vg (.shift .shl .r10 58),
   .vg (.shift .shr .r11 6),
   .vg (.alu .add .rax (.reg .r8)),
   .vg (.alu .add .rax (.reg .r9)),
   .vg (.alu .add .rax (.reg .r10)),
   .vg (.alu .adc .r11 (.imm 0)),
   .vg (.store (m .rdi 0) .rax),
   .vg (.mov .rax (.reg .r11))]

/-- Word 1: limbs 3, 4. -/
def w1 : List Instr :=
  [.vg (.mov .r8 (.mem (m .rsi (-104)))),
   .vg (.mov .r9 (.mem (m .rsi (-96)))),
   .vg (.shift .shl .r8 23),
   .vg (.mov .r10 (.reg .r9)),
   .vg (.shift .shl .r9 52),
   .vg (.shift .shr .r10 12),
   .vg (.alu .add .rax (.reg .r8)),
   .vg (.alu .add .rax (.reg .r9)),
   .vg (.alu .adc .r10 (.imm 0)),
   .vg (.store (m .rdi 8) .rax),
   .vg (.mov .rax (.reg .r10))]

/-- Word 2: limbs 5, 6. -/
def w2 : List Instr :=
  [.vg (.mov .r11 (.mem (m .rsi (-88)))),
   .vg (.mov .r8 (.mem (m .rsi (-80)))),
   .vg (.shift .shl .r11 17),
   .vg (.mov .r9 (.reg .r8)),
   .vg (.shift .shl .r8 46),
   .vg (.shift .shr .r9 18),
   .vg (.alu .add .rax (.reg .r11)),
   .vg (.alu .add .rax (.reg .r8)),
   .vg (.alu .adc .r9 (.imm 0)),
   .vg (.store (m .rdi 16) .rax),
   .vg (.mov .rax (.reg .r9))]

/-- Word 3: limbs 7, 8. -/
def w3 : List Instr :=
  [.vg (.mov .r10 (.mem (m .rsi (-72)))),
   .vg (.mov .r11 (.mem (m .rsi (-64)))),
   .vg (.shift .shl .r10 11),
   .vg (.mov .r8 (.reg .r11)),
   .vg (.shift .shl .r11 40),
   .vg (.shift .shr .r8 24),
   .vg (.alu .add .rax (.reg .r10)),
   .vg (.alu .add .rax (.reg .r11)),
   .vg (.alu .adc .r8 (.imm 0)),
   .vg (.store (m .rdi 24) .rax),
   .vg (.mov .rax (.reg .r8))]

/-- Word 4: limbs 9, 10, 11. -/
def w4 : List Instr :=
  [.vg (.mov .r9 (.mem (m .rsi (-56)))),
   .vg (.mov .r10 (.mem (m .rsi (-48)))),
   .vg (.mov .r11 (.mem (m .rsi (-40)))),
   .vg (.shift .shl .r9 5),
   .vg (.shift .shl .r10 34),
   .vg (.mov .r8 (.reg .r11)),
   .vg (.shift .shl .r11 63),
   .vg (.shift .shr .r8 1),
   .vg (.alu .add .rax (.reg .r9)),
   .vg (.alu .add .rax (.reg .r10)),
   .vg (.alu .add .rax (.reg .r11)),
   .vg (.alu .adc .r8 (.imm 0)),
   .vg (.store (m .rdi 32) .rax),
   .vg (.mov .rax (.reg .r8))]

/-- Word 5: limbs 12, 13. -/
def w5 : List Instr :=
  [.vg (.mov .r9 (.mem (m .rsi (-32)))),
   .vg (.mov .r10 (.mem (m .rsi (-24)))),
   .vg (.shift .shl .r9 28),
   .vg (.mov .r11 (.reg .r10)),
   .vg (.shift .shl .r10 57),
   .vg (.shift .shr .r11 7),
   .vg (.alu .add .rax (.reg .r9)),
   .vg (.alu .add .rax (.reg .r10)),
   .vg (.alu .adc .r11 (.imm 0)),
   .vg (.store (m .rdi 40) .rax),
   .vg (.mov .rax (.reg .r11))]

/-- Word 6: limbs 14, 15. -/
def w6 : List Instr :=
  [.vg (.mov .r8 (.mem (m .rsi (-16)))),
   .vg (.mov .r9 (.mem (m .rsi (-8)))),
   .vg (.shift .shl .r8 22),
   .vg (.mov .r10 (.reg .r9)),
   .vg (.shift .shl .r9 51),
   .vg (.shift .shr .r10 13),
   .vg (.alu .add .rax (.reg .r8)),
   .vg (.alu .add .rax (.reg .r9)),
   .vg (.alu .adc .r10 (.imm 0)),
   .vg (.store (m .rdi 48) .rax),
   .vg (.mov .rax (.reg .r10))]

/-- Word 7: limbs 16, 17. -/
def w7 : List Instr :=
  [.vg (.mov .r11 (.mem (m .rsi 0))),
   .vg (.mov .r8 (.mem (m .rsi 8))),
   .vg (.shift .shl .r11 16),
   .vg (.mov .r9 (.reg .r8)),
   .vg (.shift .shl .r8 45),
   .vg (.shift .shr .r9 19),
   .vg (.alu .add .rax (.reg .r11)),
   .vg (.alu .add .rax (.reg .r8)),
   .vg (.alu .adc .r9 (.imm 0)),
   .vg (.store (m .rdi 56) .rax),
   .vg (.mov .rax (.reg .r9))]

/-- Word 8: limbs 18, 19. -/
def w8 : List Instr :=
  [.vg (.mov .r10 (.mem (m .rsi 16))),
   .vg (.mov .r11 (.mem (m .rsi 24))),
   .vg (.shift .shl .r10 10),
   .vg (.mov .r8 (.reg .r11)),
   .vg (.shift .shl .r11 39),
   .vg (.shift .shr .r8 25),
   .vg (.alu .add .rax (.reg .r10)),
   .vg (.alu .add .rax (.reg .r11)),
   .vg (.alu .adc .r8 (.imm 0)),
   .vg (.store (m .rdi 64) .rax),
   .vg (.mov .rax (.reg .r8))]

/-- Word 9: limbs 20, 21, 22. -/
def w9 : List Instr :=
  [.vg (.mov .r9 (.mem (m .rsi 32))),
   .vg (.mov .r10 (.mem (m .rsi 40))),
   .vg (.mov .r11 (.mem (m .rsi 48))),
   .vg (.shift .shl .r9 4),
   .vg (.shift .shl .r10 33),
   .vg (.mov .r8 (.reg .r11)),
   .vg (.shift .shl .r11 62),
   .vg (.shift .shr .r8 2),
   .vg (.alu .add .rax (.reg .r9)),
   .vg (.alu .add .rax (.reg .r10)),
   .vg (.alu .add .rax (.reg .r11)),
   .vg (.alu .adc .r8 (.imm 0)),
   .vg (.store (m .rdi 72) .rax),
   .vg (.mov .rax (.reg .r8))]

/-- Word 10: limbs 23, 24. -/
def w10 : List Instr :=
  [.vg (.mov .r9 (.mem (m .rsi 56))),
   .vg (.mov .r10 (.mem (m .rsi 64))),
   .vg (.shift .shl .r9 27),
   .vg (.mov .r11 (.reg .r10)),
   .vg (.shift .shl .r10 56),
   .vg (.shift .shr .r11 8),
   .vg (.alu .add .rax (.reg .r9)),
   .vg (.alu .add .rax (.reg .r10)),
   .vg (.alu .adc .r11 (.imm 0)),
   .vg (.store (m .rdi 80) .rax),
   .vg (.mov .rax (.reg .r11))]

/-- Word 11: limbs 25, 26. -/
def w11 : List Instr :=
  [.vg (.mov .r8 (.mem (m .rsi 72))),
   .vg (.mov .r9 (.mem (m .rsi 80))),
   .vg (.shift .shl .r8 21),
   .vg (.mov .r10 (.reg .r9)),
   .vg (.shift .shl .r9 50),
   .vg (.shift .shr .r10 14),
   .vg (.alu .add .rax (.reg .r8)),
   .vg (.alu .add .rax (.reg .r9)),
   .vg (.alu .adc .r10 (.imm 0)),
   .vg (.store (m .rdi 88) .rax),
   .vg (.mov .rax (.reg .r10))]

/-- Word 12: limbs 27, 28. -/
def w12 : List Instr :=
  [.vg (.mov .r11 (.mem (m .rsi 88))),
   .vg (.mov .r8 (.mem (m .rsi 96))),
   .vg (.shift .shl .r11 15),
   .vg (.mov .r9 (.reg .r8)),
   .vg (.shift .shl .r8 44),
   .vg (.shift .shr .r9 20),
   .vg (.alu .add .rax (.reg .r11)),
   .vg (.alu .add .rax (.reg .r8)),
   .vg (.alu .adc .r9 (.imm 0)),
   .vg (.store (m .rdi 96) .rax),
   .vg (.mov .rax (.reg .r9))]

/-- Word 13: limbs 29, 30. -/
def w13 : List Instr :=
  [.vg (.mov .r10 (.mem (m .rsi 104))),
   .vg (.mov .r11 (.mem (m .rsi 112))),
   .vg (.shift .shl .r10 9),
   .vg (.mov .r8 (.reg .r11)),
   .vg (.shift .shl .r11 38),
   .vg (.shift .shr .r8 26),
   .vg (.alu .add .rax (.reg .r10)),
   .vg (.alu .add .rax (.reg .r11)),
   .vg (.alu .adc .r8 (.imm 0)),
   .vg (.store (m .rdi 104) .rax),
   .vg (.mov .rax (.reg .r8))]

/-- Word 14: limbs 31, 32, 33. -/
def w14 : List Instr :=
  [.vg (.mov .r9 (.mem (m .rsi 120))),
   .vg (.mov .r10 (.mem (m .rsi 128))),
   .vg (.mov .r11 (.mem (m .rsi 136))),
   .vg (.shift .shl .r9 3),
   .vg (.shift .shl .r10 32),
   .vg (.mov .r8 (.reg .r11)),
   .vg (.shift .shl .r11 61),
   .vg (.shift .shr .r8 3),
   .vg (.alu .add .rax (.reg .r9)),
   .vg (.alu .add .rax (.reg .r10)),
   .vg (.alu .add .rax (.reg .r11)),
   .vg (.alu .adc .r8 (.imm 0)),
   .vg (.store (m .rdi 112) .rax),
   .vg (.mov .rax (.reg .r8))]

/-- Word 15: limbs 34, 35. -/
def w15 : List Instr :=
  [.vg (.mov .r9 (.mem (m .rsi 144))),
   .vg (.mov .r10 (.mem (m .rsi 152))),
   .vg (.shift .shl .r9 26),
   .vg (.mov .r11 (.reg .r10)),
   .vg (.shift .shl .r10 55),
   .vg (.shift .shr .r11 9),
   .vg (.alu .add .rax (.reg .r9)),
   .vg (.alu .add .rax (.reg .r10)),
   .vg (.alu .adc .r11 (.imm 0)),
   .vg (.store (m .rdi 120) .rax),
   .vg (.mov .rax (.reg .r11))]

/-- Point `rsi` 128 bytes in, clear `rax`, and store each word of the sum as
its limbs arrive. -/
def body : List Instr :=
  w0 ++ w1 ++ w2 ++ w3 ++ w4 ++ w5 ++ w6 ++ w7 ++ w8 ++ w9 ++ w10 ++ w11 ++ w12 ++ w13 ++ w14 ++ w15

def prog : Prog isa := .block body

end Rind.X86_64.RsazRed2Norm
