-- Copyright 2005-2016 The OpenSSL Project Authors. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0

module
public import RindIsa.X86_64.Mul4x
@[expose] public section

/-! aws-lc's scalar Montgomery product, from `crypto/fipsmodule/bn/asm/x86_64-mont.pl`.
Each pass adds `a * b[i] + q * n` to the accumulator and shifts out its
zero low word. Both inner loops start with a multiply and only visit the
aligned loop head when there is a preceding word to store. -/

namespace Rind.X86_64.MontNohw
open VG VG.X86_64 Mul4x

/-- Reserve the accumulator and saved stack pointer, probing each page. -/
def head : Prog isa :=
  .seq (.block (montPrologue 16)) (.ite .a (.loop (.block (.align 16 :: walk)) .a) (.block []))

/-- Save the entry stack pointer above the accumulator. -/
def spill : List Instr :=
  [.vg (.store (mx .rsp .r9 8 8) .rax)]

/-- Load the inverse and compute the first low word and carries. -/
def start : List Instr :=
  [.vg (.mov .r12 (.reg .rdx)),
   .vg (.mov .r8 (.mem (m .r8 0))),
   .vg (.mov .rbx (.mem (m .r12 0))),
   .vg (.mov .rax (.mem (m .rsi 0))),
   .vg (.alu .xor .r14 (.reg .r14)),
   .vg (.alu .xor .r15 (.reg .r15)),
   .vg (.mov .rbp (.reg .r8)),
   .vg (.mul .rbx),
   .vg (.mov .r10 (.reg .rax)),
   .vg (.mov .rax (.mem (m .rcx 0))),
   .vg (.imul .rbp .r10),
   .vg (.mov .r11 (.reg .rdx)),
   .vg (.mul .rbp),
   .vg (.alu .add .r10 (.reg .rax)),
   .vg (.mov .rax (.mem (m .rsi 8))),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.mov .r13 (.reg .rdx)),
   .lea .r15 (m .r15 1)]

/-- Finish and store the preceding word of the first pass. -/
def firstHead : List Instr :=
  [.align 16,
   .vg (.alu .add .r13 (.reg .rax)),
   .vg (.mov .rax (.mem (mx .rsi .r15 8 0))),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.alu .add .r13 (.reg .r11)),
   .vg (.mov .r11 (.reg .r10)),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.store (mx .rsp .r15 8 (-16)) .r13),
   .vg (.mov .r13 (.reg .rdx))]

/-- Multiply the next limbs by b[0] and q. -/
def firstEnter : List Instr :=
  [.vg (.mul .rbx),
   .vg (.alu .add .r11 (.reg .rax)),
   .vg (.mov .rax (.mem (mx .rcx .r15 8 0))),
   .vg (.alu .adc .rdx (.imm 0)),
   .lea .r15 (m .r15 1),
   .vg (.mov .r10 (.reg .rdx)),
   .vg (.mul .rbp),
   .vg (.alu .cmp .r15 (.reg .r9))]

/-- Store the last word and both carry words, then advance to b[1]. -/
def firstEnd : List Instr :=
  [.vg (.alu .add .r13 (.reg .rax)),
   .vg (.mov .rax (.mem (m .rsi 0))),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.alu .add .r13 (.reg .r11)),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.store (mx .rsp .r15 8 (-16)) .r13),
   .vg (.mov .r13 (.reg .rdx)),
   .vg (.mov .r11 (.reg .r10)),
   .vg (.alu .xor .rdx (.reg .rdx)),
   .vg (.alu .add .r13 (.reg .r11)),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.store (mx .rsp .r9 8 (-8)) .r13),
   .vg (.store (mx .rsp .r9 8 0) .rdx),
   .lea .r14 (m .r14 1),
   .jmpAlign 16]

/-- Add the low accumulator word and compute the next q. -/
def outerStart : List Instr :=
  [.vg (.mov .rbx (.mem (mx .r12 .r14 8 0))),
   .vg (.alu .xor .r15 (.reg .r15)),
   .vg (.mov .rbp (.reg .r8)),
   .vg (.mov .r10 (.mem (m .rsp 0))),
   .vg (.mul .rbx),
   .vg (.alu .add .r10 (.reg .rax)),
   .vg (.mov .rax (.mem (m .rcx 0))),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.imul .rbp .r10),
   .vg (.mov .r11 (.reg .rdx)),
   .vg (.mul .rbp),
   .vg (.alu .add .r10 (.reg .rax)),
   .vg (.mov .rax (.mem (m .rsi 8))),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.mov .r10 (.mem (m .rsp 8))),
   .vg (.mov .r13 (.reg .rdx)),
   .lea .r15 (m .r15 1)]

/-- Store the preceding result and load the next accumulator word. -/
def innerHead : List Instr :=
  [.align 16,
   .vg (.alu .add .r13 (.reg .rax)),
   .vg (.mov .rax (.mem (mx .rsi .r15 8 0))),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.alu .add .r13 (.reg .r10)),
   .vg (.mov .r10 (.mem (mx .rsp .r15 8 0))),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.store (mx .rsp .r15 8 (-16)) .r13),
   .vg (.mov .r13 (.reg .rdx))]

/-- Multiply by b[i] and q and add the accumulator word. -/
def innerEnter : List Instr :=
  [.vg (.mul .rbx),
   .vg (.alu .add .r11 (.reg .rax)),
   .vg (.mov .rax (.mem (mx .rcx .r15 8 0))),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.alu .add .r10 (.reg .r11)),
   .vg (.mov .r11 (.reg .rdx)),
   .vg (.alu .adc .r11 (.imm 0)),
   .lea .r15 (m .r15 1),
   .vg (.mul .rbp),
   .vg (.alu .cmp .r15 (.reg .r9))]

/-- Add the top accumulator word to the carries and advance i. -/
def outerEnd : List Instr :=
  [.vg (.alu .add .r13 (.reg .rax)),
   .vg (.mov .rax (.mem (m .rsi 0))),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.alu .add .r13 (.reg .r10)),
   .vg (.mov .r10 (.mem (mx .rsp .r15 8 0))),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.store (mx .rsp .r15 8 (-16)) .r13),
   .vg (.mov .r13 (.reg .rdx)),
   .vg (.alu .xor .rdx (.reg .rdx)),
   .vg (.alu .add .r13 (.reg .r11)),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.alu .add .r13 (.reg .r10)),
   .vg (.alu .adc .rdx (.imm 0)),
   .vg (.store (mx .rsp .r9 8 (-8)) .r13),
   .vg (.store (mx .rsp .r9 8 0) .rdx),
   .lea .r14 (m .r14 1),
   .vg (.alu .cmp .r14 (.reg .r9))]

/-- Clear the borrow and load the first word. -/
def subtractStart : List Instr :=
  [.vg (.alu .xor .r14 (.reg .r14)),
   .vg (.mov .rax (.mem (m .rsp 0))),
   .vg (.mov .r15 (.reg .r9))]

/-- Subtract a modulus word, preserving the borrow across dec. -/
def subtract : List Instr :=
  [.align 16,
   .vg (.alu .sbb .rax (.mem (mx .rcx .r14 8 0))),
   .vg (.store (mx .rdi .r14 8 0) .rax),
   .vg (.mov .rax (.mem (mx .rsp .r14 8 8))),
   .lea .r14 (m .r14 1),
   .dec .r15]

/-- Form complementary selection masks from the high word and borrow. -/
def masks : List Instr :=
  [.vg (.alu .sbb .rax (.imm 0)),
   .vg (.mov .rbx (.imm (-1))),
   .vg (.alu .xor .rbx (.reg .rax)),
   .vg (.alu .xor .r14 (.reg .r14)),
   .vg (.mov .r15 (.reg .r9))]

/-- Select one result word and overwrite the consumed scratch word with k. -/
def selectWord : List Instr :=
  [.vg (.mov .rcx (.mem (mx .rdi .r14 8 0))),
   .vg (.mov .rdx (.mem (mx .rsp .r14 8 0))),
   .vg (.alu .and .rcx (.reg .rbx)),
   .vg (.alu .and .rdx (.reg .rax)),
   .vg (.store (mx .rsp .r14 8 0) .r9),
   .vg (.alu .or .rdx (.reg .rcx)),
   .vg (.store (mx .rdi .r14 8 0) .rdx),
   .lea .r14 (m .r14 1),
   .vg (.alu .sub .r15 (.imm 1))]

/-- The first conditional branch tests the same flags as every back edge. -/
def midLoop (before enter : List Instr) : Prog isa :=
  .seq (.block enter) (.ite (.vg .ne) (.loop (.seq (.block before) (.block enter)) (.vg .ne)) (.block []))

-- An enclosing branch targets the jump, before the shared block's padding.
example : entry (midLoop [.dec .rdx] [.align 16, .dec .rax]) 14 = 0 := by decide +kernel

-- Neither the entry nor its branch condition can differ between visits.
example : layout (.seq (.block [.dec .rax]) (.ite (.vg .ne)
    (.loop (.seq (.block [.dec .rdx]) (.block [.dec .rcx])) (.vg .ne)) (.block []))) 0 = none := by decide +kernel
example : layout (.seq (.block [.dec .rax]) (.ite (.vg .ne)
    (.loop (.seq (.block [.dec .rdx]) (.block [.dec .rax])) (.vg .e)) (.block []))) 0 = none := by decide +kernel

/-- A pass after the first, including the test for the next pass. -/
def outer : Prog isa :=
  .seq (.block outerStart) (.seq (midLoop innerHead innerEnter) (.block outerEnd))

/-- The complete body of `bn_mul_mont_nohw`, before its `rep ret`. -/
def prog : Prog isa :=
  .seq head <|
  .seq (.block spill) <|
  .seq (.block start) <|
  .seq (.seq (midLoop firstHead firstEnter) (.block firstEnd)) <|
  .seq (.loop outer (.vg .b)) <|
  .seq (.block subtractStart) <|
  .seq (.loop (.block subtract) (.vg .ne)) <|
  .seq (.block masks) <|
  .seq (.loop (.block selectWord) (.vg .ne)) <|
  .block epilogue

end Rind.X86_64.MontNohw
