-- Copyright 2015-2016 The OpenSSL Project Authors. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0

module
public import RindIsa.AArch64
@[expose] public section

/-! aws-lc's armv8-mont.S. Blocks share one layout, including the jump
into the middle of the zeroing loop and the two entries to mul4x. -/

namespace Rind.AArch64.BnMulMont
open VG

inductive Label
  | start | test4 | save | firstHead | first | firstEnd | outer | inner | innerEnd | subHead | subLoop
  | subEnd | copyLoop | done | sqrTest | sqrHead | sqrZero | sqrZeroStart | sqrInit | sqrOuter | sqrMulHead
  | sqrMul | sqrTestBreak | sqrMulNext | sqrBreak | sqrOuterNext | sqrOuterBreak | sqrShift | sqrRedHead
  | sqrRed | sqrTestPost | sqrTailHead | sqrTail | sqrTestTail | sqrTailNext | sqrTailBreak | sqrSubHead
  | sqrSub | sqrCopyHead | sqrCopy | sqrCopyEnd | sqrPost | sqrDone | mulHead | mulFirst | mulTestPost
  | mulFirstTailHead | mulFirstTail | mulTestProceed | mulFirstNext | mulProceed | mulRed | mulTailHead
  | mulTail | mulTestBreak | mulTailNext | mulBreak | mulNext | mulPost | mulSub | mulCopyHead | mulCopy
  | mulCopyEnd | mulShort | mulDone
  deriving DecidableEq, Repr

/-- Word offsets in the single function, checked by `code`. -/
def Label.pc : Label → Nat
  | .start => 0
  | .test4 => 2
  | .save => 4
  | .firstHead => 9
  | .first => 29
  | .firstEnd => 44
  | .outer => 55
  | .inner => 74
  | .innerEnd => 92
  | .subHead => 108
  | .subLoop => 113
  | .subEnd => 119
  | .copyLoop => 127
  | .done => 134
  | .sqrTest => 144
  | .sqrHead => 146
  | .sqrZero => 164
  | .sqrZeroStart => 169
  | .sqrInit => 175
  | .sqrOuter => 188
  | .sqrMulHead => 314
  | .sqrMul => 334
  | .sqrTestBreak => 372
  | .sqrMulNext => 374
  | .sqrBreak => 396
  | .sqrOuterNext => 404
  | .sqrOuterBreak => 416
  | .sqrShift => 433
  | .sqrRedHead => 470
  | .sqrRed => 505
  | .sqrTestPost => 541
  | .sqrTailHead => 556
  | .sqrTail => 563
  | .sqrTestTail => 601
  | .sqrTailNext => 608
  | .sqrTailBreak => 624
  | .sqrSubHead => 654
  | .sqrSub => 660
  | .sqrCopyHead => 685
  | .sqrCopy => 704
  | .sqrCopyEnd => 723
  | .sqrPost => 732
  | .sqrDone => 764
  | .mulHead => 776
  | .mulFirst => 804
  | .mulTestPost => 846
  | .mulFirstTailHead => 847
  | .mulFirstTail => 854
  | .mulTestProceed => 897
  | .mulFirstNext => 899
  | .mulProceed => 912
  | .mulRed => 928
  | .mulTailHead => 969
  | .mulTail => 984
  | .mulTestBreak => 1027
  | .mulTailNext => 1030
  | .mulBreak => 1044
  | .mulNext => 1061
  | .mulPost => 1068
  | .mulSub => 1074
  | .mulCopyHead => 1089
  | .mulCopy => 1102
  | .mulCopyEnd => 1119
  | .mulShort => 1132
  | .mulDone => 1150

def order : List Label :=
  [ .start, .test4, .save, .firstHead, .first, .firstEnd, .outer, .inner, .innerEnd, .subHead, .subLoop,
    .subEnd, .copyLoop, .done, .sqrTest, .sqrHead, .sqrZero, .sqrZeroStart, .sqrInit, .sqrOuter,
    .sqrMulHead, .sqrMul, .sqrTestBreak, .sqrMulNext, .sqrBreak, .sqrOuterNext, .sqrOuterBreak, .sqrShift,
    .sqrRedHead, .sqrRed, .sqrTestPost, .sqrTailHead, .sqrTail, .sqrTestTail, .sqrTailNext, .sqrTailBreak,
    .sqrSubHead, .sqrSub, .sqrCopyHead, .sqrCopy, .sqrCopyEnd, .sqrPost, .sqrDone, .mulHead, .mulFirst,
    .mulTestPost, .mulFirstTailHead, .mulFirstTail, .mulTestProceed, .mulFirstNext, .mulProceed, .mulRed,
    .mulTailHead, .mulTail, .mulTestBreak, .mulTailNext, .mulBreak, .mulNext, .mulPost, .mulSub,
    .mulCopyHead, .mulCopy, .mulCopyEnd, .mulShort, .mulDone ]

theorem mem_order (l : Label) : l ∈ order := by cases l <;> decide

inductive Exit
  | go (dst : Label)
  | branch (c : Cond) (taken other : Label)
  | ret

def start : List Instr :=
  [.tstLow .x5 2]

def test4 : List Instr :=
  [.tstLow .x5 1]

def save : List Instr :=
  [.saveFp 4, .movFp, .stpFrameAt .x19 .x20 .sp 2, .stpFrameAt .x21 .x22 .sp 4, .stpFrameAt .x23 .x24 .sp 6]

def firstHead : List Instr :=
  [.ldrPost .x9 .x2 8, .subFromSp .x22 .x5 3, .ldpPost .x7 .x8 .x1 16, .vg (.lsl .x .x5 .x5 3),
   .vg (.ldr .x .x4 .x4 0), .andImm .x22 .x22 60 60, .ldpPost .x13 .x14 .x3 16, .vg (.mul .x .x6 .x7 .x9),
   .vg (.subImm .x .x21 .x5 16), .vg (.umulh .x7 .x7 .x9), .vg (.mul .x .x10 .x8 .x9),
   .vg (.umulh .x11 .x8 .x9), .vg (.mul .x .x15 .x6 .x4), .movSp (some .x22), .vg (.umulh .x13 .x13 .x15),
   .vg (.mul .x .x16 .x14 .x15), .cmpImm .x6 1, .vg (.umulh .x17 .x14 .x15), .adcZr .x13 .x13]

def first : List Instr :=
  [.ldrPost .x8 .x1 8, .vg (.adds .x .x6 .x10 .x7), .vg (.subImm .x .x21 .x21 8), .adcZr .x7 .x11,
   .ldrPost .x14 .x3 8, .vg (.adds .x .x12 .x16 .x13), .vg (.mul .x .x10 .x8 .x9), .adcZr .x13 .x17,
   .vg (.umulh .x11 .x8 .x9), .vg (.adds .x .x12 .x12 .x6), .vg (.mul .x .x16 .x14 .x15), .adcZr .x13 .x13,
   .vg (.umulh .x17 .x14 .x15), .strPost .x12 .x22 8]

def firstEnd : List Instr :=
  [.vg (.adds .x .x6 .x10 .x7), .vg (.sub .x .x1 .x1 .x5), .adcZr .x7 .x11, .vg (.adds .x .x12 .x16 .x13),
   .vg (.sub .x .x3 .x3 .x5), .adcZr .x13 .x17, .vg (.adds .x .x12 .x12 .x6), .vg (.subImm .x .x20 .x5 8),
   .vg (.adcs .x .x13 .x13 .x7), .adcZero .x19, .vg (.stp .x12 .x13 .x22 0)]

def outer : List Instr :=
  [.ldrPost .x9 .x2 8, .ldpPost .x7 .x8 .x1 16, .ldrFrame .x .x23 .sp 0, .vg (.addSp .x22 8),
   .vg (.mul .x .x6 .x7 .x9), .vg (.subImm .x .x21 .x5 16), .vg (.umulh .x7 .x7 .x9),
   .ldpPost .x13 .x14 .x3 16, .vg (.mul .x .x10 .x8 .x9), .vg (.adds .x .x6 .x6 .x23),
   .vg (.umulh .x11 .x8 .x9), .adcZr .x7 .x7, .vg (.mul .x .x15 .x6 .x4), .vg (.subImm .x .x20 .x20 8),
   .vg (.umulh .x13 .x13 .x15), .vg (.mul .x .x16 .x14 .x15), .cmpImm .x6 1, .vg (.umulh .x17 .x14 .x15)]

def inner : List Instr :=
  [.ldrPost .x8 .x1 8, .adcZr .x13 .x13, .ldrPost .x23 .x22 8, .vg (.adds .x .x6 .x10 .x7),
   .vg (.subImm .x .x21 .x21 8), .adcZr .x7 .x11, .vg (.adds .x .x12 .x16 .x13), .ldrPost .x14 .x3 8,
   .adcZr .x13 .x17, .vg (.mul .x .x10 .x8 .x9), .vg (.adds .x .x6 .x6 .x23), .vg (.umulh .x11 .x8 .x9),
   .adcZr .x7 .x7, .vg (.mul .x .x16 .x14 .x15), .vg (.adds .x .x12 .x12 .x6), .vg (.umulh .x17 .x14 .x15),
   .stur (some .x12) .x22 16]

def innerEnd : List Instr :=
  [.ldrPost .x23 .x22 8, .adcZr .x13 .x13, .vg (.adds .x .x6 .x10 .x7), .vg (.sub .x .x1 .x1 .x5),
   .adcZr .x7 .x11, .vg (.adds .x .x12 .x16 .x13), .vg (.sub .x .x3 .x3 .x5), .vg (.adcs .x .x13 .x17 .x19),
   .adcZero .x19, .vg (.adds .x .x6 .x6 .x23), .adcZr .x7 .x7, .vg (.adds .x .x12 .x12 .x6),
   .vg (.adcs .x .x13 .x13 .x7), .adcZr .x19 .x19, .stpBack .x12 .x13 .x22 2]

def subHead : List Instr :=
  [.ldrFrame .x .x23 .sp 0, .vg (.addSp .x22 8), .ldrPost .x14 .x3 8, .subsImm .x21 .x5 8, .movReg .x1 .x0]

def subLoop : List Instr :=
  [.vg (.sbcs .x .x8 .x23 .x14), .ldrPost .x23 .x22 8, .vg (.subImm .x .x21 .x21 8), .ldrPost .x14 .x3 8,
   .strPost .x8 .x1 8]

def subEnd : List Instr :=
  [.vg (.sbcs .x .x8 .x23 .x14), .sbcsZr .x19 .x19, .strPost .x8 .x1 8, .ldrFrame .x .x23 .sp 0,
   .vg (.addSp .x22 8), .ldrPost .x8 .x0 8, .vg (.subImm .x .x5 .x5 8), .nop]

def copyLoop : List Instr :=
  [.vg (.subImm .x .x5 .x5 8), .vg (.cselc .x .x14 .x23 .x8 .lo), .ldrPost .x23 .x22 8, .ldrPost .x8 .x0 8,
   .stur none .x22 16, .stur (some .x14) .x0 16]

def done : List Instr :=
  [.vg (.cselc .x .x14 .x23 .x8 .lo), .stur none .x22 8, .stur (some .x14) .x0 8, .ldpFrame .x19 .x20 .fp 2,
   .movSp none, .ldpFrame .x21 .x22 .fp 4, .vg (.movz .x .x0 1 0), .ldpFrame .x23 .x24 .fp 6, .loadFp 4]

def sqrTest : List Instr :=
  [.cmpReg .x1 .x2]

def sqrHead : List Instr :=
  [.saveFp 8, .movFp, .stpFrameAt .x19 .x20 .sp 2, .stpFrameAt .x21 .x22 .sp 4, .stpFrameAt .x23 .x24 .sp 6,
   .stpFrameAt .x25 .x26 .sp 8, .stpFrameAt .x27 .x28 .sp 10, .stpFrameAt .x0 .x3 .sp 12,
   .vg (.ldp .x6 .x7 .x1 0), .vg (.ldp .x8 .x9 .x1 16), .vg (.ldp .x10 .x11 .x1 32),
   .vg (.ldp .x12 .x13 .x1 48), .subFromSp .x2 .x5 4, .vg (.lsl .x .x5 .x5 3), .vg (.ldr .x .x4 .x4 0),
   .movSp (some .x2), .vg (.subImm .x .x27 .x5 64)]

def sqrZero : List Instr :=
  [.vg (.subImm .x .x27 .x27 64), .stpZeros (.reg .x2) 0, .stpZeros (.reg .x2) 2, .stpZeros (.reg .x2) 4,
   .stpZeros (.reg .x2) 6]

def sqrZeroStart : List Instr :=
  [.stpZeros (.reg .x2) 8, .stpZeros (.reg .x2) 10, .stpZeros (.reg .x2) 12, .stpZeros (.reg .x2) 14,
   .vg (.addImm .x .x2 .x2 128)]

def sqrInit : List Instr :=
  [.vg (.add .x .x3 .x1 .x5), .vg (.addImm .x .x1 .x1 64), .movZero .x19, .movZero .x20, .movZero .x21,
   .movZero .x22, .movZero .x23, .movZero .x24, .movZero .x25, .movZero .x26, .vg (.addSp .x2 0),
   .strFrame .x .x4 .fp 14, .nop]

def sqrOuter : List Instr :=
  [.vg (.mul .x .x14 .x7 .x6), .vg (.mul .x .x15 .x8 .x6), .vg (.mul .x .x16 .x9 .x6),
   .vg (.mul .x .x17 .x10 .x6), .vg (.adds .x .x20 .x20 .x14), .vg (.mul .x .x14 .x11 .x6),
   .vg (.adcs .x .x21 .x21 .x15), .vg (.mul .x .x15 .x12 .x6), .vg (.adcs .x .x22 .x22 .x16),
   .vg (.mul .x .x16 .x13 .x6), .vg (.adcs .x .x23 .x23 .x17), .vg (.umulh .x17 .x7 .x6),
   .vg (.adcs .x .x24 .x24 .x14), .vg (.umulh .x14 .x8 .x6), .vg (.adcs .x .x25 .x25 .x15),
   .vg (.umulh .x15 .x9 .x6), .vg (.adcs .x .x26 .x26 .x16), .vg (.umulh .x16 .x10 .x6),
   .stpPost .x19 .x20 .x2 2, .adcZero .x19, .vg (.adds .x .x21 .x21 .x17), .vg (.umulh .x17 .x11 .x6),
   .vg (.adcs .x .x22 .x22 .x14), .vg (.umulh .x14 .x12 .x6), .vg (.adcs .x .x23 .x23 .x15),
   .vg (.umulh .x15 .x13 .x6), .vg (.adcs .x .x24 .x24 .x16), .vg (.mul .x .x16 .x8 .x7),
   .vg (.adcs .x .x25 .x25 .x17), .vg (.mul .x .x17 .x9 .x7), .vg (.adcs .x .x26 .x26 .x14),
   .vg (.mul .x .x14 .x10 .x7), .vg (.adc .x .x19 .x19 .x15), .vg (.mul .x .x15 .x11 .x7),
   .vg (.adds .x .x22 .x22 .x16), .vg (.mul .x .x16 .x12 .x7), .vg (.adcs .x .x23 .x23 .x17),
   .vg (.mul .x .x17 .x13 .x7), .vg (.adcs .x .x24 .x24 .x14), .vg (.umulh .x14 .x8 .x7),
   .vg (.adcs .x .x25 .x25 .x15), .vg (.umulh .x15 .x9 .x7), .vg (.adcs .x .x26 .x26 .x16),
   .vg (.umulh .x16 .x10 .x7), .vg (.adcs .x .x19 .x19 .x17), .vg (.umulh .x17 .x11 .x7),
   .stpPost .x21 .x22 .x2 2, .adcZero .x20, .vg (.adds .x .x23 .x23 .x14), .vg (.umulh .x14 .x12 .x7),
   .vg (.adcs .x .x24 .x24 .x15), .vg (.umulh .x15 .x13 .x7), .vg (.adcs .x .x25 .x25 .x16),
   .vg (.mul .x .x16 .x9 .x8), .vg (.adcs .x .x26 .x26 .x17), .vg (.mul .x .x17 .x10 .x8),
   .vg (.adcs .x .x19 .x19 .x14), .vg (.mul .x .x14 .x11 .x8), .vg (.adc .x .x20 .x20 .x15),
   .vg (.mul .x .x15 .x12 .x8), .vg (.adds .x .x24 .x24 .x16), .vg (.mul .x .x16 .x13 .x8),
   .vg (.adcs .x .x25 .x25 .x17), .vg (.umulh .x17 .x9 .x8), .vg (.adcs .x .x26 .x26 .x14),
   .vg (.umulh .x14 .x10 .x8), .vg (.adcs .x .x19 .x19 .x15), .vg (.umulh .x15 .x11 .x8),
   .vg (.adcs .x .x20 .x20 .x16), .vg (.umulh .x16 .x12 .x8), .stpPost .x23 .x24 .x2 2, .adcZero .x21,
   .vg (.adds .x .x25 .x25 .x17), .vg (.umulh .x17 .x13 .x8), .vg (.adcs .x .x26 .x26 .x14),
   .vg (.mul .x .x14 .x10 .x9), .vg (.adcs .x .x19 .x19 .x15), .vg (.mul .x .x15 .x11 .x9),
   .vg (.adcs .x .x20 .x20 .x16), .vg (.mul .x .x16 .x12 .x9), .vg (.adc .x .x21 .x21 .x17),
   .vg (.mul .x .x17 .x13 .x9), .vg (.adds .x .x26 .x26 .x14), .vg (.umulh .x14 .x10 .x9),
   .vg (.adcs .x .x19 .x19 .x15), .vg (.umulh .x15 .x11 .x9), .vg (.adcs .x .x20 .x20 .x16),
   .vg (.umulh .x16 .x12 .x9), .vg (.adcs .x .x21 .x21 .x17), .vg (.umulh .x17 .x13 .x9),
   .stpPost .x25 .x26 .x2 2, .adcZero .x22, .vg (.adds .x .x19 .x19 .x14), .vg (.mul .x .x14 .x11 .x10),
   .vg (.adcs .x .x20 .x20 .x15), .vg (.mul .x .x15 .x12 .x10), .vg (.adcs .x .x21 .x21 .x16),
   .vg (.mul .x .x16 .x13 .x10), .vg (.adc .x .x22 .x22 .x17), .vg (.umulh .x17 .x11 .x10),
   .vg (.adds .x .x20 .x20 .x14), .vg (.umulh .x14 .x12 .x10), .vg (.adcs .x .x21 .x21 .x15),
   .vg (.umulh .x15 .x13 .x10), .vg (.adcs .x .x22 .x22 .x16), .vg (.mul .x .x16 .x12 .x11), .adcZero .x23,
   .vg (.adds .x .x21 .x21 .x17), .vg (.mul .x .x17 .x13 .x11), .vg (.adcs .x .x22 .x22 .x14),
   .vg (.umulh .x14 .x12 .x11), .vg (.adc .x .x23 .x23 .x15), .vg (.umulh .x15 .x13 .x11),
   .vg (.adds .x .x22 .x22 .x16), .vg (.mul .x .x16 .x13 .x12), .vg (.adcs .x .x23 .x23 .x17),
   .vg (.umulh .x17 .x13 .x12), .adcZero .x24, .vg (.adds .x .x23 .x23 .x14), .vg (.sub .x .x27 .x3 .x1),
   .vg (.adc .x .x24 .x24 .x15), .vg (.adds .x .x24 .x24 .x16), .vg (.sub .x .x14 .x3 .x5), .adcZero .x25,
   .vg (.add .x .x25 .x25 .x17)]

def sqrMulHead : List Instr :=
  [.movReg .x4 .x6, .vg (.ldp .x6 .x7 .x2 0), .vg (.ldp .x8 .x9 .x2 16), .vg (.ldp .x10 .x11 .x2 32),
   .vg (.ldp .x12 .x13 .x2 48), .vg (.adds .x .x19 .x19 .x6), .vg (.adcs .x .x20 .x20 .x7),
   .vg (.ldp .x6 .x7 .x1 0), .vg (.adcs .x .x21 .x21 .x8), .vg (.adcs .x .x22 .x22 .x9),
   .vg (.ldp .x8 .x9 .x1 16), .vg (.adcs .x .x23 .x23 .x10), .vg (.adcs .x .x24 .x24 .x11),
   .vg (.ldp .x10 .x11 .x1 32), .vg (.adcs .x .x25 .x25 .x12), .movReg .x0 .x1, .adcsZeroLeft .x26 .x13,
   .vg (.ldp .x12 .x13 .x1 48), .vg (.addImm .x .x1 .x1 64), .movn .x27 63]

def sqrMul : List Instr :=
  [.vg (.mul .x .x14 .x6 .x4), .adcZero .x28, .vg (.mul .x .x15 .x7 .x4), .vg (.addImm .x .x27 .x27 8),
   .vg (.mul .x .x16 .x8 .x4), .vg (.mul .x .x17 .x9 .x4), .vg (.adds .x .x19 .x19 .x14),
   .vg (.mul .x .x14 .x10 .x4), .vg (.adcs .x .x20 .x20 .x15), .vg (.mul .x .x15 .x11 .x4),
   .vg (.adcs .x .x21 .x21 .x16), .vg (.mul .x .x16 .x12 .x4), .vg (.adcs .x .x22 .x22 .x17),
   .vg (.mul .x .x17 .x13 .x4), .vg (.adcs .x .x23 .x23 .x14), .vg (.umulh .x14 .x6 .x4),
   .vg (.adcs .x .x24 .x24 .x15), .vg (.umulh .x15 .x7 .x4), .vg (.adcs .x .x25 .x25 .x16),
   .vg (.umulh .x16 .x8 .x4), .vg (.adcs .x .x26 .x26 .x17), .vg (.umulh .x17 .x9 .x4), .adcZr .x28 .x28,
   .strPost .x19 .x2 8, .vg (.adds .x .x19 .x20 .x14), .vg (.umulh .x14 .x10 .x4),
   .vg (.adcs .x .x20 .x21 .x15), .vg (.umulh .x15 .x11 .x4), .vg (.adcs .x .x21 .x22 .x16),
   .vg (.umulh .x16 .x12 .x4), .vg (.adcs .x .x22 .x23 .x17), .vg (.umulh .x17 .x13 .x4),
   .ldrReg .x4 (.reg .x0) .x27, .vg (.adcs .x .x23 .x24 .x14), .vg (.adcs .x .x24 .x25 .x15),
   .vg (.adcs .x .x25 .x26 .x16), .vg (.adcs .x .x26 .x28 .x17)]

def sqrTestBreak : List Instr :=
  [.cmpReg .x1 .x3]

def sqrMulNext : List Instr :=
  [.vg (.ldp .x6 .x7 .x2 0), .vg (.ldp .x8 .x9 .x2 16), .vg (.ldp .x10 .x11 .x2 32),
   .vg (.ldp .x12 .x13 .x2 48), .vg (.adds .x .x19 .x19 .x6), .ldur .x4 .x0 64,
   .vg (.adcs .x .x20 .x20 .x7), .vg (.ldp .x6 .x7 .x1 0), .vg (.adcs .x .x21 .x21 .x8),
   .vg (.adcs .x .x22 .x22 .x9), .vg (.ldp .x8 .x9 .x1 16), .vg (.adcs .x .x23 .x23 .x10),
   .vg (.adcs .x .x24 .x24 .x11), .vg (.ldp .x10 .x11 .x1 32), .vg (.adcs .x .x25 .x25 .x12), .movn .x27 63,
   .vg (.adcs .x .x26 .x26 .x13), .vg (.ldp .x12 .x13 .x1 48), .vg (.addImm .x .x1 .x1 64)]

def sqrBreak : List Instr :=
  [.vg (.ldp .x6 .x7 .x0 0), .vg (.addImm .x .x1 .x0 64), .vg (.ldp .x8 .x9 .x0 16),
   .vg (.sub .x .x14 .x3 .x1), .vg (.ldp .x10 .x11 .x0 32), .vg (.sub .x .x15 .x2 .x14),
   .vg (.ldp .x12 .x13 .x0 48)]

def sqrOuterNext : List Instr :=
  [.vg (.stp .x19 .x20 .x2 0), .vg (.ldp .x19 .x20 .x15 0), .vg (.stp .x21 .x22 .x2 16),
   .vg (.ldp .x21 .x22 .x15 16), .vg (.stp .x23 .x24 .x2 32), .vg (.ldp .x23 .x24 .x15 32),
   .vg (.stp .x25 .x26 .x2 48), .movReg .x2 .x15, .vg (.ldp .x25 .x26 .x15 48)]

def sqrOuterBreak : List Instr :=
  [.vg (.ldp .x7 .x9 .x14 0), .ldpFrame .x15 .x16 .sp 1, .vg (.ldp .x11 .x13 .x14 16),
   .vg (.addImm .x .x1 .x14 32), .ldpFrame .x17 .x14 .sp 3, .vg (.stp .x19 .x20 .x2 0),
   .vg (.mul .x .x19 .x7 .x7), .vg (.stp .x21 .x22 .x2 16), .vg (.umulh .x7 .x7 .x7),
   .vg (.stp .x23 .x24 .x2 32), .vg (.mul .x .x8 .x9 .x9), .vg (.stp .x25 .x26 .x2 48), .vg (.addSp .x2 0),
   .vg (.umulh .x9 .x9 .x9), .addsLsl .x20 .x7 .x15 1, .vg (.extr .x .x15 .x16 .x15 63),
   .vg (.subImm .x .x27 .x5 32)]

def sqrShift : List Instr :=
  [.vg (.adcs .x .x21 .x8 .x15), .vg (.extr .x .x16 .x17 .x16 63), .vg (.subImm .x .x27 .x27 32),
   .vg (.adcs .x .x22 .x9 .x16), .vg (.ldp .x15 .x16 .x2 40), .vg (.mul .x .x10 .x11 .x11),
   .ldpPost .x7 .x9 .x1 16, .vg (.umulh .x11 .x11 .x11), .vg (.mul .x .x12 .x13 .x13),
   .vg (.umulh .x13 .x13 .x13), .vg (.extr .x .x17 .x14 .x17 63), .vg (.stp .x19 .x20 .x2 0),
   .vg (.adcs .x .x23 .x10 .x17), .vg (.extr .x .x14 .x15 .x14 63), .vg (.stp .x21 .x22 .x2 16),
   .vg (.adcs .x .x24 .x11 .x14), .vg (.ldp .x17 .x14 .x2 56), .vg (.extr .x .x15 .x16 .x15 63),
   .vg (.adcs .x .x25 .x12 .x15), .vg (.extr .x .x16 .x17 .x16 63), .vg (.adcs .x .x26 .x13 .x16),
   .vg (.ldp .x15 .x16 .x2 72), .vg (.mul .x .x6 .x7 .x7), .ldpPost .x11 .x13 .x1 16,
   .vg (.umulh .x7 .x7 .x7), .vg (.mul .x .x8 .x9 .x9), .vg (.umulh .x9 .x9 .x9),
   .vg (.stp .x23 .x24 .x2 32), .vg (.extr .x .x17 .x14 .x17 63), .vg (.stp .x25 .x26 .x2 48),
   .vg (.addImm .x .x2 .x2 64), .vg (.adcs .x .x19 .x6 .x17), .vg (.extr .x .x14 .x15 .x14 63),
   .vg (.adcs .x .x20 .x7 .x14), .vg (.ldp .x17 .x14 .x2 24), .vg (.extr .x .x15 .x16 .x15 63)]

def sqrRedHead : List Instr :=
  [.ldpFrame .x1 .x4 .fp 13, .vg (.adcs .x .x21 .x8 .x15), .vg (.extr .x .x16 .x17 .x16 63),
   .vg (.adcs .x .x22 .x9 .x16), .vg (.ldp .x15 .x16 .x2 40), .vg (.mul .x .x10 .x11 .x11),
   .vg (.umulh .x11 .x11 .x11), .vg (.stp .x19 .x20 .x2 0), .vg (.mul .x .x12 .x13 .x13),
   .vg (.umulh .x13 .x13 .x13), .vg (.stp .x21 .x22 .x2 16), .vg (.extr .x .x17 .x14 .x17 63),
   .vg (.adcs .x .x23 .x10 .x17), .vg (.extr .x .x14 .x15 .x14 63), .ldpFrame .x19 .x20 .sp 0,
   .vg (.adcs .x .x24 .x11 .x14), .vg (.extr .x .x15 .x16 .x15 63), .vg (.ldp .x6 .x7 .x1 0),
   .vg (.adcs .x .x25 .x12 .x15), .extrZeroLeft .x16 .x16 63, .vg (.ldp .x8 .x9 .x1 16),
   .vg (.adc .x .x26 .x13 .x16), .vg (.ldp .x10 .x11 .x1 32), .vg (.mul .x .x28 .x4 .x19),
   .vg (.ldp .x12 .x13 .x1 48), .vg (.add .x .x3 .x1 .x5), .ldpFrame .x21 .x22 .sp 2,
   .vg (.stp .x23 .x24 .x2 32), .ldpFrame .x23 .x24 .sp 4, .vg (.stp .x25 .x26 .x2 48),
   .ldpFrame .x25 .x26 .sp 6, .vg (.addImm .x .x1 .x1 64), .movZero .x30, .vg (.addSp .x2 0),
   .vg (.movz .x .x27 8 0)]

def sqrRed : List Instr :=
  [.vg (.mul .x .x15 .x7 .x28), .vg (.subImm .x .x27 .x27 1), .vg (.mul .x .x16 .x8 .x28),
   .strPost .x28 .x2 8, .vg (.mul .x .x17 .x9 .x28), .cmpImm .x19 1, .vg (.mul .x .x14 .x10 .x28),
   .vg (.adcs .x .x19 .x20 .x15), .vg (.mul .x .x15 .x11 .x28), .vg (.adcs .x .x20 .x21 .x16),
   .vg (.mul .x .x16 .x12 .x28), .vg (.adcs .x .x21 .x22 .x17), .vg (.mul .x .x17 .x13 .x28),
   .vg (.adcs .x .x22 .x23 .x14), .vg (.umulh .x14 .x6 .x28), .vg (.adcs .x .x23 .x24 .x15),
   .vg (.umulh .x15 .x7 .x28), .vg (.adcs .x .x24 .x25 .x16), .vg (.umulh .x16 .x8 .x28),
   .vg (.adcs .x .x25 .x26 .x17), .vg (.umulh .x17 .x9 .x28), .adcZero .x26, .vg (.adds .x .x19 .x19 .x14),
   .vg (.umulh .x14 .x10 .x28), .vg (.adcs .x .x20 .x20 .x15), .vg (.umulh .x15 .x11 .x28),
   .vg (.adcs .x .x21 .x21 .x16), .vg (.umulh .x16 .x12 .x28), .vg (.adcs .x .x22 .x22 .x17),
   .vg (.umulh .x17 .x13 .x28), .vg (.mul .x .x28 .x4 .x19), .vg (.adcs .x .x23 .x23 .x14),
   .vg (.adcs .x .x24 .x24 .x15), .vg (.adcs .x .x25 .x25 .x16), .vg (.adc .x .x26 .x26 .x17)]

def sqrTestPost : List Instr :=
  [.vg (.ldp .x14 .x15 .x2 0), .vg (.ldp .x16 .x17 .x2 16), .movReg .x0 .x2, .vg (.sub .x .x27 .x3 .x1),
   .vg (.adds .x .x19 .x19 .x14), .vg (.adcs .x .x20 .x20 .x15), .vg (.ldp .x14 .x15 .x2 32),
   .vg (.adcs .x .x21 .x21 .x16), .vg (.adcs .x .x22 .x22 .x17), .vg (.ldp .x16 .x17 .x2 48),
   .vg (.adcs .x .x23 .x23 .x14), .vg (.adcs .x .x24 .x24 .x15), .vg (.adcs .x .x25 .x25 .x16),
   .vg (.adcs .x .x26 .x26 .x17)]

def sqrTailHead : List Instr :=
  [.ldur .x4 .x2 64, .vg (.ldp .x6 .x7 .x1 0), .vg (.ldp .x8 .x9 .x1 16), .vg (.ldp .x10 .x11 .x1 32),
   .movn .x27 63, .vg (.ldp .x12 .x13 .x1 48), .vg (.addImm .x .x1 .x1 64)]

def sqrTail : List Instr :=
  [.vg (.mul .x .x14 .x6 .x4), .adcZero .x28, .vg (.mul .x .x15 .x7 .x4), .vg (.addImm .x .x27 .x27 8),
   .vg (.mul .x .x16 .x8 .x4), .vg (.mul .x .x17 .x9 .x4), .vg (.adds .x .x19 .x19 .x14),
   .vg (.mul .x .x14 .x10 .x4), .vg (.adcs .x .x20 .x20 .x15), .vg (.mul .x .x15 .x11 .x4),
   .vg (.adcs .x .x21 .x21 .x16), .vg (.mul .x .x16 .x12 .x4), .vg (.adcs .x .x22 .x22 .x17),
   .vg (.mul .x .x17 .x13 .x4), .vg (.adcs .x .x23 .x23 .x14), .vg (.umulh .x14 .x6 .x4),
   .vg (.adcs .x .x24 .x24 .x15), .vg (.umulh .x15 .x7 .x4), .vg (.adcs .x .x25 .x25 .x16),
   .vg (.umulh .x16 .x8 .x4), .vg (.adcs .x .x26 .x26 .x17), .vg (.umulh .x17 .x9 .x4), .adcZr .x28 .x28,
   .strPost .x19 .x2 8, .vg (.adds .x .x19 .x20 .x14), .vg (.umulh .x14 .x10 .x4),
   .vg (.adcs .x .x20 .x21 .x15), .vg (.umulh .x15 .x11 .x4), .vg (.adcs .x .x21 .x22 .x16),
   .vg (.umulh .x16 .x12 .x4), .vg (.adcs .x .x22 .x23 .x17), .vg (.umulh .x17 .x13 .x4),
   .ldrReg .x4 (.reg .x0) .x27, .vg (.adcs .x .x23 .x24 .x14), .vg (.adcs .x .x24 .x25 .x15),
   .vg (.adcs .x .x25 .x26 .x16), .vg (.adcs .x .x26 .x28 .x17)]

def sqrTestTail : List Instr :=
  [.vg (.ldp .x6 .x7 .x2 0), .vg (.sub .x .x27 .x3 .x1), .vg (.sub .x .x16 .x3 .x5),
   .vg (.ldp .x8 .x9 .x2 16), .vg (.ldp .x10 .x11 .x2 32), .vg (.ldp .x12 .x13 .x2 48)]

def sqrTailNext : List Instr :=
  [.ldur .x4 .x0 64, .vg (.adds .x .x19 .x19 .x6), .vg (.adcs .x .x20 .x20 .x7), .vg (.ldp .x6 .x7 .x1 0),
   .vg (.adcs .x .x21 .x21 .x8), .vg (.adcs .x .x22 .x22 .x9), .vg (.ldp .x8 .x9 .x1 16),
   .vg (.adcs .x .x23 .x23 .x10), .vg (.adcs .x .x24 .x24 .x11), .vg (.ldp .x10 .x11 .x1 32),
   .vg (.adcs .x .x25 .x25 .x12), .movn .x27 63, .vg (.adcs .x .x26 .x26 .x13), .vg (.ldp .x12 .x13 .x1 48),
   .vg (.addImm .x .x1 .x1 64)]

def sqrTailBreak : List Instr :=
  [.ldrFrame .x .x4 .fp 14, .vg (.addImm .x .x27 .x2 64), .cmpImm .x30 1, .vg (.adcs .x .x14 .x19 .x6),
   .vg (.adcs .x .x15 .x20 .x7), .vg (.ldp .x19 .x20 .x0 0), .vg (.adcs .x .x21 .x21 .x8),
   .vg (.ldp .x6 .x7 .x16 0), .vg (.adcs .x .x22 .x22 .x9), .vg (.ldp .x8 .x9 .x16 16),
   .vg (.adcs .x .x23 .x23 .x10), .vg (.adcs .x .x24 .x24 .x11), .vg (.ldp .x10 .x11 .x16 32),
   .vg (.adcs .x .x25 .x25 .x12), .vg (.adcs .x .x26 .x26 .x13), .vg (.ldp .x12 .x13 .x16 48),
   .vg (.addImm .x .x1 .x16 64), .adcZero .x30, .vg (.mul .x .x28 .x4 .x19), .vg (.stp .x14 .x15 .x2 0),
   .vg (.stp .x21 .x22 .x2 16), .vg (.ldp .x21 .x22 .x0 16), .vg (.stp .x23 .x24 .x2 32),
   .vg (.ldp .x23 .x24 .x0 32), .cmpFp .x27, .vg (.stp .x25 .x26 .x2 48), .movReg .x2 .x0,
   .vg (.ldp .x25 .x26 .x0 48), .vg (.movz .x .x27 8 0)]

def sqrSubHead : List Instr :=
  [.ldrFrame .x .x0 .fp 12, .vg (.addImm .x .x2 .x2 64), .vg (.subs .x .x14 .x19 .x6),
   .vg (.sbcs .x .x15 .x20 .x7), .vg (.subImm .x .x27 .x5 64), .movReg .x3 .x0]

def sqrSub : List Instr :=
  [.vg (.sbcs .x .x16 .x21 .x8), .vg (.ldp .x6 .x7 .x1 0), .vg (.sbcs .x .x17 .x22 .x9),
   .vg (.stp .x14 .x15 .x0 0), .vg (.sbcs .x .x14 .x23 .x10), .vg (.ldp .x8 .x9 .x1 16),
   .vg (.sbcs .x .x15 .x24 .x11), .vg (.stp .x16 .x17 .x0 16), .vg (.sbcs .x .x16 .x25 .x12),
   .vg (.ldp .x10 .x11 .x1 32), .vg (.sbcs .x .x17 .x26 .x13), .vg (.ldp .x12 .x13 .x1 48),
   .vg (.addImm .x .x1 .x1 64), .vg (.ldp .x19 .x20 .x2 0), .vg (.subImm .x .x27 .x27 64),
   .vg (.ldp .x21 .x22 .x2 16), .vg (.ldp .x23 .x24 .x2 32), .vg (.ldp .x25 .x26 .x2 48),
   .vg (.addImm .x .x2 .x2 64), .vg (.stp .x14 .x15 .x0 32), .vg (.sbcs .x .x14 .x19 .x6),
   .vg (.stp .x16 .x17 .x0 48), .vg (.addImm .x .x0 .x0 64), .vg (.sbcs .x .x15 .x20 .x7)]

def sqrCopyHead : List Instr :=
  [.vg (.sbcs .x .x16 .x21 .x8), .vg (.addSp .x2 0), .addFromSp .x1 .x5, .vg (.ldp .x6 .x7 .x3 0),
   .vg (.sbcs .x .x17 .x22 .x9), .vg (.stp .x14 .x15 .x0 0), .vg (.sbcs .x .x14 .x23 .x10),
   .vg (.ldp .x8 .x9 .x3 16), .vg (.sbcs .x .x15 .x24 .x11), .vg (.stp .x16 .x17 .x0 16),
   .vg (.sbcs .x .x16 .x25 .x12), .vg (.ldp .x19 .x20 .x1 0), .vg (.sbcs .x .x17 .x26 .x13),
   .vg (.ldp .x21 .x22 .x1 16), .sbcsFlags .x30, .ldrFrame .x .x30 .fp 1, .vg (.stp .x14 .x15 .x0 32),
   .vg (.stp .x16 .x17 .x0 48), .vg (.subImm .x .x27 .x5 32)]

def sqrCopy : List Instr :=
  [.vg (.subImm .x .x27 .x27 32), .vg (.cselc .x .x14 .x19 .x6 .lo), .stpZeros (.reg .x2) 0,
   .vg (.cselc .x .x15 .x20 .x7 .lo), .vg (.ldp .x6 .x7 .x3 32), .vg (.ldp .x19 .x20 .x1 32),
   .vg (.cselc .x .x16 .x21 .x8 .lo), .stpZeros (.reg .x2) 2, .vg (.addImm .x .x2 .x2 32),
   .vg (.cselc .x .x17 .x22 .x9 .lo), .vg (.ldp .x8 .x9 .x3 48), .vg (.ldp .x21 .x22 .x1 48),
   .vg (.addImm .x .x1 .x1 32), .vg (.stp .x14 .x15 .x3 0), .vg (.stp .x16 .x17 .x3 16),
   .vg (.addImm .x .x3 .x3 32), .stpZeros (.reg .x1) 0, .stpZeros (.reg .x1) 2]

def sqrCopyEnd : List Instr :=
  [.vg (.cselc .x .x14 .x19 .x6 .lo), .stpZeros (.reg .x2) 0, .vg (.cselc .x .x15 .x20 .x7 .lo),
   .stpZeros (.reg .x2) 2, .vg (.cselc .x .x16 .x21 .x8 .lo), .vg (.cselc .x .x17 .x22 .x9 .lo),
   .vg (.stp .x14 .x15 .x3 0), .vg (.stp .x16 .x17 .x3 16)]

def sqrPost : List Instr :=
  [.adcZero .x28, .ldrFrame .x .x30 .fp 1, .vg (.subs .x .x6 .x19 .x6), .ldrFrame .x .x1 .fp 12,
   .vg (.sbcs .x .x7 .x20 .x7), .stpZeros .sp 0, .vg (.sbcs .x .x8 .x21 .x8), .stpZeros .sp 2,
   .vg (.sbcs .x .x9 .x22 .x9), .stpZeros .sp 4, .vg (.sbcs .x .x10 .x23 .x10), .stpZeros .sp 6,
   .vg (.sbcs .x .x11 .x24 .x11), .stpZeros .sp 8, .vg (.sbcs .x .x12 .x25 .x12), .stpZeros .sp 10,
   .vg (.sbcs .x .x13 .x26 .x13), .stpZeros .sp 12, .sbcsZr .x28 .x28, .stpZeros .sp 14,
   .vg (.cselc .x .x6 .x19 .x6 .lo), .vg (.cselc .x .x7 .x20 .x7 .lo), .vg (.cselc .x .x8 .x21 .x8 .lo),
   .vg (.cselc .x .x9 .x22 .x9 .lo), .vg (.stp .x6 .x7 .x1 0), .vg (.cselc .x .x10 .x23 .x10 .lo),
   .vg (.cselc .x .x11 .x24 .x11 .lo), .vg (.stp .x8 .x9 .x1 16), .vg (.cselc .x .x12 .x25 .x12 .lo),
   .vg (.cselc .x .x13 .x26 .x13 .lo), .vg (.stp .x10 .x11 .x1 32), .vg (.stp .x12 .x13 .x1 48)]

def sqrDone : List Instr :=
  [.ldpFrame .x19 .x20 .fp 2, .movSp none, .ldpFrame .x21 .x22 .fp 4, .vg (.movz .x .x0 1 0),
   .ldpFrame .x23 .x24 .fp 6, .ldpFrame .x25 .x26 .fp 8, .ldpFrame .x27 .x28 .fp 10, .loadFp 8]

def mulHead : List Instr :=
  [.saveFp 8, .movFp, .stpFrameAt .x19 .x20 .sp 2, .stpFrameAt .x21 .x22 .sp 4, .stpFrameAt .x23 .x24 .sp 6,
   .stpFrameAt .x25 .x26 .sp 8, .stpFrameAt .x27 .x28 .sp 10, .subFromSp .x26 .x5 3,
   .vg (.lsl .x .x5 .x5 3), .vg (.ldr .x .x4 .x4 0), .subToSp .x26 32, .vg (.add .x .x10 .x2 .x5),
   .vg (.add .x .x27 .x1 .x5), .stpFrameAt .x0 .x10 .fp 12, .vg (.ldr .x .x24 .x2 0),
   .vg (.ldp .x6 .x7 .x1 0), .vg (.ldp .x8 .x9 .x1 16), .vg (.addImm .x .x1 .x1 32), .movZero .x19,
   .movZero .x20, .movZero .x21, .movZero .x22, .vg (.ldp .x14 .x15 .x3 0), .vg (.ldp .x16 .x17 .x3 16),
   .addsImm .x3 .x3 32, .movZero .x0, .vg (.movz .x .x28 0 0), .vg (.addSp .x26 0)]

def mulFirst : List Instr :=
  [.vg (.mul .x .x10 .x6 .x24), .adcZr .x0 .x0, .vg (.mul .x .x11 .x7 .x24), .vg (.addImm .x .x28 .x28 8),
   .vg (.mul .x .x12 .x8 .x24), .andImm .x28 .x28 5 0, .vg (.mul .x .x13 .x9 .x24),
   .vg (.adds .x .x19 .x19 .x10), .vg (.umulh .x10 .x6 .x24), .vg (.adcs .x .x20 .x20 .x11),
   .vg (.mul .x .x25 .x19 .x4), .vg (.adcs .x .x21 .x21 .x12), .vg (.umulh .x11 .x7 .x24),
   .vg (.adcs .x .x22 .x22 .x13), .vg (.umulh .x12 .x8 .x24), .adcZero .x23, .vg (.umulh .x13 .x9 .x24),
   .ldrReg .x24 (.reg .x2) .x28, .vg (.adds .x .x20 .x20 .x10), .strPost .x25 .x26 8,
   .vg (.adcs .x .x21 .x21 .x11), .vg (.mul .x .x11 .x15 .x25), .vg (.adcs .x .x22 .x22 .x12),
   .vg (.mul .x .x12 .x16 .x25), .vg (.adc .x .x23 .x23 .x13), .vg (.mul .x .x13 .x17 .x25), .cmpImm .x19 1,
   .vg (.umulh .x10 .x14 .x25), .vg (.adcs .x .x19 .x20 .x11), .vg (.umulh .x11 .x15 .x25),
   .vg (.adcs .x .x20 .x21 .x12), .vg (.umulh .x12 .x16 .x25), .vg (.adcs .x .x21 .x22 .x13),
   .vg (.umulh .x13 .x17 .x25), .vg (.adcs .x .x22 .x23 .x0), .adcZero .x0, .vg (.adds .x .x19 .x19 .x10),
   .vg (.sub .x .x10 .x27 .x1), .vg (.adcs .x .x20 .x20 .x11), .vg (.adcs .x .x21 .x21 .x12),
   .vg (.adcs .x .x22 .x22 .x13)]

def mulTestPost : List Instr :=
  []

def mulFirstTailHead : List Instr :=
  [.vg (.ldp .x6 .x7 .x1 0), .vg (.ldp .x8 .x9 .x1 16), .vg (.addImm .x .x1 .x1 32),
   .ldrFrame .x .x25 .sp 0, .vg (.ldp .x14 .x15 .x3 0), .vg (.ldp .x16 .x17 .x3 16),
   .vg (.addImm .x .x3 .x3 32)]

def mulFirstTail : List Instr :=
  [.vg (.mul .x .x10 .x6 .x24), .adcZr .x0 .x0, .vg (.mul .x .x11 .x7 .x24), .vg (.addImm .x .x28 .x28 8),
   .vg (.mul .x .x12 .x8 .x24), .andImm .x28 .x28 5 0, .vg (.mul .x .x13 .x9 .x24),
   .vg (.adds .x .x19 .x19 .x10), .vg (.umulh .x10 .x6 .x24), .vg (.adcs .x .x20 .x20 .x11),
   .vg (.umulh .x11 .x7 .x24), .vg (.adcs .x .x21 .x21 .x12), .vg (.umulh .x12 .x8 .x24),
   .vg (.adcs .x .x22 .x22 .x13), .vg (.umulh .x13 .x9 .x24), .adcZero .x23, .ldrReg .x24 (.reg .x2) .x28,
   .vg (.adds .x .x20 .x20 .x10), .vg (.mul .x .x10 .x14 .x25), .vg (.adcs .x .x21 .x21 .x11),
   .vg (.mul .x .x11 .x15 .x25), .vg (.adcs .x .x22 .x22 .x12), .vg (.mul .x .x12 .x16 .x25),
   .vg (.adc .x .x23 .x23 .x13), .vg (.mul .x .x13 .x17 .x25), .vg (.adds .x .x19 .x19 .x10),
   .vg (.umulh .x10 .x14 .x25), .vg (.adcs .x .x20 .x20 .x11), .vg (.umulh .x11 .x15 .x25),
   .vg (.adcs .x .x21 .x21 .x12), .vg (.umulh .x12 .x16 .x25), .vg (.adcs .x .x22 .x22 .x13),
   .vg (.adcs .x .x23 .x23 .x0), .vg (.umulh .x13 .x17 .x25), .adcZero .x0, .ldrReg .x25 .sp .x28,
   .strPost .x19 .x26 8, .vg (.adds .x .x19 .x20 .x10), .vg (.sub .x .x10 .x27 .x1),
   .vg (.adcs .x .x20 .x21 .x11), .vg (.adcs .x .x21 .x22 .x12), .vg (.adcs .x .x22 .x23 .x13)]

def mulTestProceed : List Instr :=
  [.vg (.sub .x .x11 .x27 .x5)]

def mulFirstNext : List Instr :=
  [.vg (.ldp .x6 .x7 .x1 0), .vg (.ldp .x8 .x9 .x1 16), .vg (.addImm .x .x1 .x1 32),
   .vg (.ldp .x14 .x15 .x3 0), .vg (.ldp .x16 .x17 .x3 16), .vg (.addImm .x .x3 .x3 32)]

def mulProceed : List Instr :=
  [.ldrPre .x24 .x2 32, .adcZr .x30 .x0, .vg (.ldp .x6 .x7 .x11 0), .vg (.sub .x .x3 .x3 .x5),
   .vg (.ldp .x8 .x9 .x11 16), .vg (.addImm .x .x1 .x11 32), .vg (.stp .x19 .x20 .x26 0),
   .ldpFrame .x19 .x20 .sp 4, .vg (.stp .x21 .x22 .x26 16), .ldpFrame .x21 .x22 .sp 6,
   .vg (.ldp .x14 .x15 .x3 0), .vg (.addSp .x26 0), .vg (.ldp .x16 .x17 .x3 16), .addsImm .x3 .x3 32,
   .movZero .x0, .nop]

def mulRed : List Instr :=
  [.vg (.mul .x .x10 .x6 .x24), .adcZr .x0 .x0, .vg (.mul .x .x11 .x7 .x24), .vg (.addImm .x .x28 .x28 8),
   .vg (.mul .x .x12 .x8 .x24), .andImm .x28 .x28 5 0, .vg (.mul .x .x13 .x9 .x24),
   .vg (.adds .x .x19 .x19 .x10), .vg (.umulh .x10 .x6 .x24), .vg (.adcs .x .x20 .x20 .x11),
   .vg (.mul .x .x25 .x19 .x4), .vg (.adcs .x .x21 .x21 .x12), .vg (.umulh .x11 .x7 .x24),
   .vg (.adcs .x .x22 .x22 .x13), .vg (.umulh .x12 .x8 .x24), .adcZero .x23, .vg (.umulh .x13 .x9 .x24),
   .ldrReg .x24 (.reg .x2) .x28, .vg (.adds .x .x20 .x20 .x10), .strPost .x25 .x26 8,
   .vg (.adcs .x .x21 .x21 .x11), .vg (.mul .x .x11 .x15 .x25), .vg (.adcs .x .x22 .x22 .x12),
   .vg (.mul .x .x12 .x16 .x25), .vg (.adc .x .x23 .x23 .x13), .vg (.mul .x .x13 .x17 .x25), .cmpImm .x19 1,
   .vg (.umulh .x10 .x14 .x25), .vg (.adcs .x .x19 .x20 .x11), .vg (.umulh .x11 .x15 .x25),
   .vg (.adcs .x .x20 .x21 .x12), .vg (.umulh .x12 .x16 .x25), .vg (.adcs .x .x21 .x22 .x13),
   .vg (.umulh .x13 .x17 .x25), .vg (.adcs .x .x22 .x23 .x0), .adcZero .x0, .vg (.adds .x .x19 .x19 .x10),
   .vg (.adcs .x .x20 .x20 .x11), .vg (.adcs .x .x21 .x21 .x12), .vg (.adcs .x .x22 .x22 .x13)]

def mulTailHead : List Instr :=
  [.adcZr .x0 .x0, .vg (.ldp .x10 .x11 .x26 32), .vg (.ldp .x12 .x13 .x26 48), .vg (.ldp .x6 .x7 .x1 0),
   .vg (.ldp .x8 .x9 .x1 16), .vg (.addImm .x .x1 .x1 32), .vg (.adds .x .x19 .x19 .x10),
   .vg (.adcs .x .x20 .x20 .x11), .vg (.adcs .x .x21 .x21 .x12), .vg (.adcs .x .x22 .x22 .x13),
   .ldrFrame .x .x25 .sp 0, .vg (.ldp .x14 .x15 .x3 0), .vg (.ldp .x16 .x17 .x3 16),
   .vg (.addImm .x .x3 .x3 32), .nop]

def mulTail : List Instr :=
  [.vg (.mul .x .x10 .x6 .x24), .adcZr .x0 .x0, .vg (.mul .x .x11 .x7 .x24), .vg (.addImm .x .x28 .x28 8),
   .vg (.mul .x .x12 .x8 .x24), .andImm .x28 .x28 5 0, .vg (.mul .x .x13 .x9 .x24),
   .vg (.adds .x .x19 .x19 .x10), .vg (.umulh .x10 .x6 .x24), .vg (.adcs .x .x20 .x20 .x11),
   .vg (.umulh .x11 .x7 .x24), .vg (.adcs .x .x21 .x21 .x12), .vg (.umulh .x12 .x8 .x24),
   .vg (.adcs .x .x22 .x22 .x13), .vg (.umulh .x13 .x9 .x24), .adcZero .x23, .ldrReg .x24 (.reg .x2) .x28,
   .vg (.adds .x .x20 .x20 .x10), .vg (.mul .x .x10 .x14 .x25), .vg (.adcs .x .x21 .x21 .x11),
   .vg (.mul .x .x11 .x15 .x25), .vg (.adcs .x .x22 .x22 .x12), .vg (.mul .x .x12 .x16 .x25),
   .vg (.adc .x .x23 .x23 .x13), .vg (.mul .x .x13 .x17 .x25), .vg (.adds .x .x19 .x19 .x10),
   .vg (.umulh .x10 .x14 .x25), .vg (.adcs .x .x20 .x20 .x11), .vg (.umulh .x11 .x15 .x25),
   .vg (.adcs .x .x21 .x21 .x12), .vg (.umulh .x12 .x16 .x25), .vg (.adcs .x .x22 .x22 .x13),
   .vg (.umulh .x13 .x17 .x25), .vg (.adcs .x .x23 .x23 .x0), .ldrReg .x25 .sp .x28, .adcZero .x0,
   .strPost .x19 .x26 8, .vg (.adds .x .x19 .x20 .x10), .vg (.sub .x .x10 .x27 .x1),
   .vg (.adcs .x .x20 .x21 .x11), .vg (.adcs .x .x21 .x22 .x12), .vg (.adcs .x .x22 .x23 .x13)]

def mulTestBreak : List Instr :=
  [.vg (.sub .x .x11 .x3 .x5), .adcZr .x0 .x0]

def mulTailNext : List Instr :=
  [.vg (.ldp .x10 .x11 .x26 32), .vg (.ldp .x12 .x13 .x26 48), .vg (.ldp .x6 .x7 .x1 0),
   .vg (.ldp .x8 .x9 .x1 16), .vg (.addImm .x .x1 .x1 32), .vg (.adds .x .x19 .x19 .x10),
   .vg (.adcs .x .x20 .x20 .x11), .vg (.adcs .x .x21 .x21 .x12), .vg (.adcs .x .x22 .x22 .x13),
   .vg (.ldp .x14 .x15 .x3 0), .vg (.ldp .x16 .x17 .x3 16), .vg (.addImm .x .x3 .x3 32)]

def mulBreak : List Instr :=
  [.ldpFrame .x12 .x13 .fp 12, .vg (.adds .x .x19 .x19 .x30), .vg (.addImm .x .x2 .x2 32),
   .adcsZr .x20 .x20, .vg (.sub .x .x1 .x1 .x5), .adcsZr .x21 .x21, .vg (.stp .x19 .x20 .x26 0),
   .adcsZr .x22 .x22, .ldpFrame .x19 .x20 .sp 4, .adcZr .x30 .x0, .vg (.stp .x21 .x22 .x26 16),
   .cmpReg .x2 .x13, .ldpFrame .x21 .x22 .sp 6, .vg (.ldp .x14 .x15 .x11 0), .vg (.ldp .x16 .x17 .x11 16),
   .vg (.addImm .x .x3 .x11 32)]

def mulNext : List Instr :=
  [.vg (.ldr .x .x24 .x2 0), .vg (.ldp .x6 .x7 .x1 0), .vg (.ldp .x8 .x9 .x1 16), .addsImm .x1 .x1 32,
   .movZero .x0, .vg (.addSp .x26 0)]

def mulPost : List Instr :=
  [.movReg .x0 .x12, .movReg .x27 .x12, .vg (.subs .x .x10 .x19 .x14), .vg (.addSp .x26 64),
   .vg (.sbcs .x .x11 .x20 .x15), .vg (.subImm .x .x28 .x5 32)]

def mulSub : List Instr :=
  [.vg (.sbcs .x .x12 .x21 .x16), .vg (.ldp .x14 .x15 .x3 0), .vg (.subImm .x .x28 .x28 32),
   .vg (.ldp .x19 .x20 .x26 0), .vg (.sbcs .x .x13 .x22 .x17), .vg (.ldp .x16 .x17 .x3 16),
   .vg (.addImm .x .x3 .x3 32), .vg (.ldp .x21 .x22 .x26 16), .vg (.addImm .x .x26 .x26 32),
   .vg (.stp .x10 .x11 .x0 0), .vg (.sbcs .x .x10 .x19 .x14), .vg (.stp .x12 .x13 .x0 16),
   .vg (.addImm .x .x0 .x0 32), .vg (.sbcs .x .x11 .x20 .x15)]

def mulCopyHead : List Instr :=
  [.vg (.sbcs .x .x12 .x21 .x16), .vg (.addSp .x26 0), .vg (.addSp .x1 32), .vg (.ldp .x6 .x7 .x27 0),
   .vg (.sbcs .x .x13 .x22 .x17), .vg (.stp .x10 .x11 .x0 0), .vg (.ldp .x8 .x9 .x27 16),
   .vg (.stp .x12 .x13 .x0 16), .vg (.ldp .x19 .x20 .x1 0), .vg (.ldp .x21 .x22 .x1 16), .sbcsFlags .x30,
   .ldrFrame .x .x30 .fp 1, .vg (.subImm .x .x28 .x5 32)]

def mulCopy : List Instr :=
  [.vg (.subImm .x .x28 .x28 32), .vg (.cselc .x .x10 .x19 .x6 .lo), .stpZeros (.reg .x26) 0,
   .vg (.cselc .x .x11 .x20 .x7 .lo), .vg (.ldp .x6 .x7 .x27 32), .vg (.ldp .x19 .x20 .x1 32),
   .vg (.cselc .x .x12 .x21 .x8 .lo), .stpZeros (.reg .x26) 2, .vg (.addImm .x .x26 .x26 32),
   .vg (.cselc .x .x13 .x22 .x9 .lo), .vg (.ldp .x8 .x9 .x27 48), .vg (.ldp .x21 .x22 .x1 48),
   .vg (.addImm .x .x1 .x1 32), .vg (.stp .x10 .x11 .x27 0), .vg (.stp .x12 .x13 .x27 16),
   .vg (.addImm .x .x27 .x27 32)]

def mulCopyEnd : List Instr :=
  [.vg (.cselc .x .x10 .x19 .x6 .lo), .stpZeros (.reg .x26) 0, .vg (.cselc .x .x11 .x20 .x7 .lo),
   .stpZeros (.reg .x26) 2, .vg (.cselc .x .x12 .x21 .x8 .lo), .stpZeros (.reg .x26) 3,
   .vg (.cselc .x .x13 .x22 .x9 .lo), .stpZeros (.reg .x26) 4, .vg (.stp .x10 .x11 .x27 0),
   .vg (.stp .x12 .x13 .x27 16)]

def mulShort : List Instr :=
  [.adcZr .x0 .x0, .ldrFrame .x .x1 .fp 12, .vg (.subs .x .x6 .x19 .x14), .ldrFrame .x .x30 .fp 1,
   .vg (.sbcs .x .x7 .x20 .x15), .stpZeros .sp 0, .vg (.sbcs .x .x8 .x21 .x16), .stpZeros .sp 2,
   .vg (.sbcs .x .x9 .x22 .x17), .stpZeros .sp 4, .sbcsFlags .x0, .stpZeros .sp 6,
   .vg (.cselc .x .x6 .x19 .x6 .lo), .vg (.cselc .x .x7 .x20 .x7 .lo), .vg (.cselc .x .x8 .x21 .x8 .lo),
   .vg (.cselc .x .x9 .x22 .x9 .lo), .vg (.stp .x6 .x7 .x1 0), .vg (.stp .x8 .x9 .x1 16)]

def mulDone : List Instr :=
  [.ldpFrame .x19 .x20 .fp 2, .movSp none, .ldpFrame .x21 .x22 .fp 4, .vg (.movz .x .x0 1 0),
   .ldpFrame .x23 .x24 .fp 6, .ldpFrame .x25 .x26 .fp 8, .ldpFrame .x27 .x28 .fp 10, .loadFp 8]

def piece : Label → List Instr × Exit
  | .start => (start, .branch (.flags .eq) .sqrTest .test4)
  | .test4 => (test4, .branch (.flags .eq) .mulHead .save)
  | .save => (save, .go .firstHead)
  | .firstHead => (firstHead, .branch (.vg (.zero .x .x21)) .firstEnd .first)
  | .first => (first, .branch (.vg (.nonzero .x .x21)) .first .firstEnd)
  | .firstEnd => (firstEnd, .go .outer)
  | .outer => (outer, .branch (.vg (.zero .x .x21)) .innerEnd .inner)
  | .inner => (inner, .branch (.vg (.nonzero .x .x21)) .inner .innerEnd)
  | .innerEnd => (innerEnd, .branch (.vg (.nonzero .x .x20)) .outer .subHead)
  | .subHead => (subHead, .go .subLoop)
  | .subLoop => (subLoop, .branch (.vg (.nonzero .x .x21)) .subLoop .subEnd)
  | .subEnd => (subEnd, .go .copyLoop)
  | .copyLoop => (copyLoop, .branch (.vg (.nonzero .x .x5)) .copyLoop .done)
  | .done => (done, .ret)
  | .sqrTest => (sqrTest, .branch (.flags .ne) .mulHead .sqrHead)
  | .sqrHead => (sqrHead, .go .sqrZeroStart)
  | .sqrZero => (sqrZero, .go .sqrZeroStart)
  | .sqrZeroStart => (sqrZeroStart, .branch (.vg (.nonzero .x .x27)) .sqrZero .sqrInit)
  | .sqrInit => (sqrInit, .go .sqrOuter)
  | .sqrOuter => (sqrOuter, .branch (.vg (.zero .x .x27)) .sqrOuterBreak .sqrMulHead)
  | .sqrMulHead => (sqrMulHead, .go .sqrMul)
  | .sqrMul => (sqrMul, .branch (.vg (.nonzero .x .x27)) .sqrMul .sqrTestBreak)
  | .sqrTestBreak => (sqrTestBreak, .branch (.flags .eq) .sqrBreak .sqrMulNext)
  | .sqrMulNext => (sqrMulNext, .go .sqrMul)
  | .sqrBreak => (sqrBreak, .branch (.vg (.zero .x .x14)) .sqrOuter .sqrOuterNext)
  | .sqrOuterNext => (sqrOuterNext, .go .sqrOuter)
  | .sqrOuterBreak => (sqrOuterBreak, .go .sqrShift)
  | .sqrShift => (sqrShift, .branch (.vg (.nonzero .x .x27)) .sqrShift .sqrRedHead)
  | .sqrRedHead => (sqrRedHead, .go .sqrRed)
  | .sqrRed => (sqrRed, .branch (.vg (.nonzero .x .x27)) .sqrRed .sqrTestPost)
  | .sqrTestPost => (sqrTestPost, .branch (.vg (.zero .x .x27)) .sqrPost .sqrTailHead)
  | .sqrTailHead => (sqrTailHead, .go .sqrTail)
  | .sqrTail => (sqrTail, .branch (.vg (.nonzero .x .x27)) .sqrTail .sqrTestTail)
  | .sqrTestTail => (sqrTestTail, .branch (.vg (.zero .x .x27)) .sqrTailBreak .sqrTailNext)
  | .sqrTailNext => (sqrTailNext, .go .sqrTail)
  | .sqrTailBreak => (sqrTailBreak, .branch (.flags .ne) .sqrRed .sqrSubHead)
  | .sqrSubHead => (sqrSubHead, .go .sqrSub)
  | .sqrSub => (sqrSub, .branch (.vg (.nonzero .x .x27)) .sqrSub .sqrCopyHead)
  | .sqrCopyHead => (sqrCopyHead, .go .sqrCopy)
  | .sqrCopy => (sqrCopy, .branch (.vg (.nonzero .x .x27)) .sqrCopy .sqrCopyEnd)
  | .sqrCopyEnd => (sqrCopyEnd, .go .sqrDone)
  | .sqrPost => (sqrPost, .go .sqrDone)
  | .sqrDone => (sqrDone, .ret)
  | .mulHead => (mulHead, .go .mulFirst)
  | .mulFirst => (mulFirst, .branch (.vg (.nonzero .x .x28)) .mulFirst .mulTestPost)
  | .mulTestPost => (mulTestPost, .branch (.vg (.zero .x .x10)) .mulShort .mulFirstTailHead)
  | .mulFirstTailHead => (mulFirstTailHead, .go .mulFirstTail)
  | .mulFirstTail => (mulFirstTail, .branch (.vg (.nonzero .x .x28)) .mulFirstTail .mulTestProceed)
  | .mulTestProceed => (mulTestProceed, .branch (.vg (.zero .x .x10)) .mulProceed .mulFirstNext)
  | .mulFirstNext => (mulFirstNext, .go .mulFirstTail)
  | .mulProceed => (mulProceed, .go .mulRed)
  | .mulRed => (mulRed, .branch (.vg (.nonzero .x .x28)) .mulRed .mulTailHead)
  | .mulTailHead => (mulTailHead, .go .mulTail)
  | .mulTail => (mulTail, .branch (.vg (.nonzero .x .x28)) .mulTail .mulTestBreak)
  | .mulTestBreak => (mulTestBreak, .branch (.vg (.zero .x .x10)) .mulBreak .mulTailNext)
  | .mulTailNext => (mulTailNext, .go .mulTail)
  | .mulBreak => (mulBreak, .branch (.flags .eq) .mulPost .mulNext)
  | .mulNext => (mulNext, .go .mulRed)
  | .mulPost => (mulPost, .go .mulSub)
  | .mulSub => (mulSub, .branch (.vg (.nonzero .x .x28)) .mulSub .mulCopyHead)
  | .mulCopyHead => (mulCopyHead, .go .mulCopy)
  | .mulCopy => (mulCopy, .branch (.vg (.nonzero .x .x28)) .mulCopy .mulCopyEnd)
  | .mulCopyEnd => (mulCopyEnd, .go .mulDone)
  | .mulShort => (mulShort, .go .mulDone)
  | .mulDone => (mulDone, .ret)

/-- Fallthrough is implicit. Only unconditional jumps and returns can
be followed by unreachable alignment padding. -/
def Exit.encode (pc : Nat) : Exit → Option (List Nat)
  | .go dst => if dst.pc = pc then some [] else (jumpWord (dst.pc - (pc : Int))).map List.singleton
  | .branch c t f => do
    guard (f.pc = pc + 1)
    return [← branchWord c (t.pc - (pc : Int))]
  | .ret => some [VG.AArch64.retWord]

/-- Lay out the very blocks and edges used by `Run`. Executed padding
is explicit in the block lists. Pad after jumps to aligned targets. -/
def code : Option (List Nat) :=
  order.foldlM (init := []) fun ws l => do
    let align := match l with
      | .sqrTest | .mulHead | .mulProceed => 8
      | .sqrBreak | .sqrOuterBreak | .sqrTailBreak | .sqrPost | .mulBreak | .mulPost | .mulShort => 4
      | _ => 1
    let pad := (align - ws.length % align) % align
    guard (ws.length + pad = l.pc)
    let (body, exit) := piece l
    let (is, []) ← layoutBlock body l.pc | none
    let jump ← exit.encode (l.pc + is.length)
    return ws ++ List.replicate pad nopWord ++ is ++ jump

def Exit.next (s : State) : Exit → Option (List Leak × Option Label)
  | .go dst => some ([], some dst)
  | .branch c t f => (isa.eval c s).map fun b => ([.branch b], some (if b then t else f))
  | .ret => some ([], none)

/-- Run up to the return through X30. Fixed jumps have no leakage. -/
inductive Run : Option Label → State → List Leak → State → Prop
  | stop {s} : Run none s [] s
  | step {l s u v t b rest dst} :
      execBlock isa (piece l).1 s = some (u, t) → (piece l).2.next u = some (b, dst) →
      Run dst u rest v → Run (some l) s (t ++ b ++ rest) v

/-- All terminating runs with the same public inputs leak the same trace. -/
def GraphCT (pre : State → Prop) (pub : State → State → Prop) : Prop :=
  ∀ s s' t t' u u', pre s → pre s' → pub s s' →
    Run (some .start) s t u → Run (some .start) s' t' u' → t = t'

end Rind.AArch64.BnMulMont
