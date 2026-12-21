-- Copyright 2014-2020 The OpenSSL Project Authors. All Rights Reserved.
-- SPDX-License-Identifier: Apache-2.0

module
public import RindIsa.AArch64.Sha256Hw
@[expose] public section

/-! aws-lc's scalar sha256-armv8. The message schedule rotates through
w0–w15, four words spilling to the stack. The first fifteen rounds load
the block. Round 15 starts the expansion, then the same sixteen-round
body runs three times, stopping at the zero after K[63]. -/

namespace Rind.AArch64.Sha256Scalar

open VG VG.AArch64

/-- K256 includes one extra word for the final speculative load. -/
def table := Sha256Hw.table ++ [0]

/-- The register holding state word j at the start of round i. -/
def state (i j : Nat) : Reg :=
  [.x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27].getD ((j + 8 - i % 8) % 8) .x20

/-- The ring slot for message word i. -/
def msg (i : Nat) : Reg :=
  [.x3, .x4, .x5, .x6, .x7, .x8, .x9, .x10, .x11, .x12, .x13, .x14, .x15, .x0, .x1, .x2].getD
    (i % 16) .x3

/-- The preloaded constant alternates with the saved XOR of b and c. -/
def kreg (i : Nat) : Reg := if i % 2 = 0 then .x19 else .x28

/-- Register allocation at the start of a round. Logical registers
0–15 index the circular schedule, 20–27 are a–h, 19 holds K and
28 holds b XOR c. Scratch registers and the table pointer stay put. -/
def alloc (i : Nat) (r : Reg) : Reg :=
  if r.index < 16 then msg (i + r.index)
  else if 20 ≤ r.index ∧ r.index < 28 then state i (r.index - 20)
  else if r = .x19 then kreg i
  else if r = .x28 then kreg (i + 1)
  else r

def add (d n m : Reg) : Instr := .vg (.add .w d n m)
def xor (d n m : Reg) : Instr := .vg (.logic .eor .w d n m)
def rot (d n : Reg) (k : Nat) : Instr := .vg (.ror .w d n k)
def eorRot (d n m : Reg) (k : Nat) : Instr := .vg (.logicRor .eor .w d n m k)

def prologue : List Instr :=
  [.saveFrame128, .movFp, .stpFrameAt .x19 .x20 .sp 2, .stpFrameAt .x21 .x22 .sp 4,
   .stpFrameAt .x23 .x24 .sp 6, .stpFrameAt .x25 .x26 .sp 8, .stpFrameAt .x27 .x28 .sp 10,
   .subSp16, .ldpW .x20 .x21 .x0 0, .ldpW .x22 .x23 .x0 2, .ldpW .x24 .x25 .x0 4,
   .addLsl .x2 .x1 .x2 6, .ldpW .x26 .x27 .x0 6, .vg (.adrSym .x30 Sha256Hw.kName),
   .stpFrameAt .x0 .x2 .fp 12]

def head : List Instr :=
  [.ldpWPost .x3 .x4 .x1, .ldrWPost .x19 .x30, xor .x28 .x21 .x22,
   .strFrame .x .x1 .fp 14, .vg (.rev32 .x3 .x3)]

/-- Initial rounds factor the two big sigmas through a rotated XOR.
The last addition to h is delayed until after the next input load. -/
def mix (r : Reg → Reg) (tmp : Reg) : List Instr :=
  let a := r .x20; let b := r .x21; let d := r .x23
  let e := r .x24; let f := r .x25; let g := r .x26; let h := r .x27
  let k := r .x19; let p := r .x28; let t := r tmp
  [rot (r .x16) e 6, add h h k, eorRot t e e 14, .vg (.logic .and .w (r .x17) f e), .bicW k g e,
   add h h (r .x0), .vg (.logic .orr .w (r .x17) (r .x17) k), xor k a b, eorRot (r .x16) (r .x16) t 11,
   rot t a 2, add h h (r .x17), eorRot (r .x17) a a 9, add h h (r .x16), .vg (.logic .and .w p p k),
   add d d h, xor p p b, eorRot (r .x17) t (r .x17) 13, add h h p, .ldrWPost p (r .x30)]

def finish (i : Nat) : List Instr :=
  let h := state i 7
  [.vg (.rev32 (msg (i + 1)) (msg (i + 1)))] ++
  (if i % 2 = 0 ∧ i < 12 then [.ldpWPost (msg (i + 2)) (msg (i + 3)) .x1]
   else if i = 12 then [.ldpW .x1 .x2 .x1 0]
   else if i ≥ 13 then [.ldrFrame .w (msg (i + 6)) .sp ⟨(i + 2) % 4, by omega⟩] else []) ++
  [add h h .x17] ++
  (if i ≥ 10 then [.strFrame .w (msg (i + 9)) .sp ⟨(i + 1) % 4, by omega⟩] else [])

/-- Load the next pair before w1 becomes part of the message schedule.
After round 10 the scratch register comes from the spilled words. -/
def early (i : Nat) : List Instr :=
  mix (alloc i) (if i < 11 then .x3 else .x8) ++ finish i

/-- A round interleaved with the expansion of W[i+1]. -/
def lateRound (r : Reg → Reg) : List Instr :=
  let a := r .x20; let b := r .x21; let d := r .x23
  let e := r .x24; let f := r .x25; let g := r .x26; let h := r .x27
  let k := r .x19; let p := r .x28
  let t := r .x8; let u := r .x7; let v := r .x6
  let w := r .x1; let x := r .x2; let y := r .x15
  [rot (r .x16) e 6, add h h k, rot u x 7, .vg (.logic .and .w (r .x17) f e), rot v y 17,
   .bicW k g e, rot t a 2, add h h (r .x0), eorRot (r .x16) (r .x16) e 11, eorRot u u x 18,
   .vg (.logic .orr .w (r .x17) (r .x17) k), xor k a b, eorRot (r .x16) (r .x16) e 25, eorRot t t a 13,
   add h h (r .x17), .vg (.logic .and .w p p k), eorRot v v y 19, .eorLsrW u u x 3,
   add h h (r .x16), xor p p b, eorRot (r .x17) t a 22, .eorLsrW v v y 10, add w w (r .x10),
   add d d h, add h h p, .ldrWPost p (r .x30), add w w u, add h h (r .x17), add w w v]

def late (i : Nat) := lateRound (alloc i)

def step (i : Nat) : List Instr :=
  [.ldrFrame .w (msg (i + 5)) .sp ⟨(i + 1) % 4, by omega⟩,
   .strFrame .w (msg (i + 8)) .sp ⟨i % 4, by omega⟩] ++ late i

def body : List Instr := (List.range 16).flatMap step

def tail : List Instr :=
  [.ldpFrame .x0 .x2 .fp 12, .ldrFrame .x .x1 .fp 14, .vg (.subImm .x .x30 .x30 260),
   .ldpW .x3 .x4 .x0 0, .ldpW .x5 .x6 .x0 2, .vg (.addImm .x .x1 .x1 56),
   .ldpW .x7 .x8 .x0 4, add .x20 .x20 .x3, .ldpW .x9 .x10 .x0 6, add .x21 .x21 .x4,
   add .x22 .x22 .x5, add .x23 .x23 .x6, .stpW .x20 .x21 .x0 0, add .x24 .x24 .x7,
   add .x25 .x25 .x8, .stpW .x22 .x23 .x0 2, add .x26 .x26 .x9, add .x27 .x27 .x10,
   .cmpReg .x1 .x2, .stpW .x24 .x25 .x0 4, .stpW .x26 .x27 .x0 6]

def epilogue : List Instr :=
  [.ldpFrame .x19 .x20 .fp 2, .addSp16, .ldpFrame .x21 .x22 .fp 4,
   .ldpFrame .x23 .x24 .fp 6, .ldpFrame .x25 .x26 .fp 8, .ldpFrame .x27 .x28 .fp 10,
   .restoreFrame128]

def inner : Prog isa := .loop (.block body) (.vg (.nonzero .w .x19))

def block : Prog isa :=
  .seq (.block (head ++ (List.range 15).flatMap early ++ late 15)) (.seq inner (.block tail))

def prog : Prog isa :=
  .seq (.block prologue) (.seq (.loop block (.flags .ne)) (.block epilogue))

end Rind.AArch64.Sha256Scalar
