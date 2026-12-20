/-
Copyright (c) Individual contributors.
SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause
-/
module
public import RindIsa.AArch64.Sha256Hw
@[expose] public section

/-! Four interleaved SHA-256 streams. Each lane owns its two chaining
vectors, four rotating schedule vectors and one temporary. All lanes read
v28 and reuse v29 for the sum of schedule words and round constants. -/
namespace Rind.AArch64.Sha256x4
open VG VG.AArch64

abbrev kName := Sha256Hw.kName
abbrev table := Sha256Hw.table
open Sha256Hw (vop)

structure Lane where
  ptr : Reg
  a : VReg
  e : VReg
  temp : VReg
  w : Fin 4 → VReg

def LaneRegs : Fin 4 → Lane
  | 0 => ⟨.x1, .v0, .v1, .v24, fun i => match i with
    | 0 => .v2 | 1 => .v3 | 2 => .v4 | 3 => .v5⟩
  | 1 => ⟨.x2, .v6, .v7, .v25, fun i => match i with
    | 0 => .v8 | 1 => .v9 | 2 => .v10 | 3 => .v11⟩
  | 2 => ⟨.x3, .v12, .v13, .v26, fun i => match i with
    | 0 => .v14 | 1 => .v15 | 2 => .v16 | 3 => .v17⟩
  | 3 => ⟨.x4, .v18, .v19, .v27, fun i => match i with
    | 0 => .v20 | 1 => .v21 | 2 => .v22 | 3 => .v23⟩

def lanes : List (Fin 4) := [0, 1, 2, 3]

def Lane.msg (r : Lane) (i : Nat) := r.w ⟨i % 4, Nat.mod_lt _ (by decide)⟩

def laneGroup (sched : Bool) (a e t m n p q k z : VReg) : List Instr :=
  [vop (.add .s4 z m k)] ++ (if sched then [vop (.sha256su0 m n)] else []) ++
  [vop (.mov t a), vop (.sha256h a e z), vop (.sha256h2 e t z)] ++
  (if sched then [vop (.sha256su1 m p q)] else [])

def rounds (i : Nat) (l : Fin 4) : List Instr :=
  let r := LaneRegs l
  laneGroup (decide (i < 12)) r.a r.e r.temp (r.msg i) (r.msg (i+1)) (r.msg (i+2)) (r.msg (i+3)) .v28 .v29

def group (i : Nat) : List Instr := [.ldrQPost .v28 .x16 16] ++ lanes.flatMap (rounds i)

def loadLane (r : Lane) (off : Nat) : List Instr :=
  [.ldrQPost (r.w 0) r.ptr 16, .ldrQPost (r.w 1) r.ptr 16,
   .ldrQPost (r.w 2) r.ptr 16, .ldrQPost (r.w 3) r.ptr 16,
   vop (.rev .rev32b (r.w 0) (r.w 0)), vop (.rev .rev32b (r.w 1) (r.w 1)),
   vop (.rev .rev32b (r.w 2) (r.w 2)), vop (.rev .rev32b (r.w 3) (r.w 3)),
   .vg (.ldrq r.a .x0 off), .vg (.ldrq r.e .x0 (off+16))]

def feedLane (r : Lane) (off : Nat) : List Instr :=
  [.vg (.ldrq r.temp .x0 off), vop (.add .s4 r.a r.a r.temp),
   .vg (.ldrq r.temp .x0 (off+16)), vop (.add .s4 r.e r.e r.temp),
   .vg (.strq r.a .x0 off), .vg (.strq r.e .x0 (off+16))]

def load (l : Fin 4) := loadLane (LaneRegs l) (32*l.val)
def feed (l : Fin 4) := feedLane (LaneRegs l) (32*l.val)

def body : List Instr :=
  lanes.flatMap load ++ (List.range 16).flatMap group ++ lanes.flatMap feed ++
    [.vg (.subImm .x .x16 .x16 256), .vg (.subImm .x .x5 .x5 1)]

def prologue : List Instr :=
  [.stpDPre .v8 .v9 64, .stpD .v10 .v11 16, .stpD .v12 .v13 32, .stpD .v14 .v15 48,
   .vg (.adrSym .x16 kName)]

def epilogue : List Instr :=
  [.ldpD .v14 .v15 48, .ldpD .v12 .v13 32, .ldpD .v10 .v11 16, .ldpDPost .v8 .v9 64]

def prog : Prog isa :=
  .seq (.block prologue) (.seq (.loop (.block body) (.vg (.nonzero .x .x5))) (.block epilogue))

end Rind.AArch64.Sha256x4
