module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import RindIsa.AArch64.Argon2
public import Rind.Aarch64.Asm
public import Rind.Argon2.Permutation
@[expose] public section

open Aeneas.Std
open VG VG.AArch64 Rind.AArch64.Argon2 rind.aarch64.asm
open Rind.Argon2 (blaMka permute permute_eq quartet modifiedAdd rotateXor)
namespace rind.aarch64.argon2

local notation "W" => BitVec 64
local notation "V" => BitVec 128
local notation "Line" => Rind.Argon2.State
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

private theorem narrow (a b c d : W) :
    let w := VPermOp.uzp1.eval .s4 (ofVDwords a b) (ofVDwords c d)
    vword w 0 = a.setWidth 32 ∧ vword w 1 = b.setWidth 32 ∧
    vword w 2 = c.setWidth 32 ∧ vword w 3 = d.setWidth 32 := by
  have e (x y : V) : VPermOp.uzp1.eval .s4 x y =
      ofVWords (((vword x 0).setWidth 128).setWidth 32) (((vword x 2).setWidth 128).setWidth 32)
        (((vword y 0).setWidth 128).setWidth 32) (((vword y 2).setWidth 128).setWidth 32) := rfl
  simp only [e, vword, ofVWords, ofVDwords]
  bv_decide

private theorem lanes (a b : W) :
    vdword (ofVDwords a b) 0 = a ∧ vdword (ofVDwords a b) 1 = b := by
  unfold ofVDwords vdword
  bv_decide

private theorem rev (a b : W) :
    VRevOp.rev64s.eval (ofVDwords a b) = ofVDwords (a.rotateRight 32) (b.rotateRight 32) := by
  simp only [VRevOp.eval, ofVDwords, VG.VectorCrypto.ofVBytes, VG.VectorCrypto.vbyte]
  bv_decide

private theorem across (a b c d : W) :
    ((ofVDwords c d ++ ofVDwords a b) >>> (64 : Nat)).extractLsb' 0 128 = ofVDwords b c := by
  unfold ofVDwords
  bv_decide

private theorem xor (a b c d : W) :
    ofVDwords a b ^^^ ofVDwords c d = ofVDwords (a ^^^ c) (b ^^^ d) := BitVec.xor_append

private theorem accumulate (x y z : W) :
    x + z + (y + z) = x + y + z * 2#64 := by
  rw [BitVec.mul_two, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc z,
    BitVec.add_comm z y, BitVec.add_assoc y]

private theorem double (x : W) : x <<< (1 : Fin 64).val = x * 2#64 := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  rfl

private theorem rotate (x : W) :
    (x ++ x).extractLsb' 32 64 = x.rotateRight 32 ∧
    (x ++ x).extractLsb' 24 64 = x.rotateRight 24 ∧
    (x ++ x).extractLsb' 16 64 = x.rotateRight 16 ∧
    (x ++ x).extractLsb' 63 64 = x.rotateRight 63 := by bv_decide

private theorem shift (x : W) :
    VShiftOp.sri.eval 24 64 (x <<< 40) x = x.rotateRight 24 ∧
    VShiftOp.sri.eval 16 64 (x <<< 48) x = x.rotateRight 16 ∧
    VShiftOp.sri.eval 63 64 (x <<< 1) x = x.rotateRight 63 := by
  simp only [VShiftOp.eval]
  bv_decide

abbrev Registers := V × V × V × V × V × V × V × V

def first (s : S) : Registers :=
  let f := s.vg.v
  (f .v0, f .v1, f .v2, f .v3, f .v4, f .v5, f .v6, f .v7)

def second (sha : Bool) (s : S) : Registers :=
  if sha then
    let f := s.vg.v
    (f .v16, f .v17, f .v18, f .v19, f .v20, f .v21, f .v22, f .v23)
  else
    let p := fun a b => ofVDwords (s.vg.gpr a) (s.vg.gpr b)
    (p .x8 .x9, p .x10 .x11, p .x12 .x13, p .x14 .x15,
     p .x16 .x17, p .x19 .x20, p .x21 .x22, p .x23 .x24)

def packed (l : Line) : Registers :=
  let p := fun (i : Nat) => ofVDwords l.val[i]!.bv l.val[i+1]!.bv
  (p 0, p 2, p 4, p 6, p 8, p 10, p 12, p 14)

/-- Project away the trace, which Argon2Ct treats separately. -/
def run (is : List Ins) (s : S) : Option S := (execBlock I is s).map Prod.fst

theorem run_cons (i : Ins) (is : List Ins) (s : S) :
    run (i :: is) s = (Rind.AArch64.exec i s).bind (run is) := by
  unfold run
  rw [execBlock]
  rw [show Rind.AArch64.exec i s = I.exec i s from rfl]
  cases I.exec i s <;> simp
  rfl

theorem run_nil (s : S) : run [] s = some s := rfl

private theorem read_w (g : VG.AArch64.State) (r : Reg) :
    g.read .w r = (g.gpr r).setWidth 32 := rfl

private theorem shl (n : Nat) (x y : W) : VShiftOp.shl.eval n 64 x y = y <<< n := rfl

abbrev Spills := W × W × W × W × W × W × W × W × W × W
abbrev Callee := W × V × V × V × V × V × V × V × V × Option Spills

def nonvolatile (s : S) : Spills :=
  let g := s.vg.gpr
  (g .x19, g .x20, g .x21, g .x22, g .x23, g .x24, g .x25, g .x26, g .x27, g .x28)

def callee (sha : Bool) (s : S) : Callee :=
  let f := s.vg.v
  (s.vg.gpr .x30, f .v8, f .v9, f .v10, f .v11, f .v12, f .v13,
   f .v14, f .v15, if sha then some (nonvolatile s) else none)

/-- The two live pointers to scratch, input and output pointers, mode and
counter survive every permutation along with memory and its permissions. -/
def saved (sha : Bool) (s : S) :=
  let g := s.vg.gpr
  (g .x0, g .x1, g .x2, g .x3, g .x4, g .x5, g .x6, g .x7,
   s.vg.sp, s.vg.mem, others s.vg, s.x29, callee sha s)

theorem rounds_spec (sha : Bool) (x y : Line) (s : S) (h : first s = packed x) (k : second sha s = packed y) :
    ∃ t, run (rounds sha) s = some t ∧ first t = packed (permute x) ∧ second sha t = packed (permute y) ∧ saved sha t = saved sha s := by
  have split (a b c d : W) (eq : ofVDwords a b = ofVDwords c d) : a = c ∧ b = d :=
    ⟨by simpa only [lanes] using congrArg (fun z => vdword z 0) eq,
     by simpa only [lanes] using congrArg (fun z => vdword z 1) eq⟩
  cases sha <;>
    simp only [first, second, packed, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h k
  case' false =>
    simp only [show ∀ a b c d, ofVDwords a b = ofVDwords c d ↔ a = c ∧ b = d from
      fun a b c d => ⟨split a b c d, by rintro ⟨rfl,rfl⟩; rfl⟩] at k
  all_goals
    simp +decide (maxSteps := 1000000) only [rounds, half, mix, rot, scalar, align, v, List.cons_append, List.nil_append,
      ↓reduceIte, Nat.reduceSub,
      run_cons, run_nil, Rind.AArch64.exec, VG.AArch64.exec, VOp.eval,
      Size.bits, Option.map_some, Option.bind_some, read_x, read_w, gpr_write,
      gpr_setV, v_setV, v_write, h,k, narrow, lanes,
      VArr.map2, xor, rev, shift, shl, across, rotate, Nat.reduceAdd, Nat.reduceMul,
      Option.some.injEq, exists_eq_left', first, second, packed, permute_eq, saved, callee, nonvolatile,
      sp_setV, sp_write, mem_setV, mem_write, others_setV, others_write, and_true]
    simp (disch := decide) only [← BitVec.mul_two, double, accumulate, Rind.Argon2.line,
      Aeneas.Std.Array.make_val, List.getElem!_cons_zero, List.getElem!_cons_nzero',
      Nat.reduceSub, quartet, modifiedAdd, rotateXor, blaMka,
      show (32#u32).val = 32 from rfl, show (24#u32).val = 24 from rfl,
      show (16#u32).val = 16 from rfl, show (63#u32).val = 63 from rfl,
      show (2 : W) = 2#64 from rfl, and_self]

end rind.aarch64.argon2
