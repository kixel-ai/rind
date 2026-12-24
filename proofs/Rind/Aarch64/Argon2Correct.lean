module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Aarch64.Argon2Return
@[expose] public section

open VG VG.AArch64 Rind.AArch64.Argon2 rind.aarch64.asm
open Aeneas.Std Rind.Argon2 rind.argon2 rind.argon2.low.generic.argon2
namespace rind.aarch64.argon2

def rewind : List Ins := [.vg (.addSp .x4 0), .vg (.addSp .x5 1024), .vg (.movz .x .x7 4 0)]

theorem restart {sha : Bool} {s u : S}
    (hc : control sha u = cursor (params sha s) true 4) :
    ∃ v, run rewind u = some v ∧ control sha v = cursor (params sha s) false 0 ∧ v.vg.mem = u.vg.mem := by
  have init (a : Addr) : ptr a false 0 = a := by exact BitVec.add_zero a
  simp only [control, cursor, params, Prod.mk.injEq, ↓reduceIte] at hc
  simp +decide only [rewind, run_cons, run_nil, Rind.AArch64.exec, VG.AArch64.exec,
    Option.map_some, Option.bind_some, ↓reduceIte, Size.bits, gpr_write, mem_write,
    sp_write, others_write, v_write, Option.some.injEq, exists_eq_left', control, cursor, params,
    callee, nonvolatile, init, BitVec.add_zero, and_true]
  have keep := hc.2.2.2.2.2.2.2.2.2.2.2
  simp only [callee, nonvolatile] at keep
  rw [keep]
  simp only [hc]
  rfl

def result (x y : Argon2Block) (out : Option Argon2Block) :=
  match out with
  | none => blockG x y
  | some old => low.argon2Xor old (blockG x y)

/-- Execution of the byte-checked entry point, including all four row
pairs, all four column pairs and the scalar rider's save area. -/
theorem correct {sha x y out s} (h : Layout sha x y out s) :
    ∃ tr t, Exec I (prog sha) s tr t ∧ (invocation sha x y out).frame s t ∧
      bytes t.vg.mem (s.vg.gpr .x0) (result x y out) := by
  let p := params sha s
  let m := stage sha s
  let b := low.argon2Xor x y
  have hp := valid h
  obtain ⟨a, ea, ca, ma⟩ := start h
  have ha : Rows p sha m x y out 0 a := by
    unfold Rows
    rw [ma]
    exact ⟨ca, fun _ _ _ _ => rfl, staged h .x1 (by simp) _ h.left, staged h .x2 (by simp) _ h.right,
      ⟨h.mode, fun z hz => staged h .x0 (by simp) z (h.dst z hz)⟩,
      fun i hi => False.elim (by omega), fun i hi => False.elim (by omega)⟩
  obtain ⟨u, eu, cu, hu, _, _, _, db, df⟩ := four _ (row_body p hp sha m x y out) ha
  obtain ⟨v, ev, cv, mv⟩ := restart cu
  have hv : Cols p sha m (phase true b) (initial b out) 0 v := by
    unfold Cols
    rw [mv]
    exact ⟨cv, hu, complete db, complete df, fun i hi => False.elim (by omega)⟩
  obtain ⟨w, ew, cw, hw, _, _, dw⟩ := four _ (column_body p hp sha m _ _) hv
  obtain ⟨t, et, mt, sp, fp, cal⟩ := restore h cw hw
  obtain ⟨tr, e⟩ := (block ea).seq (eu.seq ((block ev).seq (ew.seq (block et))))
  refine ⟨tr, t, e, ⟨preserved_abi sp cal, fp, ?_⟩, ?_⟩
  · intro a ha
    have hs := ha (stack sha s) (by simp [stack])
    rw [mt, hw a (ha _ (by simp [p, params])) (fun e => hs (inside sha s a (.inl e)))
      (fun e => hs (inside sha s a (.inr e)))]
    exact spill_frame _ _ _ hs
  · rw [mt]
    have eq : result x y out = low.argon2Xor (phase false (phase true b)) (initial b out) := by
      cases out with
      | none => rfl
      | some old => exact (xor_swap _ _ old).symm
    rw [eq]
    exact complete dw

theorem unique {m a x y} (hx : bytes m a x) (hy : bytes m a y) : x = y := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem (by simp)
  intro i hi hi'
  have h : i < 128 := by simpa using hi
  rw [← getElem!_pos x.val i hi, ← getElem!_pos y.val i hi']
  apply UScalar.eq_of_val_eq
  exact congrArg BitVec.toNat ((hx i h).symm.trans (hy i h))

end rind.aarch64.argon2
