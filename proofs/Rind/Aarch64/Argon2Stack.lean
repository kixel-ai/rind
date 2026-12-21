module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Aarch64.Argon2Rows
public import Rind.Aarch64.Argon2Binding
@[expose] public section

open VG VG.AArch64 Rind.AArch64.Argon2 rind.aarch64.asm
open Aeneas.Std Rind.Argon2 rind.argon2 rind.argon2.low.generic.argon2
namespace rind.aarch64.argon2

def params (sha : Bool) (s : S) : Params :=
  ⟨s.vg.gpr .x0, s.vg.gpr .x1, s.vg.gpr .x2, base sha s, base sha s + 1024,
   s.vg.gpr .x3, others s.vg, s.x29, callee sha s⟩

def stack (sha : Bool) (s : S) : Region := ⟨base sha s, if sha then 2048 else 2128⟩

theorem inside (sha : Bool) (s : S) (a : Addr) :
    (Region.Contains ⟨base sha s,1024⟩ a 1 ∨ Region.Contains ⟨base sha s + 1024,1024⟩ a 1) →
      (stack sha s).Contains a 1 := by
  simp only [stack, Region.Contains]
  split <;> bv_omega

theorem valid {sha x y out s} (h : Layout sha x y out s) : Valid (params sha s) := by
  have sep (r : Reg) (hr : r ∈ [Reg.x0,.x1,.x2]) :
      Apart (base sha s) (s.vg.gpr r) ∧ Apart (base sha s + 1024) (s.vg.gpr r) :=
    ⟨fun a ha => h.separate r hr a (inside sha s a (.inl ha)),
     fun a ha => h.separate r hr a (inside sha s a (.inr ha))⟩
  refine ⟨h.inputs .x1 (by simp), h.inputs .x2 (by simp), h.output, ?_, ?_, ?_,
    (sep .x1 (by simp)).1, (sep .x2 (by simp)).1, (sep .x0 (by simp)).1,
    (sep .x1 (by simp)).2, (sep .x2 (by simp)).2, (sep .x0 (by simp)).2⟩
  · simpa [params, others] using InRegions.sub h.stack 0 1024 (by split <;> decide)
  · exact InRegions.sub h.stack 1024 1024 (by split <;> decide)
  · intro a ha hb
    simp only [Region.Contains, params] at ha hb
    bv_omega

def spillWord (s : S) (i : Nat) :=
  let g := s.vg.gpr
  [g .x19, g .x20, g .x21, g .x22, g .x23, g .x24, g .x25, g .x26, g .x27, g .x28][i]!

def stage (sha : Bool) (s : S) :=
  if sha then s.vg.mem else writes s.vg.mem (top sha s) true (spillWord s) 10

theorem spill_frame (sha : Bool) (s : S) (a : Addr) (ha : ¬ (stack sha s).Contains a 1) :
    stage sha s a = s.vg.mem a := by
  cases sha
  case true => rfl
  case false =>
    suffices ∀ i ≤ 10, writes s.vg.mem (top false s) true (spillWord s) i a = s.vg.mem a from this 10 (by decide)
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [writes, write_other, ih (by omega)]
      simp only [stack, Region.Contains, Bool.false_eq_true, ↓reduceIte, base] at ha
      simp only [offset, ↓reduceIte]
      bv_omega

theorem spill_slot (s : S) (i : Nat) (hi : i < 10) :
    wordAt (stage false s) (top false s) i = spillWord s i := by
  suffices ∀ j ≤ 10, i < j →
      wordAt (writes s.vg.mem (top false s) true (spillWord s) j) (top false s) i = spillWord s i from
    this 10 (by decide) hi
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    intro h
    rw [writes]
    by_cases e : j = i
    · subst j; exact rind.asm.read_write8 _ _ _
    · exact (distant _ _ j i (by omega) (by omega) e _).trans (ih (by omega) (by omega))

theorem staged {sha x y out s} (h : Layout sha x y out s) (r : Reg) (hr : r ∈ [Reg.x0,.x1,.x2])
    (z : Argon2Block) (hz : bytes s.vg.mem (s.vg.gpr r) z) :
    Has (stage sha s) (s.vg.gpr r) z := by
  intro i hi
  refine Eq.trans ?_ (hz _ hi)
  apply read_congr
  intro k hk
  apply spill_frame
  intro ha
  apply h.separate r hr _ ha
  exact rind.asm.contains_byte (a := s.vg.gpr r + BitVec.ofNat 64 (8*i)) (n := 8)
    (by simp [Region.Contains]; omega) hk

theorem spill_permissions {x y out s} (h : Layout false x y out s) :
    InRegions s.vg.wr (top false s) 80 := by
  have hw := InRegions.sub h.stack 2048 80 (by decide)
  simpa [base] using hw

def prologue (sha : Bool) : List Ins :=
  (if sha then [] else .subSp 80 :: spills .stp) ++
    [.subSp 2048, .vg (.addSp .x4 0), .vg (.addSp .x5 1024), .movReg .x6 .x0, .vg (.movz .x .x7 4 0)]

private def enter (sha : Bool) (s : S) : S :=
  if sha then s else
    { s with vg := setMem (({ s.vg with sp := top false s }).write .x .x7 (top false s)) (stage false s) }

private theorem save {sha x y out s} (h : Layout sha x y out s) :
    run (if sha then [] else .subSp 80 :: spills .stp) s = some (enter sha s) := by
  cases sha
  case true => rfl
  case false =>
    have hw := spill_permissions h
    change InRegions s.vg.wr (s.vg.sp - BitVec.ofNat 64 (80 : Fin 4096).val) 80 at hw
    have merge (g : VG.AArch64.State) (m m' : Mem) : setMem (setMem g m) m' = setMem g m' := rfl
    simp +decide (disch := decide) only [spills, ↓reduceIte, run_cons, run_nil, Rind.AArch64.exec,
      VG.AArch64.exec, Option.map_some, Option.bind_some, store_mem, wr_setMem, gpr_setMem, mem_setMem,
      wr_write, gpr_write, read_x, Size.bits, BitVec.setWidth_eq, sub_at hw, BitVec.add_assoc,
      merge, Option.some.injEq]
    simp only [enter, stage, Bool.false_eq_true, ↓reduceIte, writes, offset, spillWord, top, Nat.reduceMul, BitVec.add_zero]
    rfl

theorem start {sha x y out s} (h : Layout sha x y out s) :
    ∃ t, run (prologue sha) s = some t ∧ control sha t = cursor (params sha s) true 0 ∧ t.vg.mem = stage sha s := by
  have init (a : Addr) : ptr a true 0 = a := by exact BitVec.add_zero a
  unfold prologue
  suffices ∃ t, run [.subSp 2048, .vg (.addSp .x4 0), .vg (.addSp .x5 1024), .movReg .x6 .x0,
      .vg (.movz .x .x7 4 0)] (enter sha s) = some t ∧
      control sha t = cursor (params sha s) true 0 ∧ t.vg.mem = stage sha s by
    obtain ⟨t, e, he⟩ := this
    exact ⟨t, chain (save h) e, he⟩
  simp +decide only [run_cons, run_nil, Rind.AArch64.exec,
    VG.AArch64.exec, Option.map_some, Option.bind_some, Option.some.injEq, exists_eq_left',
    control, cursor, init, params, gpr_write, sp_write, BitVec.add_zero, callee, nonvolatile,
    v_write, others_write, mem_write, ↓reduceIte]
  cases sha <;> exact ⟨rfl,rfl⟩

end rind.aarch64.argon2
