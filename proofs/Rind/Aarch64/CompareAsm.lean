module
public import Rind.Aarch64.Asm
public import Rind.Aarch64.RegisterFrame
public import RindIsa.AArch64.Compare
@[expose] public section

/-! The inline 16-byte comparison in `low::aarch64::cpu`. -/

open VG VG.AArch64 Rind.AArch64.Compare rind.aarch64.asm
namespace rind.aarch64.compare

def witness : S where
  vg := { gpr := fun _ => 0, sp := 0, mem := fun _ => 0, rd := [], wr := [] }
  x29 := 0

structure FixedPre (_ : S) : Prop

structure FixedPost (s s' : S) : Prop where
  frame : registers.Frame s s' [] [.x0, .x1]
  equal : (s'.vg.gpr .x0).toNat = 0 ↔
    (s.vg.gpr .x0).toNat = (s.vg.gpr .x2).toNat ∧ (s.vg.gpr .x1).toNat = (s.vg.gpr .x3).toNat

theorem run_block {is : List Ins} {s u : S} {t : List Leak} {P : S → Prop}
    (e : execBlock I is s = some (u, t)) (post : P u) :
    ∃ u, Exec I (.block is) s t u ∧ P u := ⟨_, .block e, post⟩

theorem nat_zero {w : Nat} (x : BitVec w) : x.toNat = 0 ↔ x = 0#w :=
  (BitVec.toNat_eq (x := x) (y := 0#w)).symm

theorem fixed_run (s : S) : ∃ s', Exec I fixed s [] s' ∧ FixedPost s s' := by
  unfold fixed
  apply run_block
  · rw [execBlock_acc]
    a64_run [BitVec.setWidth_eq]
    rfl
  · refine ⟨⟨fun _ _ => rfl, fun r hr => ?_, rfl, rfl⟩, ?_⟩
    · simp at hr
      simp [hr]
    · simp only [gpr_write, ↓reduceIte, nat_zero, BitVec.or_eq_zero_iff,
        BitVec.xor_eq_zero_iff, ← BitVec.toNat_eq]

/-- Register-only equality preserves flags and has an empty trace. -/
theorem ct_compare_16_correct :
    (∀ s, FixedPre s → ∃ t s', Exec I fixed s t s' ∧ FixedPost s s') ∧
      ConstantTime I FixedPre (fun _ _ => True) fixed ∧ ∃ s, FixedPre s := by
  refine ⟨fun s _ => ⟨[], fixed_run s⟩, ?_, witness, ⟨⟩⟩
  intro s₁ s₂ _ _ _ _ _ _ _ x₁ x₂
  obtain ⟨_, y₁, _⟩ := fixed_run s₁
  obtain ⟨_, y₂, _⟩ := fixed_run s₂
  exact (exec_det x₁ y₁).1.trans (exec_det x₂ y₂).1.symm

end rind.aarch64.compare
