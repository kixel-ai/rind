module

public import VerifiedGarbage.Proof.Framework.AArch64.Const64
public import VerifiedGarbage.Proof.Ed25519.AArch64.Step
import VerifiedGarbage.Proof.Framework.AArch64.RegUpd
import VerifiedGarbage.Proof.Framework.AArch64.Exec
import VerifiedGarbage.Proof.Framework.Offset
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.TacticTemplate
import VerifiedGarbage.Spec.Weierstrass
import VerifiedGarbage.Proof.Ed25519.Word64
import VerifiedGarbage.Proof.Mont.Words

/-!
# Montgomery arithmetic on AArch64: the small blocks of a round

Each run symbolically once, for any registers: a register cleared
(`movz0_ok`) and a constant built (`const64_ok`).
-/

@[expose] public section

namespace VG.Proof.Mont.AArch64

open VG VG.AArch64 VG.Impl.Mont VG.Impl.Mont.AArch64 VG.Proof.Mont
open VG.Proof.Ed25519.AArch64 (Keeps Keeps.trans Keeps.mono read_x)
open VG.Proof.Ed25519 (Word64.addCarry Word64.carryOut Word64.addCarry_value)

/-- `r = 0`. -/
theorem movz0_ok (s : State) (r : Reg) :
    WP isa (.block [.movz .x r 0 0]) s fun s' => s'.gpr r = 0 ∧ Keeps [r] s s' := by
  apply WP.of_runBlock
  simp only [runBlock_cons, runStep_some, runBlock_nil, exec, show 16 * 0 < Size.x.bits by decide,
    ite_true, RegUpd.gpr_write_self, Option.some.injEq, exists_eq_left']
  refine ⟨by decide, fun q hq => ?_, rfl, rfl, rfl, rfl⟩
  simp only [List.mem_singleton] at hq
  exact RegUpd.gpr_write_of_ne _ _ _ hq

/-- `r = v`. -/
theorem const64_ok (s : State) (r : Reg) (v : BitVec 64) :
    WP isa (.block (const64 r v)) s fun t => t.gpr r = v ∧ Keeps [r] s t := by
  refine WP.mono (const64_run s r v) fun t e => ?_
  subst e
  refine ⟨RegUpd.gpr_write_self _ _ _ _, fun q hq => ?_, rfl, rfl, rfl, rfl⟩
  simp only [List.mem_singleton] at hq
  exact RegUpd.gpr_write_of_ne _ _ _ hq

/-- `r = v`. -/
theorem constShort_ok (s : State) (r : Reg) (v : BitVec 64) :
    WP isa (.block (constShort r v)) s fun t => t.gpr r = v ∧ Keeps [r] s t := by
  refine WP.mono (constShort_run s r v) fun t e => ?_
  subst e
  refine ⟨RegUpd.gpr_write_self _ _ _ _, fun q hq => ?_, rfl, rfl, rfl, rfl⟩
  simp only [List.mem_singleton] at hq
  exact RegUpd.gpr_write_of_ne _ _ _ hq

/-- `const64`'s instructions are `movz`s and `movk`s to `r`, at least one. -/
theorem const64_cases (r : Reg) (v : BitVec 64) : ∀ i ∈ const64 r v,
    (∃ a k, i = .movz .x r a k) ∨ ∃ a k, i = .movk .x r a k := by
  have hk : ∀ k, ∀ i ∈ movkNz r v k, ∃ a k, i = .movk .x r a k := fun k i hi => by
    unfold movkNz at hi
    split at hi
    · exact absurd hi List.not_mem_nil
    · exact ⟨_, _, List.mem_singleton.mp hi⟩
  intro i hi
  unfold const64 at hi
  split at hi
  · simp only [List.mem_cons, List.mem_append] at hi
    rcases hi with h | (h | h) | h
    · exact .inl ⟨_, _, h⟩
    all_goals exact .inr (hk _ _ h)
  split at hi
  · simp only [List.mem_cons, List.mem_append] at hi
    rcases hi with h | h | h
    · exact .inl ⟨_, _, h⟩
    all_goals exact .inr (hk _ _ h)
  split at hi
  · simp only [List.mem_cons] at hi
    rcases hi with h | h
    · exact .inl ⟨_, _, h⟩
    · exact .inr (hk _ _ h)
  · exact .inl ⟨_, _, List.mem_singleton.mp hi⟩

theorem const64_ne_nil (r : Reg) (v : BitVec 64) : const64 r v ≠ [] := by
  unfold const64
  split
  · exact List.cons_ne_nil _ _
  split
  · exact List.cons_ne_nil _ _
  split
  · exact List.cons_ne_nil _ _
  · exact List.cons_ne_nil _ _

end VG.Proof.Mont.AArch64
