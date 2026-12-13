module
public import ArmPilot.Relation
public import ArmPilot.Scope

/-!
Each legal instance can actually execute, including every scaled offset.
The EL0 relation and successful-execution premise admit the same witness.
-/

public section
namespace ArmPilot
open VG.AArch64

private def zero : State :=
  { gpr := fun _ => 0, sp := 0, mem := fun _ => 0, rd := [⟨0, 32768⟩], wr := [] }

private def machine (vl : VL) : Machine :=
  { x := fun _ => 0, sp := 0, pc := 0, nzcv := 0, dit := false, vl,
    z := fun _ => 0, mem := fun _ => 0 }

private theorem load_ok (sz : Size) (t n : Reg) (off : Nat)
    (h : off % sz.bytes = 0 ∧ off / sz.bytes < 4096) :
    ∃ s, exec (.ldr sz t n off) zero = some s := by
  have h' : off < 4096 * sz.bytes := by cases sz <;> simp [Size.bytes] at * <;> omega
  have ok : VG.InRegions (zero.rd ++ zero.wr) (zero.gpr n + BitVec.ofNat 64 off) sz.bytes := by
    refine ⟨⟨0, 32768⟩, by simp [zero], ?_⟩
    simp [VG.Region.Contains, zero, BitVec.toNat_ofNat]
    cases sz <;> simp [Size.bytes] at * <;> omega
  simp only [exec, addr, ite_eq_left (And.intro h.1 h'), Option.bind_some, State.load, ite_eq_left ok]
  exact ⟨_, rfl⟩

theorem succeeds (i : Instr) (vl : VL) (hc : covered i) (hl : Legal i) :
    ∃ s a t, Related s a ∧ a.pc = 0 ∧ a.sp = 0 ∧ a.vl = vl ∧ exec i s = some t := by
  suffices ∃ t, exec i zero = some t by
    obtain ⟨t, ht⟩ := this
    exact ⟨zero, machine vl, t, ⟨fun _ => rfl, rfl, rfl, rfl, fun _ => by simp [machine, zero], rfl⟩, rfl, rfl, rfl, ht⟩
  unfold covered at hc
  split at hc
  · simp only [Legal] at hl
    simp [exec, hl]
  · exact ⟨_, rfl⟩
  · exact load_ok _ _ _ _ hl
  · exact ⟨_, rfl⟩
  · simp only [Legal] at hl
    simp [exec, VOp.eval, hl]
  · contradiction

end ArmPilot
