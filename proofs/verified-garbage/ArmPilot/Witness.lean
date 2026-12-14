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
  { gpr := fun _ => 0, sp := 0, mem := fun _ => 0, rd := [], wr := [⟨0, 32768⟩] }

private def machine (vl : VL) : Machine :=
  { x := fun _ => 0, sp := 0, pc := 0, nzcv := 0, dit := false, vl,
    z := fun _ => 0, mem := fun _ => 0 }

private theorem memory_ok (sz : Size) (t n : Reg) (off : Nat)
    (h : off % sz.bytes = 0 ∧ off / sz.bytes < 4096) :
    (∃ s, exec (.ldr sz t n off) zero = some s) ∧ (∃ s, exec (.str sz t n off) zero = some s) := by
  have h' : off < 4096 * sz.bytes := by cases sz <;> simp [Size.bytes] at * <;> omega
  have ok : VG.InRegions (zero.rd ++ zero.wr) (zero.gpr n + BitVec.ofNat 64 off) sz.bytes := by
    refine ⟨⟨0, 32768⟩, by simp [zero], ?_⟩
    simp [VG.Region.Contains, zero, BitVec.toNat_ofNat]
    cases sz <;> simp [Size.bytes] at * <;> omega
  have wr : VG.InRegions zero.wr (zero.gpr n + BitVec.ofNat 64 off) sz.bytes := ok
  simp only [exec, addr, ite_eq_left (And.intro h.1 h'), Option.bind_some, State.load,
    State.store, ite_eq_left ok, ite_eq_left wr]
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

private theorem stack_ok (t : Reg) (off : Nat) (h : off % 8 = 0 ∧ off / 8 < 4096) :
    (∃ s, exec (.ldrSp t off) zero = some s) ∧ (∃ s, exec (.strSp t off) zero = some s) := by
  have enc : off % 8 = 0 ∧ off < 32768 := by omega
  have wr : VG.InRegions zero.wr (zero.sp + BitVec.ofNat 64 off) 8 := by
    refine ⟨⟨0, 32768⟩, by simp [zero], ?_⟩
    simp [VG.Region.Contains, zero, BitVec.toNat_ofNat]
    omega
  have rd : VG.InRegions (zero.rd ++ zero.wr) (zero.sp + BitVec.ofNat 64 off) 8 := wr
  simp only [exec, ite_eq_left enc, State.load, State.store, ite_eq_left rd, ite_eq_left wr]
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

private theorem zero_related (vl : VL) : Related zero (machine vl) :=
  ⟨fun _ => rfl, rfl, rfl, rfl, fun _ => by simp [machine, zero], rfl⟩

theorem succeeds (i : Instr) (vl : VL) (hc : covered i) (hl : Legal i) :
    ∃ s a t, Related s a ∧ a.pc = 0 ∧ a.sp = 0 ∧ a.vl = vl ∧ exec i s = some t := by
  suffices ∃ t, exec i zero = some t by
    obtain ⟨t, ht⟩ := this
    exact ⟨zero, machine vl, t, zero_related vl, rfl, rfl, rfl, ht⟩
  unfold covered at hc
  split at hc <;> first
    | contradiction
    | exact ⟨_, rfl⟩
    | exact (memory_ok _ _ _ _ hl).1
    | exact (memory_ok _ _ _ _ hl).2
    | exact (stack_ok _ _ hl).1
    | exact (stack_ok _ _ hl).2
    | simp only [Legal] at hl; simp [exec, VOp.eval, hl]

theorem rindSucceeds (i : Rind.AArch64.Instr) (vl : VL) (hc : rindCovered i) (hl : RindLegal i) :
    ∃ s a t, RindRelated s a ∧ a.pc = 0 ∧ a.sp = 0 ∧ a.vl = vl ∧ Rind.AArch64.exec i s = some t := by
  refine ⟨⟨zero, 0⟩, machine vl, ?_⟩
  suffices ∃ t, Rind.AArch64.exec i ⟨zero, 0⟩ = some t by
    obtain ⟨t, ht⟩ := this
    exact ⟨t, ⟨zero_related vl, rfl⟩, rfl, rfl, rfl, ht⟩
  unfold rindCovered at hc
  split at hc <;> first
    | contradiction
    | exact ⟨_, rfl⟩
    | simp only [RindLegal] at hl; simp [Rind.AArch64.exec, hl]

theorem frameSucceeds (i : Instr) (vl : VL) (hc : frame i) (hl : Legal i) :
    ∃ s a t, Related s a ∧ a.sp.toNat % 16 = 0 ∧ a.vl = vl ∧
      (push i s = some t ∨ pop i s s = some t) := by
  let start (n : Nat) : State := { zero with sp := 4096, wr := [⟨4096, n⟩] }
  let a := { machine vl with sp := 4096 }
  have aligned : a.sp.toNat % 16 = 0 := by change (4096 : BitVec 64).toNat % 16 = 0; decide
  have h (n) : Related (start n) a := by
    have r := zero_related vl
    exact ⟨r.gpr, rfl, r.nzcv, r.dit, r.low, r.mem⟩
  unfold frame at hc
  split at hc
  · exact ⟨_, a, _, h 16, aligned, rfl, .inl rfl⟩
  · exact ⟨_, a, _, h 16, aligned, rfl, .inr rfl⟩
  · rename_i n
    simp only [Legal] at hl
    have ok : 0 < n ∧ n < 4096 ∧ n % 16 = 0 ∧ n ≤ (start 16).sp.toNat :=
      ⟨hl.1, hl.2.1, hl.2.2, Nat.le_of_lt hl.2.1⟩
    have done : ∃ t, push (.alloc n) (start 16) = some t := by
      rw [push, ite_eq_left ok]
      exact ⟨_, rfl⟩
    obtain ⟨t, ht⟩ := done
    exact ⟨_, a, t, h 16, aligned, rfl, .inl ht⟩
  · rename_i n
    simp only [Legal] at hl
    have done : ∃ t, pop (.free n) (start n) (start n) = some t := by
      rw [pop, ite_eq_left ⟨hl.1, hl.2.1, hl.2.2, rfl, rfl, rfl⟩]
      exact ⟨_, rfl⟩
    obtain ⟨t, ht⟩ := done
    exact ⟨_, a, t, h n, aligned, rfl, .inr ht⟩
  · contradiction

end ArmPilot
