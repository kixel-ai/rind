module
public import Rind.X86_64.Kraken.State
public import Rind.X86_64.Kraken.Alu

public section
namespace Rind.X86_64.Ground

theorem mov (d r : Gpr) : Refines (.mov d (.reg r))
    (.regular .W64 .W64 (.mov (.reg (g d)) (.reg (g r)))) := by
  intro s t k h e
  change some (s.setReg d (s.gpr r)) = some t at e
  obtain rfl := Option.some.inj e
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, Operation.interp, Operand.interp,
    RegOrMem.interp, MachineData.set, h.read64, true_and]
  exact ⟨rfl, rfl, h.write d _⟩

theorem mov32 (d r : Gpr) : Refines (.mov32 d (.reg r))
    (.regular .W64 .W32 (.mov (.reg (g d .W32)) (.reg (g r .W32)))) := by
  intro s t k h e
  change some (s.setReg32 d ((s.gpr r).setWidth 32)) = some t at e
  obtain rfl := Option.some.inj e
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, Operation.interp, Operand.interp,
    RegOrMem.interp, MachineData.set, h.read, true_and]
  exact ⟨rfl, rfl, h.write d _⟩

theorem movImm64 (d : Gpr) (v : BitVec 64) : Refines (.movImm64 d v)
    (.regular .W64 .W64 (.mov (.reg (g d)) (.imm (.int64 (.ofBitVec v))))) := by
  intro s t k h e
  change some (s.setReg d v) = some t at e
  obtain rfl := Option.some.inj e
  exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl, rfl, h.write d v⟩⟩

theorem movImm (d : Gpr) (v : BitVec 32) : Refines (.mov d (.imm v))
    (.regular .W64 .W64 (.mov (.reg (g d)) (.imm (.int64 (.ofBitVec (v.signExtend 64)))))) := by
  intro s t k h e
  exact movImm64 d (v.signExtend 64) h e

theorem movImm32 (d : Gpr) (v : BitVec 32) : Refines (.mov32 d (.imm v))
    (.regular .W64 .W32 (.mov (.reg (g d .W32)) (.imm (.int64 (.ofBitVec (v.setWidth 64)))))) := by
  intro s t k h e
  change some (s.setReg32 d v) = some t at e
  obtain rfl := Option.some.inj e
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp [Instr.interp, Kraken.Effects.All, Operation.interp, Operand.interp, ConstExpr.interp!,
    MachineData.set, BitVec.truncate]
  exact ⟨rfl, rfl, h.write d (v.setWidth 64)⟩

theorem movzx8Reg (d r : Gpr) : RindRefines (.movzx8Reg d r)
    (.regular .W64 .W32 (.movzx (.reg (g d .W32)) (.reg (g r .W8)))) := by
  intro s t k h e
  simp only [exec] at e
  split at e <;> cases e
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, Operation.interp, RegOrMem.interp,
    MachineData.set, h.read, true_and]
  refine ⟨rfl, rfl, ?_⟩
  have eq : (((s.vg.gpr r).setWidth 8).setWidth 32).setWidth 64 =
      ((s.vg.gpr r).setWidth 8).setWidth 64 := by simp
  exact eq ▸ h.write d ((((s.vg.gpr r).setWidth 8).setWidth 32).setWidth 64)

theorem notReg (d : Gpr) : RindRefines (.notReg d)
    (.regular .W64 .W64 (.not (.reg (g d)))) := by
  intro s t k h e
  simp only [exec] at e
  split at e <;> cases e
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, Operation.interp, RegOrMem.interp,
    MachineData.set, h.read64, true_and]
  exact ⟨rfl, rfl, h.write d _⟩

theorem negFlags (a : BitVec 64) :
    (a != 0) = decide (a ≠ 0) ∧
    VG.X86_64.subOverflow 0 a (0 - a) = ((0 - a).signed != -a.signed) := by
  have fs := subFlags (w := 64) (by right; rfl) 0 a false
  simp [Bool.toNat] at fs
  constructor
  · apply Bool.eq_iff_iff.mpr
    simp
  · have fso := fs.2.symm
    change VG.X86_64.subOverflow 0 a (-a) = ((-a).signed != (0 : Int) - a.signed) at fso
    simpa using fso

theorem neg (d : Gpr) : RindRefines (.neg d)
    (.regular .W64 .W64 (.neg (.reg (g d)))) := by
  intro s t k h e
  simp only [exec] at e
  obtain rfl := Option.some.inj e
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, Operation.interp, RegOrMem.interp,
    MachineData.set, h.read64, true_and]
  have flags := negFlags (s.vg.gpr d)
  rw [flags.1, flags.2]
  exact ⟨rfl, rfl, ((h.flags _ _ _) _).write d _⟩

theorem xchg (a b : Gpr) : RindRefines (.xchg a b)
    (.regular .W64 .W64 (.xchg (.reg (g b)) (g a))) := by
  intro s t k h e
  simp only [exec] at e
  split at e <;> cases e
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, Operation.interp, RegOrMem.interp,
    MachineData.set, h.read64, true_and]
  have swap : (s.vg.setReg a (s.vg.gpr b)).setReg b (s.vg.gpr a) =
      (s.vg.setReg b (s.vg.gpr a)).setReg a (s.vg.gpr b) := by
    unfold VG.X86_64.State.setReg
    congr 1
    funext r
    split <;> split <;> simp_all
  refine ⟨rfl, rfl, ?_⟩
  rw [swap]
  exact (h.write b _).write a _

theorem shiftx (op : VG.X86_64.ShiftxOp) (d r c : Gpr) : Refines (.shiftx op d r c)
    (.regular .W64 .W64 (match op with
      | .shlx => .shlx (g d) (.reg (g r)) (g c)
      | .shrx => .shrx (g d) (.reg (g r)) (g c))) := by
  intro s t k h e
  change some (VG.X86_64.execShiftx op d r c s) = some t at e
  obtain rfl := Option.some.inj e
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  have mask (n : Nat) : n &&& 63 = n % 64 := Nat.and_two_pow_sub_one_eq_mod n 6
  cases op <;>
    simp only [Instr.interp, Kraken.Effects.All, Operation.interp, RegOrMem.interp, h.read64,
      mask, true_and] <;>
    exact ⟨rfl, rfl, h.write d _⟩

theorem bswap (d : Gpr) : Refines (.bswap d) (.regular .W64 .W64 (.bswap (g d))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, Operation.interp, h.read64, true_and]
  exact ⟨rfl, rfl, h.write d _⟩

theorem bswap32 (d : Gpr) :
    Refines (.bswap32 d) (.regular .W64 .W32 (.bswap (g d .W32))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, Operation.interp, h.read, true_and]
  exact ⟨rfl, rfl, h.write d _⟩

theorem rorx (d r : Gpr) (n : Nat) : Refines (.rorx d r n)
    (.regular .W64 .W64 (.rorx (g d) (.reg (g r)) (.int64 (.ofNat n)))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.execRorx] at e
  split at e <;> cases e
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  have mask : (((Int64.ofNat n).toBitVec.take 8).toNat &&& 63) = n := by
    rw [Nat.and_two_pow_sub_one_eq_mod _ 6]
    simp [BitVec.take]
    omega
  simp only [Instr.interp, Kraken.Effects.All, Operation.interp, RegOrMem.interp,
    ConstExpr.interp!, h.read64, mask, true_and]
  exact ⟨rfl, rfl, h.write d _⟩

theorem rorx32 (d r : Gpr) (n : Nat) : Refines (.rorx32 d r n)
    (.regular .W64 .W32 (.rorx (g d .W32) (.reg (g r .W32)) (.int64 (.ofNat n)))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.execRorx32] at e
  split at e <;> cases e
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  have mask : (((Int64.ofNat n).toBitVec.take 8).toNat &&& 31) = n := by
    rw [Nat.and_two_pow_sub_one_eq_mod _ 5]
    simp [BitVec.take]
    omega
  simp only [Instr.interp, Kraken.Effects.All, Operation.interp, RegOrMem.interp,
    ConstExpr.interp!, h.read, mask, true_and]
  exact ⟨rfl, rfl, h.write d _⟩

private theorem count (x : BitVec 64) (n : Nat) :
    (List.range n).countP x.getLsbD = x.cpopNatRec n 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih, BitVec.cpopNatRec_succ,
      BitVec.cpopNatRec_eq (acc := 0 + _)]
    cases h : x.getLsbD n <;> simp [h]

private theorem count_zero (x : BitVec 64) : (x == 0) = (x.cpop == 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · rintro rfl
    exact BitVec.cpop_zero
  · intro e
    have h := congrArg BitVec.toNat e
    have bound := x.cpopNatRec_zero_le 64
    change x.cpopNatRec 64 0 % 2^64 = 0 at h
    rw [Nat.mod_eq_of_lt (by omega), ← count] at h
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i hi
    simpa using List.countP_eq_zero.mp h i (List.mem_range.mpr hi)

theorem popcnt (d r : Gpr) : Refines (.popcnt d r)
    (.regular .W64 .W64 (.popcnt (g d) (.reg (g r)))) := by
  intro s t k h e
  simp only [VG.X86_64.exec, VG.X86_64.execPopcnt, count, Option.some.injEq] at e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  intro _ p
  simp only [Instr.interp, Kraken.Effects.All, Operation.interp, RegOrMem.interp, h.read64, true_and]
  let a := s.gpr r
  have sign : a.cpop.msb = false := by
    have := a.toNat_cpop_le
    rw [BitVec.msb_eq_decide, decide_eq_false_iff_not]
    omega
  refine ⟨rfl, rfl, ?_⟩
  exact { h.write d a.cpop with
    cf := fun _ eq => Option.some.inj eq
    of := fun _ eq => Option.some.inj eq
    zf := fun _ eq => (count_zero a).trans (Option.some.inj eq)
    sf := fun _ eq => sign.symm.trans (Option.some.inj eq) }

end Rind.X86_64.Ground
