module
public import ArmPilot.Pair
import Std.Tactic.BVDecide

public section
namespace ArmPilot
open VG.AArch64

/-- Rind's scaled Fin 64 offset encodes the same STP Q as VG's byte offset. -/
theorem stpQ_refines (t u : VReg) (n : Reg) (k : Fin 64) :
    RindRefines execute (.stpQ t u n k) := by
  have bound : 16 * k.val % 16 = 0 ∧ 16 * k.val ≤ 1008 := by omega
  obtain ⟨w, enc, run⟩ := (quad_store t u n (16 * k.val) bound).rind
  refine ⟨w, ?_, ?_⟩
  · change (Instr.stpq t u n (16 * k.val)).encode = _ at enc
    simp only [Instr.encode, ite_eq_left bound] at enc
    have h : (↑(16 * k.val : Nat) : Int) % 16 = 0 ∧
        -1024 ≤ (↑(16 * k.val : Nat) : Int) ∧ (↑(16 * k.val : Nat) : Int) < 1024 := by omega
    simp only [Rind.AArch64.Instr.encode, Rind.AArch64.Instr.encode.qpair, ite_eq_left h,
      show (((↑(16 * k.val : Nat) : Int) / 16) % 128).toNat = 16 * k.val / 16 by omega,
      Nat.shiftLeft_eq]
    exact enc
  intro s a b rel _ ok
  apply run s a b rel trivial
  simp only [Rind.AArch64.exec, exec, ite_eq_left bound]
  exact ok

private theorem negW_word (d m : Reg) :
    RindDecodes (.negW d m) (.sub (reg d) 31 0 (reg m) 0 0 1 0) := by
  have := reg_lt d
  have := reg_lt m
  simp [RindDecodes, Rind.AArch64.Instr.encode, Nat.shiftLeft_eq]
  apply pack
  · repeat' first | apply Nat.or_lt_two_pow | omega
  · simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr]
    simp [dispatch, ite_eq_iff, reg]
    bv_decide

theorem negW_refines (d m : Reg) : RindRefines execute (.negW d m) := by
  apply (negW_word d m).refines rfl
  intro s a t h ok
  simp only [Rind.AArch64.exec, Option.some.injEq] at ok
  subst t
  refine ⟨_, ?_, liftResult h (h.write .w d (-(s.vg.read .w m)))⟩
  simp only [execute, run, decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg,
    execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, ShiftReg, reg_nat, X_read, X_set, normal]
  change some (a.writeX d.index ((AddWithCarry 0
    (~~~(((a.x m.index).setWidth 32) <<< 0)) 1).1.setWidth 64)) = _
  rw [minus]
  simp [h.gpr, State.read, Size.bits]

end ArmPilot
