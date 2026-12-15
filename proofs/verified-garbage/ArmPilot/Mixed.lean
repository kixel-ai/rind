module
public import ArmPilot.Data
public import ArmPilot.MixedWords

public section
namespace ArmPilot
open VG.AArch64

theorem adds_lsl (d n m : Reg) (sh : Fin 64) : RindRefines execute (.addsLsl d n m sh) := by
  apply (mixed_words d n m sh .eq).1.refines rfl
  intro s a t h ok
  simp only [Rind.AArch64.exec, Option.some.injEq] at ok
  subst t
  refine ⟨_, ?_, liftResult h (h.withCarry .x d (s.vg.gpr n) (s.vg.gpr m <<< sh.val) false)⟩
  have hs : (BitVec.ofNat 6 sh.val).toNat = sh.val := Nat.mod_eq_of_lt sh.isLt
  simp only [execute, run, decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg,
    execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, ShiftReg, reg_nat, X_read, X_set, normal,
    ← h.gpr, hs]
  rfl

theorem constants (d : Reg) (imm : BitVec 16) (len : Fin 63) (rot : Fin 64) :
    RindRefines execute (.movn d imm) ∧ RindRefines execute (.movMask d len rot) := by
  obtain ⟨wn, wm⟩ := constant_words d imm len rot
  refine ⟨wn.refines rfl ?_, wm.refines rfl ?_⟩
  all_goals
    intro s a t h ok
    simp only [Rind.AArch64.exec, Option.some.injEq] at ok
    subst t
    refine ⟨_, ?_, liftResult h (h.write .x d _)⟩
  · simp only [execute, run, decode_movk_aarch64_instrs_integer_ins_ext_insert_movewide,
      execute_aarch64_instrs_integer_ins_ext_insert_movewide, reg_nat, X_set, normal]
    change some (a.writeX d.index ((~~~(0#64 ||| (imm.setWidth 64 <<< 0))).setWidth 64)) = _
    simp
  · have hs : (BitVec.ofNat 6 len.val).toNat = len.val := Nat.mod_eq_of_lt (by omega)
    have hr : (BitVec.ofNat 6 rot.val).toNat = rot.val := Nat.mod_eq_of_lt rot.isLt
    have ne : (len.val == 63) = false := by simp; omega
    simp only [execute, run, decode_and_log_imm_aarch64_instrs_integer_logical_immediate, reg_nat, DecodeBitMasks,
      execute_aarch64_instrs_integer_logical_immediate, hs, hr, X_read, X_set, normal,
      show ((1 : BitVec 1) == 1#1) = true by decide, ↓reduceIte,
      Nat.mod_eq_of_lt (show len.val < 64 by omega), show 64 - 1 = 63 by decide, ne]
    change some (a.writeX d.index ((0#64 |||
      ROR (BitVec.ofNat 64 (2^(len.val+1)-1)) (rot.val%64)).setWidth 64)) = _
    rw [Nat.mod_eq_of_lt rot.isLt, rotate, BitVec.zero_or]
    rfl

theorem zero_select (d m : Reg) (cc : CondCode) :
    RindRefines execute (.cselZeroLeft d m cc) ∧ RindRefines execute (.csetCs d) ∧
    RindRefines execute (.csetmCc d) := by
  obtain ⟨_, left, inc, inv⟩ := mixed_words d d m 0 cc
  refine ⟨left.refines rfl ?_, inc.refines rfl ?_, inv.refines rfl ?_⟩
  all_goals
    intro s a t h ok
    simp only [Rind.AArch64.exec, Option.some.injEq] at ok
    subst t
    refine ⟨_, ?_, liftResult h (h.write .x d _)⟩
    simp only [execute, run, decode_csel_aarch64_instrs_integer_conditional_select,
      execute_aarch64_instrs_integer_conditional_select, ccBits, StateT.run_bind,
      Option.bind_eq_bind, reg_nat, X_read, X_set, normal, ← h.gpr]
  · rw [condition cc s.vg a h.nzcv]
    cases cc.holds s.vg <;> rfl
  · have hc := condition .lo s.vg a h.nzcv
    change (ConditionHolds 3).run a = some (!s.vg.c, a) at hc
    rw [hc]
    cases s.vg.c <;> rfl
  · have hc := condition .hs s.vg a h.nzcv
    change (ConditionHolds 2).run a = some (s.vg.c, a) at hc
    rw [hc]
    cases s.vg.c <;> rfl

private theorem cmp_zero (s : State) (x : BitVec 64) :
    s.flagsAdd x (~~~0#64) true =
      { s with nf := x.msb, zf := decide (x = 0), c := true, vf := false } := by
  have sum : x + ~~~0#64 + BitVec.ofNat 64 true.toNat = x := by
    rw [BitVec.add_assoc, show ~~~0#64 + BitVec.ofNat 64 true.toNat = 0#64 by decide, BitVec.add_zero]
  have carry : 2^64 ≤ x.toNat + (~~~0#64).toNat + true.toNat := by
    rw [show (~~~0#64).toNat = 2^64-1 by decide]; simp
  have signed : x.toInt + (~~~0#64).toInt + (true.toNat : Int) = x.toInt := by
    rw [show (~~~0#64).toInt = -1 by decide, show (true.toNat : Int) = 1 by decide]
    omega
  simp only [State.flagsAdd, sum, signed, decide_eq_true carry, ne_eq, not_true_eq_false, decide_false]

theorem zero_carry (d n : Reg) :
    RindRefines execute (.adcZero d) ∧ RindRefines execute (.adcsZr d n) ∧
    RindRefines execute (.sbcsZr d n) ∧ RindRefines execute (.sbcZr d n) ∧
    RindRefines execute (.sbcsFlags n) ∧ RindRefines execute (.cmpZr n) := by
  obtain ⟨adc, adcs, sbcs, sbc, flagsOnly, cmp⟩ := zero_words d n
  refine ⟨adc.refines rfl ?_, adcs.refines rfl ?_, sbcs.refines rfl ?_, sbc.refines rfl ?_,
    flagsOnly.refines rfl ?_, cmp.refines rfl ?_⟩
  all_goals
    intro s a t h ok
    simp only [Rind.AArch64.exec, Option.some.injEq] at ok
    subst t
  · refine ⟨_, ?_, liftResult h (h.write .x d (BitVec.ofNat 64 s.vg.c.toNat))⟩
    simp only [execute, run, decode_adc_aarch64_instrs_integer_arithmetic_add_sub_carry,
      execute_aarch64_instrs_integer_arithmetic_add_sub_carry, reg_nat, X_set, normal]
    change some (a.writeX d.index ((AddWithCarry 0#64 0#64 (a.nzcv.extractLsb' 1 1)).1.setWidth 64)) = _
    rw [h.carryBit, carry_sum, BitVec.add_zero, BitVec.zero_add]
  · refine ⟨_, ?_, liftResult h (h.withCarry .x d (s.vg.gpr n) 0 s.vg.c)⟩
    simp only [execute, run, decode_adc_aarch64_instrs_integer_arithmetic_add_sub_carry,
      execute_aarch64_instrs_integer_arithmetic_add_sub_carry, reg_nat, X_read, X_set, normal, ← h.gpr, ← h.carryBit]
    rfl
  · refine ⟨_, ?_, liftResult h (h.withCarry .x d (s.vg.gpr n) (~~~0#64) s.vg.c)⟩
    simp only [execute, run, decode_adc_aarch64_instrs_integer_arithmetic_add_sub_carry,
      execute_aarch64_instrs_integer_arithmetic_add_sub_carry, reg_nat, X_read, X_set, normal, ← h.gpr, ← h.carryBit]
    rfl
  · refine ⟨_, ?_, liftResult h (h.write .x d (s.vg.gpr n + ~~~0#64 + BitVec.ofNat 64 s.vg.c.toNat))⟩
    rw [← carry_sum, ← h.carryBit]
    simp only [execute, run, decode_adc_aarch64_instrs_integer_arithmetic_add_sub_carry,
      execute_aarch64_instrs_integer_arithmetic_add_sub_carry, reg_nat, X_read, X_set, normal, ← h.gpr]
    rfl
  · refine ⟨_, ?_, compareFlags h (s.vg.gpr n) 0#64 s.vg.c⟩
    simp only [execute, run, decode_adc_aarch64_instrs_integer_arithmetic_add_sub_carry,
      execute_aarch64_instrs_integer_arithmetic_add_sub_carry, reg_nat, X_read, normal, ← h.gpr, ← h.carryBit]
    rfl
  · rw [← cmp_zero]
    refine ⟨_, ?_, compareFlags h (s.vg.gpr n) 0#64 true⟩
    simp only [execute, run, decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg,
      execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, ShiftReg, reg_nat, X_read, normal, ← h.gpr]
    rfl

end ArmPilot
