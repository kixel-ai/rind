module
public import ArmPilot.Mixed
import all ArmPilot.Transfer
import Std.Tactic.BVDecide

public section
namespace ArmPilot
open VG.AArch64

set_option maxHeartbeats 1600000

private theorem bignum_words (d n m : Reg) :
    RindDecodes (.csetEq d) (.csinc (reg d) 31 1 1 31 0 1) ∧
    RindDecodes (.csetCc d) (.csinc (reg d) 31 1 2 31 0 1) ∧
    RindDecodes (.sbcsCmp n m) (.sbcs 31 (reg n) (reg m) 1 1 1) ∧
    RindDecodes (.sbcsCmpZeroLeft m) (.sbcs 31 31 (reg m) 1 1 1) ∧
    RindDecodes (.addsZr d n) (.adds (reg d) (reg n) 0 31 0 1 0 1) ∧
    RindDecodes (.addsZeros d) (.adds (reg d) 31 0 31 0 1 0 1) ∧
    RindDecodes (.subsZeros d) (.subs (reg d) 31 0 31 0 1 1 1) ∧
    RindDecodes (.mvnReg d m) (.ornR (reg d) 31 0 (reg m) 1 0 1 1) := by
  have := reg_lt d
  have := reg_lt n
  have := reg_lt m
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp [RindDecodes, Rind.AArch64.Instr.encode, Enc.rdnm, Enc.r31]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr]
      simp [dispatch, ite_eq_iff, reg]
      bv_decide

/-- Zero-register aliases used in the s2n modular addition and subtraction blocks. -/
theorem bignum_refines (d n m : Reg) :
    RindRefines execute (.csetEq d) ∧ RindRefines execute (.csetCc d) ∧
    RindRefines execute (.sbcsCmp n m) ∧ RindRefines execute (.sbcsCmpZeroLeft m) ∧
    RindRefines execute (.addsZr d n) ∧ RindRefines execute (.addsZeros d) ∧
    RindRefines execute (.subsZeros d) ∧ RindRefines execute (.mvnReg d m) := by
  obtain ⟨eq, cc, cmp, cmp0, add, zero, sub, mvn⟩ := bignum_words d n m
  refine ⟨eq.refines rfl ?_, cc.refines rfl ?_, cmp.refines rfl ?_, cmp0.refines rfl ?_,
    add.refines rfl ?_, zero.refines rfl ?_, sub.refines rfl ?_, mvn.refines rfl ?_⟩
  all_goals
    intro s a t h ok
    simp only [Rind.AArch64.exec, Option.some.injEq] at ok
    subst t
  · refine ⟨_, ?_, liftResult h (h.write .x d _)⟩
    have hc := condition .ne s.vg a h.nzcv
    change (ConditionHolds 1).run a = some (!s.vg.zf, a) at hc
    simp only [execute, run, decode_csel_aarch64_instrs_integer_conditional_select,
      execute_aarch64_instrs_integer_conditional_select, StateT.run_bind, hc,
      Option.bind_eq_bind, reg_nat, X_read, X_set, normal]
    cases s.vg.zf <;> rfl
  · refine ⟨_, ?_, liftResult h (h.write .x d _)⟩
    have hc := condition .hs s.vg a h.nzcv
    change (ConditionHolds 2).run a = some (s.vg.c, a) at hc
    simp only [execute, run, decode_csel_aarch64_instrs_integer_conditional_select,
      execute_aarch64_instrs_integer_conditional_select, StateT.run_bind, hc,
      Option.bind_eq_bind, reg_nat, X_read, X_set, normal]
    cases s.vg.c <;> rfl
  · refine ⟨_, ?_, compareFlags h (s.vg.gpr n) (s.vg.gpr m) s.vg.c⟩
    simp only [execute, run, decode_adc_aarch64_instrs_integer_arithmetic_add_sub_carry,
      execute_aarch64_instrs_integer_arithmetic_add_sub_carry, reg_nat, X_read, normal, ← h.gpr, ← h.carryBit]
    rfl
  · refine ⟨_, ?_, compareFlags h 0#64 (s.vg.gpr m) s.vg.c⟩
    simp only [execute, run, decode_adc_aarch64_instrs_integer_arithmetic_add_sub_carry,
      execute_aarch64_instrs_integer_arithmetic_add_sub_carry, reg_nat, X_read, normal, ← h.gpr, ← h.carryBit]
    rfl
  · refine ⟨_, ?_, liftResult h (h.withCarry .x d (s.vg.gpr n) 0 false)⟩
    simp only [execute, run, decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg,
      execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, reg_nat, X_read, X_set, normal, ← h.gpr]
    rfl
  · refine ⟨_, ?_, liftResult h (h.withCarry .x d 0 0 false)⟩
    simp only [execute, run, decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg,
      execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, reg_nat, X_set, normal]
    rfl
  · refine ⟨_, ?_, liftResult h (h.withCarry .x d 0 (~~~0#64) true)⟩
    simp only [execute, run, decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg,
      execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, reg_nat, X_set, normal]
    rfl
  · refine ⟨_, ?_, liftResult h (h.write .x d _)⟩
    rw [← BitVec.zero_or (x := ~~~(s.vg.gpr m)), ← BitVec.shiftLeft_zero (s.vg.gpr m)]
    simp only [execute, run, decode_and_log_shift_aarch64_instrs_integer_logical_shiftedreg,
      execute_aarch64_instrs_integer_logical_shiftedreg, ShiftReg, reg_nat, X_read, X_set, normal, ← h.gpr]
    rfl

private theorem montgomery_words (d n m : Reg) :
    RindDecodes (.adcZeroLeft d m) (.adc (reg d) 31 (reg m) 0 0 1) ∧
    -- CSETM CS inverts the encoded CSINV condition (CC).
    RindDecodes (.csetmCs d) (.csinv (reg d) 31 0 3 31 1 1) ∧
    RindDecodes (.strZeroRegShl n m) (.strReg 31 (reg n) 1 3 (reg m) 0 3) := by
  have := reg_lt d
  have := reg_lt n
  have := reg_lt m
  refine ⟨?_, ?_, ?_⟩
  all_goals
    simp [RindDecodes, Rind.AArch64.Instr.encode, Enc.rdnm, Enc.r31]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr]
      simp [dispatch, ite_eq_iff, reg]
      bv_decide

/-- Zero-register forms used by the generic s2n Montgomery blocks. -/
theorem montgomery_refines (d n m : Reg) :
    RindRefines execute (.adcZeroLeft d m) ∧ RindRefines execute (.csetmCs d) ∧
    RindRefines execute (.strZeroRegShl n m) := by
  obtain ⟨adc, mask, store⟩ := montgomery_words d n m
  refine ⟨adc.refines rfl ?_, mask.refines rfl ?_, store.refines rfl ?_⟩
  all_goals
    intro s a t h ok
    simp only [Rind.AArch64.exec, Option.some.injEq] at ok
  · subst t
    refine ⟨_, ?_, liftResult h (h.write .x d _)⟩
    simp only [execute, run, decode_adc_aarch64_instrs_integer_arithmetic_add_sub_carry,
      execute_aarch64_instrs_integer_arithmetic_add_sub_carry, reg_nat, X_read, X_set, normal]
    change some (a.writeX d.index ((AddWithCarry 0#64 ((a.x m.index).setWidth 64)
      (a.nzcv.extractLsb' 1 1)).1.setWidth 64)) = _
    rw [h.gpr, h.carryBit, carry_sum, BitVec.zero_add]
    simp only [BitVec.setWidth_eq]
  · subst t
    refine ⟨_, ?_, liftResult h (h.write .x d _)⟩
    have hc := condition .lo s.vg a h.nzcv
    change (ConditionHolds 3).run a = some (!s.vg.c, a) at hc
    simp only [execute, run, decode_csel_aarch64_instrs_integer_conditional_select,
      execute_aarch64_instrs_integer_conditional_select, StateT.run_bind, hc,
      Option.bind_eq_bind, reg_nat, X_read, X_set, normal]
    cases s.vg.c <;> rfl
  · simp only [State.store, Option.map_eq_some_iff, Option.ite_none_right_eq_some,
      Option.some.injEq] at ok
    obtain ⟨_, ⟨_, rfl⟩, rfl⟩ := ok
    refine ⟨_, ?_, liftResult h (save h.toRelated (s.vg.gpr n + (s.vg.gpr m <<< 3)) 8 0)⟩
    have shift (v : BitVec 64) : v <<< 3 = v.setWidth 61 ++ 0#3 := by bv_decide
    simp only [execute, run, decode_ldr_reg_gen_aarch64_instrs_memory_single_general_register,
      execute_aarch64_instrs_memory_single_general_register, reg_nat,
      show DecodeRegExtend 3 = pure .ExtendType_UXTX by rfl, pure_bind, ExtendReg,
      X_read, normal, ← h.gpr, ← h.mem, shift]
    rfl

end ArmPilot
