module
public import ArmPilot.Mixed
import all ArmPilot.Data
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

private theorem modinv_words (d n m : Reg) :
    RindDecodes (.addsFlags n m) (.adds 31 (reg n) 0 (reg m) 0 1 0 1) ∧
    RindDecodes (.negs d m) (.subs (reg d) 31 0 (reg m) 0 1 1 1) ∧
    -- CSETM NE inverts the encoded CSINV condition (EQ).
    RindDecodes (.csetmNe d) (.csinv (reg d) 31 0 0 31 1 1) ∧
    RindDecodes (.lslv d n m) (.lslv (reg d) (reg n) 0 (reg m) 1) := by
  have := reg_lt d
  have := reg_lt n
  have := reg_lt m
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp [RindDecodes, Rind.AArch64.Instr.encode, Enc.rdnm, Enc.r31]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr]
      simp [dispatch, ite_eq_iff, reg]
      bv_decide

private theorem ccmpReg_word (n m : Reg) (nzcv : Fin 16) (cc : CondCode) :
    RindDecodes (.ccmpReg n m nzcv cc)
      (.ccmpReg (.ofNat 4 nzcv.val) (reg n) (ccBits cc) (reg m) 1 1) := by
  have := reg_lt n
  have := reg_lt m
  have := nzcv.isLt
  have hc : Enc.cond cc < 2^4 := by cases cc <;> decide
  simp only [RindDecodes, Rind.AArch64.Instr.encode, Nat.shiftLeft_eq, Option.some.injEq,
    List.cons.injEq, and_true]
  apply pack
  · repeat' first | apply Nat.or_lt_two_pow | omega
  · simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr, widen hc, widen (k := 4) nzcv.isLt]
    simp [dispatch, ite_eq_iff, reg, ccBits]
    bv_decide

private theorem clz_word (sz : Size) (d n : Reg) :
    Decodes (.clz sz d n) (.clz (reg d) (reg n) 0 (width sz)) := by
  have := reg_lt d
  have := reg_lt n
  cases sz <;>
    simp only [Decodes, Instr.encode, Enc.sf, Option.some.injEq, List.cons.injEq, and_true] <;>
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr]
      simp [dispatch, ite_eq_iff, reg, width]
      bv_decide

/-- CLZ, which only s2n's modular inverse uses. -/
theorem clz_refines (sz : Size) (d n : Reg) : Refines execute (.clz sz d n) := by
  apply (clz_word sz d n).refines rfl
  intro s a t h _ ok
  simp only [exec, Option.some.injEq] at ok
  subst t
  refine ⟨_, ?_, h.write sz d (s.read sz n).clz⟩
  simp only [execute, run, decode_clz_int_aarch64_instrs_integer_arithmetic_cnt,
    execute_aarch64_instrs_integer_arithmetic_cnt, reg_nat, X_read, X_set, normal, State.read, ← h.gpr]
  cases sz <;> rfl

private theorem addFlags {s a w} (h : RindRelated s a) (x y : BitVec w) (c : Bool) :
    RindResult { s with vg := s.vg.flagsAdd x y c } a
      { a with nzcv := (AddWithCarry x y (BitVec.ofBool c)).2 } [] :=
  ⟨⟨⟨h.gpr, h.sp, nzcv_sum s.vg x y c, h.dit, h.low, h.mem⟩, h.fp⟩,
    ⟨rfl, rfl, rfl, by simp⟩⟩

theorem addsFlags_refines (n m : Reg) : RindRefines execute (.addsFlags n m) := by
  apply (modinv_words .x0 n m).1.refines rfl
  intro s a t h ok
  simp only [Rind.AArch64.exec, Option.some.injEq] at ok
  subst t
  refine ⟨_, ?_, addFlags h (s.vg.gpr n) (s.vg.gpr m) false⟩
  rw [← BitVec.shiftLeft_zero (s.vg.gpr m)]
  simp only [execute, run, decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg,
    execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, ShiftReg, reg_nat, X_read, normal, ← h.gpr]
  rfl

theorem negs_refines (d m : Reg) : RindRefines execute (.negs d m) := by
  apply (modinv_words d .x0 m).2.1.refines rfl
  intro s a t h ok
  simp only [Rind.AArch64.exec, Option.some.injEq] at ok
  subst t
  refine ⟨_, ?_, liftResult h (h.withCarry .x d 0 (~~~(s.vg.gpr m)) true)⟩
  rw [← BitVec.shiftLeft_zero (s.vg.gpr m)]
  simp only [execute, run, decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg,
    execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, ShiftReg, reg_nat, X_read, X_set, normal,
    ← h.gpr]
  rfl

theorem csetmNe_refines (d : Reg) : RindRefines execute (.csetmNe d) := by
  apply (modinv_words d .x0 .x0).2.2.1.refines rfl
  intro s a t h ok
  simp only [Rind.AArch64.exec, Option.some.injEq] at ok
  subst t
  refine ⟨_, ?_, liftResult h (h.write .x d _)⟩
  have hc := condition .eq s.vg a h.nzcv
  change (ConditionHolds 0).run a = some (s.vg.zf, a) at hc
  simp only [execute, run, decode_csel_aarch64_instrs_integer_conditional_select,
    execute_aarch64_instrs_integer_conditional_select, StateT.run_bind, hc,
    Option.bind_eq_bind, reg_nat, X_read, X_set, normal]
  cases s.vg.zf <;> rfl

theorem lslv_refines (d n m : Reg) : RindRefines execute (.lslv d n m) := by
  apply (modinv_words d n m).2.2.2.refines rfl
  intro s a t h ok
  simp only [Rind.AArch64.exec, Option.some.injEq] at ok
  subst t
  refine ⟨_, ?_, liftResult h (h.write .x d _)⟩
  simp only [execute, run, decode_lslv_aarch64_instrs_integer_shift_variable,
    execute_aarch64_instrs_integer_shift_variable, ShiftReg, reg_nat, X_read, X_set, normal, ← h.gpr]
  rfl

private theorem ccmpReg_skip {n m : Reg} {nzcv : Fin 16} {cc : CondCode} {a}
    (hc : (ConditionHolds (ccBits cc)).run a = some (false, a)) :
    execute (.ccmpReg (.ofNat 4 nzcv.val) (reg n) (ccBits cc) (reg m) 1 1) a =
      some { a with nzcv := .ofNat 4 nzcv.val } := by
  simp only [execute, run, decode_ccmp_reg_aarch64_instrs_integer_conditional_compare_register,
    execute_aarch64_instrs_integer_conditional_compare_register, StateT.run_bind, hc,
    Option.bind_eq_bind, Option.bind_some]
  rfl

private theorem ccmpReg_compare {n m : Reg} {nzcv : Fin 16} {cc : CondCode} {s a} (h : RindRelated s a)
    (hc : (ConditionHolds (ccBits cc)).run a = some (true, a)) :
    execute (.ccmpReg (.ofNat 4 nzcv.val) (reg n) (ccBits cc) (reg m) 1 1) a =
      some { a with nzcv := (AddWithCarry (s.vg.gpr n) (~~~(s.vg.gpr m)) (BitVec.ofBool true)).2 } := by
  simp only [execute, run, decode_ccmp_reg_aarch64_instrs_integer_conditional_compare_register,
    execute_aarch64_instrs_integer_conditional_compare_register, StateT.run_bind, hc,
    Option.bind_eq_bind, reg_nat, X_read, normal]
  change some { a with nzcv := (AddWithCarry ((a.x n.index).setWidth 64)
    (~~~((a.x m.index).setWidth 64)) 1).2 } = _
  simp [h.gpr]

private theorem nzcv_bits (n : Fin 16) : BitVec.ofNat 4 n.val =
    BitVec.ofBool (n.val.testBit 3) ++ BitVec.ofBool (n.val.testBit 2) ++
    BitVec.ofBool (n.val.testBit 1) ++ BitVec.ofBool (n.val.testBit 0) := by
  revert n
  decide +kernel

theorem ccmpReg_refines (n m : Reg) (nzcv : Fin 16) (cc : CondCode) :
    RindRefines execute (.ccmpReg n m nzcv cc) := by
  apply (ccmpReg_word n m nzcv cc).refines rfl
  intro s a t h ok
  have hc := condition cc s.vg a h.nzcv
  simp only [Rind.AArch64.exec, Option.some.injEq] at ok
  cases hc' : cc.holds s.vg <;> rw [hc'] at hc <;> simp only [hc', Bool.false_eq_true, ↓reduceIte] at ok <;>
    subst t
  · exact ⟨_, ccmpReg_skip hc, liftResult h (set_flags h.toRelated _ _ (nzcv_bits nzcv))⟩
  · exact ⟨_, ccmpReg_compare h hc, compareFlags h (s.vg.gpr n) (s.vg.gpr m) true⟩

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
