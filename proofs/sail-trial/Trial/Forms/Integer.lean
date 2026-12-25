module
public import Trial.Auto
public import Trial.AddReg
@[expose] public section

/-! Integer instructions without a loop. -/

namespace Trial
set_option maxHeartbeats 1000000
open Armv9 Register
section
variable [Hooks]

theorem conditionHolds [Cpu] : Refines Eq (Functions.ConditionHolds c) (ArmPilot.ConditionHolds c) := by
  unfold Functions.ConditionHolds ArmPilot.ConditionHolds
  tidy
  rcases bits3 (c.extractLsb' 1 3) with h | h | h | h | h | h | h | h <;> rw [h] <;> go

/-- An unsigned reading. -/
theorem aslUnsigned (x : BitVec w) : Functions.asl_Int x true = (Pure.pure (x.toNat : Int) : Armv9.SailM _) := by
  simp [Functions.asl_Int]
end

theorem extend [Hooks] {l k w : Nat} {L : Int} (x : BitVec w) (u : Bool) (hL : L = l) (h : 0 < l) (fits : l + k ≤ w) :
    Functions.Extend (Sail.BitVec.extractLsb x (L - 1).nat! 0 ++ Functions.Zeros (n := (k : Int).nat!)) w u =
      (Pure.pure (if u then (x.setWidth l ++ 0#k).setWidth w else (x.setWidth l ++ 0#k).signExtend w) : Armv9.SailM _) := by
  have e : (L - 1).nat! - 0 + 1 = l := by rw [nat!_eq (by omega)]; omega
  have low : ∀ m, m = l → Functions.Extend (x.extractLsb' 0 m ++ 0#k) w u =
      (Pure.pure (if u then (x.setWidth l ++ 0#k).setWidth w else (x.setWidth l ++ 0#k).signExtend w) : Armv9.SailM _) := by
    intro m hm; subst hm
    have e : ∀ m, x.extractLsb' 0 m = x.setWidth m := by
      intro m; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    unfold Functions.Extend
    rw [e]
    cases u
    · simp only [Bool.false_eq_true, ite_false]
      rw [assert_pure (by simp [sail]; omega)]; rfl
    · simp only [ite_true]
      rw [assert_pure (by simp [sail]; omega)]; rfl
  exact low _ e

@[reducible] def extendType : ExtendType → ArmPilot.ExtendType
  | .ExtendType_UXTB => .ExtendType_UXTB | .ExtendType_UXTH => .ExtendType_UXTH
  | .ExtendType_UXTW => .ExtendType_UXTW | .ExtendType_UXTX => .ExtendType_UXTX
  | .ExtendType_SXTB => .ExtendType_SXTB | .ExtendType_SXTH => .ExtendType_SXTH
  | .ExtendType_SXTW => .ExtendType_SXTW | .ExtendType_SXTX => .ExtendType_SXTX

@[reducible] def logicalOp : LogicalOp → ArmPilot.LogicalOp
  | .LogicalOp_AND => .LogicalOp_AND | .LogicalOp_ORR => .LogicalOp_ORR | .LogicalOp_EOR => .LogicalOp_EOR

@[reducible] def moveWideOp : MoveWideOp → ArmPilot.MoveWideOp
  | .MoveWideOp_N => .MoveWideOp_N | .MoveWideOp_Z => .MoveWideOp_Z | .MoveWideOp_K => .MoveWideOp_K

variable [Hooks] [El0]

theorem decodeRegExtend : Refines (fun a b => extendType a = b) (Functions.DecodeRegExtend op) (ArmPilot.DecodeRegExtend op) := by
  rcases bits3 op with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact .pure rfl

theorem extendReg {m k w : Nat} (hm : m ≤ 31) (hw : w = 32 ∨ w = 64) :
    Refines Eq (Functions.ExtendReg m t k w) (ArmPilot.ExtendReg m (extendType t) k w) := by
  unfold Functions.ExtendReg ArmPilot.ExtendReg
  by_cases hk : k ≤ 4
  · have len8 : Min.min (8 : Int) ((w : Int) - k) = ((min 8 (w - k) : Nat) : Int) := by omega
    have len16 : Min.min (16 : Int) ((w : Int) - k) = ((min 16 (w - k) : Nat) : Int) := by omega
    have len32 : Min.min (32 : Int) ((w : Int) - k) = ((min 32 (w - k) : Nat) : Int) := by omega
    have len64 : Min.min (64 : Int) ((w : Int) - k) = ((min 64 (w - k) : Nat) : Int) := by omega
    refine Refines.assert (by simp; omega) ?_
    refine Refines.bind (X_read (by side) (by side)) ?_
    intro x _ e; subst e
    refine Refines.skip undefinedBool fun _ _ => Refines.skip undefinedInt fun _ _ => ?_
    cases t <;> dsimp only [extendType] <;> first
      | rw [extend _ _ len8 (by omega) (by omega)]
      | rw [extend _ _ len16 (by omega) (by omega)]
      | rw [extend _ _ len32 (by omega) (by omega)]
      | rw [extend _ _ len64 (by omega) (by omega)]
    all_goals
      refine Refines.assert (by simp; omega) ?_
      repeat' first | exact .rejects | exact .pure rfl | split
  · refine Refines.never fun s => ?_
    have : k > 4 := by omega
    by_cases h : m = 31 <;> simp [ArmPilot.X_read, h, this, ArmPilot.reject, Bind.bind, StateT.bind, Pure.pure, StateT.pure]

macro_rules | `(tactic| go1) => `(tactic| first
  | (with_reducible refine Refines.bind (extendReg (by side) (by side)) ?_; intro _ _ e; subst e)
  | (with_reducible refine Refines.bind conditionHolds ?_; intro _ _ e; subst e)
  | (with_reducible refine Refines.bind decodeShift ?_; intro _ _ e; subst e)
  | (with_reducible refine Refines.bind decodeRegExtend ?_; intro _ _ e; subst e)
  | (with_reducible refine Refines.bind (shiftReg (by side) (by side)) ?_; intro _ _ e; subst e)
  | fail)

theorem addSubCarryExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (hw : w = 32 ∨ w = 64) : Refines Eq
    (Functions.execute_aarch64_instrs_integer_arithmetic_add_sub_carry d w m n sf op)
    (ArmPilot.execute_aarch64_instrs_integer_arithmetic_add_sub_carry d w m n sf op) := by
  heads
  go

theorem logicalExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (hw : w = 32 ∨ w = 64) : Refines Eq
    (Functions.execute_aarch64_instrs_integer_logical_shiftedreg d w inv m n op sf k t)
    (ArmPilot.execute_aarch64_instrs_integer_logical_shiftedreg d w inv m n (logicalOp op) sf k (shiftType t)) := by
  heads
  cases op <;> go

theorem shiftVariableExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (hw : w = 32 ∨ w = 64) : Refines Eq
    (Functions.execute_aarch64_instrs_integer_shift_variable d w m n t)
    (ArmPilot.execute_aarch64_instrs_integer_shift_variable d w m n (shiftType t)) := by
  heads
  go

theorem compareRegExec (hn : n ≤ 31) (hm : m ≤ 31) (hw : w = 32 ∨ w = 64) : Refines Eq
    (Functions.execute_aarch64_instrs_integer_conditional_compare_register c w f m n s)
    (ArmPilot.execute_aarch64_instrs_integer_conditional_compare_register c w f m n s) := by
  heads
  go

theorem compareImmExec (hn : n ≤ 31) (hw : w = 32 ∨ w = 64) : Refines Eq
    (Functions.execute_aarch64_instrs_integer_conditional_compare_immediate c w f i n s)
    (ArmPilot.execute_aarch64_instrs_integer_conditional_compare_immediate c w f i n s) := by
  heads
  go

theorem selectExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (hw : w = 32 ∨ w = 64) : Refines Eq
    (Functions.execute_aarch64_instrs_integer_conditional_select c d w inc inv m n)
    (ArmPilot.execute_aarch64_instrs_integer_conditional_select c d w inc inv m n) := by
  heads
  go

omit [Hooks] [El0] in
theorem below32 {x : BitVec 6} (h : x.extractLsb' 5 1 ≠ 1#1) : x.toNat < 32 := by
  have : x < 32#6 := by bv_decide
  exact this

/-- A shift amount below the width. -/
scoped macro "amount" : tactic => `(tactic| first
  | (right; refine ⟨rfl, ?_⟩; omega)
  | (left; refine ⟨rfl, below32 ?_⟩; bv_decide)
  | fail)

theorem extractExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (hw : w = 32 ∧ l < 32 ∨ w = 64 ∧ l < 64) : Refines Eq
    (Functions.execute_aarch64_instrs_integer_ins_ext_extract_immediate d w l m n)
    (ArmPilot.execute_aarch64_instrs_integer_ins_ext_extract_immediate d w l m n) := by
  heads
  rcases hw with ⟨rfl, hl⟩ | ⟨rfl, hl⟩ <;> go

theorem maddExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (ha : a ≤ 31) (hw : w = 32 ∨ w = 64) : Refines Eq
    (Functions.execute_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub a d w w m n s)
    (ArmPilot.execute_aarch64_instrs_integer_arithmetic_mul_uniform_add_sub a d w w m n s) := by
  heads
  go

theorem umaddlExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (ha : a ≤ 31) : Refines Eq
    (Functions.execute_aarch64_instrs_integer_arithmetic_mul_widening_32_64 a d 32 64 m n s u)
    (ArmPilot.execute_aarch64_instrs_integer_arithmetic_mul_widening_32_64 a d 32 64 m n s u) := by
  heads
  cases s <;> cases u <;> simp only [aslUnsigned] <;> go
  exact X_set' hd (by simp) (integer_low64 ..)

theorem umulhExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) : Refines Eq
    (Functions.execute_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi d 64 m n u)
    (ArmPilot.execute_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi d 64 m n u) := by
  heads
  cases u <;> simp only [aslUnsigned] <;> go
  exact X_set' hd (by simp) (integer_high64 ..)

/-- Where a wide move puts its 16 bits. -/
scoped macro "position" : tactic => `(tactic| first
  | (right; refine ⟨rfl, ?_⟩; exact (by decide : ∀ h : BitVec 2, (h ++ 0#4).toNat = 0 ∨ (h ++ 0#4).toNat = 16 ∨
      (h ++ 0#4).toNat = 32 ∨ (h ++ 0#4).toNat = 48) _)
  | (left; refine ⟨rfl, ?_⟩; refine (by decide : ∀ h : BitVec 2, h.extractLsb' 1 1 ≠ 1#1 →
      (h ++ 0#4).toNat = 0 ∨ (h ++ 0#4).toNat = 16) _ ?_; bv_decide)
  | fail)

theorem moveWideExec (hd : d ≤ 31) (hw : w = 32 ∧ (k = 0 ∨ k = 16) ∨ w = 64 ∧ (k = 0 ∨ k = 16 ∨ k = 32 ∨ k = 48)) : Refines Eq
    (Functions.execute_aarch64_instrs_integer_ins_ext_insert_movewide d w i op k)
    (ArmPilot.execute_aarch64_instrs_integer_ins_ext_insert_movewide d w i (moveWideOp op) k) := by
  heads
  rcases hw with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rcases h with rfl | rfl <;> cases op <;> go
  · rcases h with rfl | rfl | rfl | rfl <;> cases op <;> go

theorem addSubExtendedExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (hw : w = 32 ∨ w = 64) : Refines Eq
    (Functions.execute_aarch64_instrs_integer_arithmetic_add_sub_extendedreg d w t m n sf k op)
    (ArmPilot.execute_aarch64_instrs_integer_arithmetic_add_sub_extendedreg d w (extendType t) m n sf k op) := by
  heads
  go

theorem addSubImmExec (hd : d ≤ 31) (hn : n ≤ 31) (hw : w = 32 ∨ w = 64) : Refines Eq
    (Functions.execute_aarch64_instrs_integer_arithmetic_add_sub_immediate d w imm n sf op)
    (ArmPilot.execute_aarch64_instrs_integer_arithmetic_add_sub_immediate d w imm n sf op) := by
  heads
  go

theorem addSubRegExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (hw : w = 32 ∨ w = 64) : Refines Eq
    (Functions.execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg d w m n sf k t op)
    (ArmPilot.execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg d w m n sf k (shiftType t) op) := by
  heads
  go

theorem pcRelExec (hd : d ≤ 31) : Refines Eq
    (Functions.execute_aarch64_instrs_integer_arithmetic_address_pc_rel d i p)
    (ArmPilot.execute_aarch64_instrs_integer_arithmetic_address_pc_rel d i p) := by
  heads
  go

macro_rules | `(tactic| go1) => `(tactic| (atExecutor; first | exact addSubImmExec (by side) (by side) (by side) | fail))
macro_rules | `(tactic| go1) => `(tactic| (atExecutor; with_reducible first
  | exact pcRelExec (by side)
  | exact addSubRegExec (by side) (by side) (by side) (by side)
  | exact addSubCarryExec (by side) (by side) (by side) (by side)
  | exact addSubExtendedExec (by side) (by side) (by side) (by side)
  | exact logicalExec (by side) (by side) (by side) (by side)
  | exact shiftVariableExec (by side) (by side) (by side) (by side)
  | exact compareRegExec (by side) (by side) (by side)
  | exact compareImmExec (by side) (by side)
  | exact selectExec (by side) (by side) (by side) (by side)
  | exact extractExec (by side) (by side) (by side) (by amount)
  | exact maddExec (by side) (by side) (by side) (by side) (by side)
  | exact umaddlExec (by side) (by side) (by side) (by side)
  | exact umulhExec (by side) (by side) (by side)
  | exact moveWideExec (by side) (by position)
  | fail))

end Trial
