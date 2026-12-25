module
public import Trial.Bits
@[expose] public section

namespace Trial
open Armv9 Register
variable [Hooks] [El0]

/-- The two models' own copies of `ShiftType`. -/
@[reducible] def shiftType : ShiftType → ArmPilot.ShiftType
  | .ShiftType_LSL => .ShiftType_LSL
  | .ShiftType_LSR => .ShiftType_LSR
  | .ShiftType_ASR => .ShiftType_ASR
  | .ShiftType_ROR => .ShiftType_ROR

theorem decodeShift : Refines (fun a b => shiftType a = b) (Functions.DecodeShift op) (ArmPilot.DecodeShift op) := by
  revert op
  have all : ∀ op : BitVec 2, op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 := by decide
  intro op
  rcases all op with rfl | rfl | rfl | rfl <;> exact .pure rfl

theorem shiftReg {m k : Nat} (hm : m ≤ 31) (hw : w = 32 ∨ w = 64) :
    Refines Eq (Functions.ShiftReg m t k w) (ArmPilot.ShiftReg m (shiftType t) k w) := by
  unfold Functions.ShiftReg ArmPilot.ShiftReg
  refine (X_read (by omega) (by rcases hw with rfl | rfl <;> simp)).bind ?_
  rintro x _ rfl
  cases t
  · exact .pure rfl
  · exact .pure (shr_int x k)
  · exact .pure rfl
  · exact Refines.skip (assert_true (by simp; omega)) fun _ _ => .pure (ror x k (by omega))

theorem addRegExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (hw : w = 32 ∨ w = 64) : Refines Eq
    (Functions.execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg d w m n setflags k t sub_op)
    (ArmPilot.execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg d w m n setflags k (shiftType t) sub_op) := by
  have width : w ∈ [32, 64] := by rcases hw with rfl | rfl <;> simp
  unfold Functions.execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg
    ArmPilot.execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg
  refine Refines.skip undefinedBits fun _ _ => ?_
  refine (X_read (by omega) (by rcases hw with rfl | rfl <;> simp)).bind ?_
  rintro x _ rfl
  refine (shiftReg hm hw).bind ?_
  rintro y _ rfl
  refine Refines.skip undefinedBits fun _ _ => ?_
  refine Refines.skip undefinedBits fun _ _ => ?_
  simp only [addWithCarry _ _ _ (show 0 < w by omega)]
  cases sub_op
  all_goals
    simp only [Bool.false_eq_true, ite_true, ite_false]
    generalize ArmPilot.AddWithCarry x _ _ = rf
    obtain ⟨r, f⟩ := rf
    dsimp only
    split
    · exact (writeFlags f).bind fun _ _ _ => X_set (by omega) width
    · exact X_set (by omega) width

theorem addReg : Refines Eq
    (Functions.decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg Rd Rn imm6 Rm sh S op sf)
    (ArmPilot.decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg Rd Rn imm6 Rm sh S op sf) := by
  unfold Functions.decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg
    ArmPilot.decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg
  dsimp only
  split
  · exact .rejects
  simp only [access]
  split
  · exact .rejects
  refine decodeShift.bind ?_
  rintro t _ rfl
  exact addRegExec (by omega) (by omega) (by omega) (by split <;> simp)

end Trial
