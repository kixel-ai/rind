module
public import Trial.Vector
@[expose] public section

/-! Shifts of elements by an immediate. -/

namespace Trial
open Armv9
variable [Hooks] [El0]
set_option maxHeartbeats 1000000
set_option autoImplicit true

theorem shlExec (hd : d ≤ 31) (hn : n ≤ 31) (h : Shape D w k) (e : c' = ((c : Nat) : Int)) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_shift_left_sisd d (D : Nat) (k : Nat) (w : Nat) n c')
    (ArmPilot.execute_aarch64_instrs_vector_shift_left_sisd d D k w n c) := by
  subst e; shape h
  go

theorem sliExec (hd : d ≤ 31) (hn : n ≤ 31) (h : Shape D w k) (e : c' = ((c : Nat) : Int)) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_shift_left_insert_sisd d (D : Nat) (k : Nat) (w : Nat) n c')
    (ArmPilot.execute_aarch64_instrs_vector_shift_left_insert_sisd d D k w n c) := by
  subst e; shape h
  go

theorem sriExec (hd : d ≤ 31) (hn : n ≤ 31) (h : Shape D w k) (e : c' = ((c : Nat) : Int)) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_shift_right_insert_sisd d (D : Nat) (k : Nat) (w : Nat) n c')
    (ArmPilot.execute_aarch64_instrs_vector_shift_right_insert_sisd d D k w n c) := by
  subst e; shape h
  go

theorem shrExec (hd : d ≤ 31) (hn : n ≤ 31) (h : Shape D w k) (e : c' = ((c : Nat) : Int)) (hc : 0 < c) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_shift_right_sisd a d (D : Nat) (k : Nat) (w : Nat) n r c' u)
    (ArmPilot.execute_aarch64_instrs_vector_shift_right_sisd a d D k w n r c u) := by
  subst e; shape h
  cases a <;> cases r <;> cases u <;> go

omit [Hooks] [El0] in
/-- The shift counts of `immh ++ immb`, less or taken from a size. -/
theorem immediate (a : BitVec 4) (b : BitVec 3) : (a ++ b).toNat = 8 * a.toNat + b.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt b.isLt]
omit [Hooks] [El0] in
theorem countLeft {a : BitVec 4} {b : BitVec 3} {n : Nat} (h : n ≤ 8 * a.toNat) :
    ((a ++ b).toNat : Int) - n = (((a ++ b).toNat - n : Nat) : Int) := by rw [immediate]; omega
omit [Hooks] [El0] in
theorem countRight {a : BitVec 4} {b : BitVec 3} {n : Nat} (h : 8 * a.toNat + 7 < n) :
    (n : Int) - (a ++ b).toNat = ((n - (a ++ b).toNat : Nat) : Int) := by rw [immediate]; omega
omit [Hooks] [El0] in
theorem countRight_pos {a : BitVec 4} {b : BitVec 3} {n : Nat} (h : 8 * a.toNat + 7 < n) : 0 < n - (a ++ b).toNat := by
  rw [immediate]; omega
macro_rules | `(tactic| sizes) => `(tactic| first
  | exact countLeft (by decide) | exact countRight (by decide) | exact countRight_pos (by decide) | fail)

/-- Shifts by an immediate. -/
def isShift : ArmPilot.Fields → Bool
  | .shl .. | .sli .. | .sri .. | .sshr .. | .ushr .. => true
  | _ => false

theorem shift : ∀ f, isShift f → Form f := by
  intro f c; cases f <;> first
    | exact absurd c Bool.false_ne_true
    | form fields immh Q by [shlExec, sliExec, sriExec, shrExec]
