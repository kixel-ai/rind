module
public import Trial.Vector
@[expose] public section

/-! Vector arithmetic, one element at a time: executors, then forms. -/

namespace Trial
open Armv9
variable [Hooks] [El0]
set_option maxHeartbeats 1000000
set_option autoImplicit true

theorem addExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (h : Shape D w k) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd d D (k : Nat) w m n sub)
    (ArmPilot.execute_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_sisd d D k w m n sub) := by
  shape h
  cases sub <;> go

theorem cmeqExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (h : Shape D w k) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd t d D (k : Nat) w m n)
    (ArmPilot.execute_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd t d D k w m n) := by
  shape h
  cases t <;> go

theorem greaterExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (h : Shape D w k) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd c d D (k : Nat) w m n u)
    (ArmPilot.execute_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd c d D k w m n u) := by
  shape h
  cases c <;> cases u <;> go

theorem mulExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (h : Shape D w k) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product d D (k : Nat) w m n p)
    (ArmPilot.execute_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product d D k w m n p) := by
  shape h
  cases p <;> go

theorem mlaExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (h : Shape D w k) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum d D (k : Nat) w m n sub)
    (ArmPilot.execute_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum d D k w m n sub) := by
  shape h
  cases sub <;> go

theorem minExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (h : Shape D w k) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single d D (k : Nat) w m l n u)
    (ArmPilot.execute_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single d D k w m l n u) := by
  shape h
  cases l <;> cases u <;> go

theorem notExec (hd : d ≤ 31) (hn : n ≤ 31) (h : Shape D w k) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_arithmetic_unary_not d D k w n)
    (ArmPilot.execute_aarch64_instrs_vector_arithmetic_unary_not d D k w n) := by
  shape h
  go

theorem mlaElementExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (h : Shape D w k) (hi : (i + 1) * w ≤ I) (hI : I = 64 ∨ I = 128) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int d D (k : Nat) w I i m n sub)
    (ArmPilot.execute_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_int d D k w I i m n sub) := by
  shape h
  cases sub <;> go

theorem mulElementExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (h : Shape D w k) (hi : (i + 1) * w ≤ I) (hI : I = 64 ∨ I = 128) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_arithmetic_binary_element_mul_int d D (k : Nat) w I i m n)
    (ArmPilot.execute_aarch64_instrs_vector_arithmetic_binary_element_mul_int d D k w I i m n) := by
  shape h
  go

theorem mulWideExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (h : Shape 64 w k) (hp : p = 0 ∨ p = 1) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product d 64 (k : Nat) w m n p u)
    (ArmPilot.execute_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product d 64 k w m n p u) := by
  shape h
  cases u <;> go

theorem mlaWideExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (h : Shape 64 w k) (hp : p = 0 ∨ p = 1) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum d 64 (k : Nat) w m n p sub u)
    (ArmPilot.execute_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum d 64 k w m n p sub u) := by
  shape h
  cases sub <;> cases u <;> go

/-- Arithmetic on elements of two vectors, or of one and one element of another. -/
def isArith : ArmPilot.Fields → Bool
  | .vadd .. | .vsub .. | .cmeq .. | .hi .. | .hs .. | .vmul .. | .vmla .. | .vmls .. | .umin ..
  | .smull .. | .umull .. | .smlal .. | .smlsl .. | .umlal .. | .vnot .. | .mlaE .. | .mlsE .. | .mulE .. => true
  | _ => false

theorem arith : ∀ f, isArith f → Form f := by
  intro f c; cases f <;> first
    | exact absurd c Bool.false_ne_true
    | form fields H M L size Q by [addExec, cmeqExec, greaterExec, mulExec, mlaExec, minExec, mulWideExec, mlaWideExec, notExec, mlaElementExec, mulElementExec]
    | form fields size Q by [addExec, cmeqExec, greaterExec, mulExec, mlaExec, minExec, mulWideExec, mlaWideExec, notExec, mlaElementExec, mulElementExec]
    | form fields Q by [addExec, cmeqExec, greaterExec, mulExec, mlaExec, minExec, mulWideExec, mlaWideExec, notExec, mlaElementExec, mulElementExec]
