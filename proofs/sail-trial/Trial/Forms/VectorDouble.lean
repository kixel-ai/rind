module
public import Trial.Vector
@[expose] public section

/-! The high half of a doubled product. The slice refuses a product that would saturate. -/

namespace Trial
open scoped Sail
open Armv9
set_option maxHeartbeats 1000000
set_option autoImplicit true

variable [Hooks] [El0]

omit [Hooks] [El0] in
theorem doubleHigh_some {x y : BitVec w} {r : Bool} (h : (ArmPilot.doubleHigh r x y).isSome) {i : Int}
    (hi : i = (2 * x.toInt * y.toInt + if r then 2 ^ (w - 1) else 0) / 2 ^ w) :
    -2 ^ (w - 1) ≤ i ∧ i ≤ 2 ^ (w - 1) - 1 ∧ (ArmPilot.doubleHigh r x y).getD 0 = .ofInt w i := by
  subst hi
  unfold ArmPilot.doubleHigh at h ⊢
  simp only [Int.shiftRight_eq_div_pow, Int.natCast_pow, Int.cast_ofNat_Int] at h ⊢
  generalize (2 * x.toInt * y.toInt + if r = true then 2 ^ (w - 1) else 0) / 2 ^ w = i at h ⊢
  by_cases ok : i > 2 ^ (w - 1) - 1 ∨ i < -2 ^ (w - 1)
  · simp [ok] at h
  · rw [ite_eq_right ok]
    exact ⟨Int.not_lt.mp fun h => ok (.inr h), Int.not_lt.mp fun h => ok (.inl h), rfl⟩

theorem Refines.checked {R : α → β → Prop} {p : Armv9.SailM α} {f : Nat → Option (BitVec w)} {q : BitVec (w * (k - 1 + 1)) → ArmPilot.SailM β}
    (h : (∀ i < k, (f i).isSome) → Refines R p (q (ArmPilot.lanes (fun i => (f i).getD 0) (k - 1)))) :
    Refines R p (ArmPilot.checkedLanes f k >>= q) := by
  unfold ArmPilot.checkedLanes
  split
  · next all => rw [pure_bind]; exact h (by simpa using all)
  · exact .rejects

/-- A value in range does not saturate. -/
theorem signedSat {i : Int} (pos : 0 < w) (low : -2 ^ (w - 1) ≤ i) (high : i ≤ 2 ^ (w - 1) - 1) :
    Reports (Functions.SignedSatQ i w) fun r => r = (.ofInt w i, false) := by
  have power : (2 : Int) ^ ((w : Int) - 1) = 2 ^ (w - 1) := by
    show (2 : Int) ^ ((w : Int) - 1).nat! = _
    rw [nat!_eq (by omega)]; congr 1; omega
  have over : decide (i > 2 ^ (w - 1) - 1) = false := by simpa [Int.not_lt] using high
  have under : decide (i < -2 ^ (w - 1)) = false := by simpa [Int.not_lt] using low
  unfold Functions.SignedSatQ
  refine Refines.skip (choose .int) fun _ _ => ?_
  refine Refines.skip (choose .bool) fun _ _ => ?_
  simp only [power, over, under, Bool.false_eq_true, ite_false]
  exact .pure (by rw [integerLow])

theorem doubleExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (h : Shape D w k) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd d D (k : Nat) w m n r)
    (ArmPilot.execute_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_sisd d D k w m n r) := by
  shape h
  go
  refine Refines.checked fun ok => ?_
  cases r <;> (
    refine V_setLanes ‹_› ‹_› ‹_› ‹_› rfl ?_; intro i hi s
    obtain ⟨low, high, value⟩ := doubleHigh_some (ok i hi) rfl
    simp (disch := fit) only [sail, elem_read', rshr, pure_bind, Bool.false_eq_true, ite_true, ite_false, Int.add_zero] at low high value ⊢
    refine Refines.skip (signedSat ‹_› low high) ?_; intro _ e; subst e
    simp (disch := fit) only [elem_set', pure_bind, Bool.false_eq_true, ite_false]
    exact Puts.pure rfl rfl value.symm)


theorem doubleElementExec (hd : d ≤ 31) (hn : n ≤ 31) (hm : m ≤ 31) (h : Shape D w k) (hi : (i + 1) * w ≤ I) (hI : I = 64 ∨ I = 128) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd d D (k : Nat) w I i m n r)
    (ArmPilot.execute_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd d D k w I i m n r) := by
  shape h
  go
  refine Refines.checked fun ok => ?_
  cases r <;> (
    refine V_setLanes ‹_› ‹_› ‹_› ‹_› rfl ?_; intro i hi s
    obtain ⟨low, high, value⟩ := doubleHigh_some (ok i hi) rfl
    simp (disch := fit) only [sail, elem_read', rshr, pure_bind, Bool.false_eq_true, ite_true, ite_false, Int.add_zero] at low high value ⊢
    refine Refines.skip (signedSat ‹_› low high) ?_; intro _ e; subst e
    simp (disch := fit) only [elem_set', pure_bind, Bool.false_eq_true, ite_false]
    exact Puts.pure rfl rfl value.symm)

def isDouble : ArmPilot.Fields → Bool
  | .sqdm .. | .sqrdm .. | .sqdmE .. | .sqrdmE .. => true
  | _ => false

theorem double : ∀ f, isDouble f → Form f := by
  intro f c; cases f <;> first
    | exact absurd c Bool.false_ne_true
    | form fields H M L size Q by [doubleExec, doubleElementExec]
    | form fields size Q by [doubleExec, doubleElementExec]

end Trial
