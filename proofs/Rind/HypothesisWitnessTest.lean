import Rind.HypothesisWitness

namespace rind.witness.test

theorem incompatible {n : Nat} (_ : n = 0) (_ : n = 1) : False := by omega

example : ¬ (hypotheses_of% incompatible) := by
  rintro ⟨n, h₀, h₁, _⟩
  omega

theorem fromFalse (h : False) : hypotheses_of% incompatible := h.elim

/-- error: expected an outside return fact at False -/
#guard_msgs in
#check_witness incompatible using fromFalse

set_option rind.requireWitness true

/-- error: missing hypothesis witness for rind.witness.test.incompatible -/
#guard_msgs in
#print axioms incompatible

end rind.witness.test
