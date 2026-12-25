module
public import Trial.Vector
@[expose] public section

/-! Reversed elements, and an immediate spread over a register. -/

namespace Trial
open Armv9
set_option maxHeartbeats 1000000
set_option autoImplicit true

variable [Hooks] [El0]

theorem revExec (hd : d ≤ 31) (hn : n ≤ 31)
    (h : (D, c, k, w) ∈ [(64, 1, 8, 8), (64, 1, 4, 16), (64, 1, 2, 32), (128, 2, 8, 8), (128, 2, 4, 16), (128, 2, 2, 32),
      (64, 2, 4, 8), (64, 2, 2, 16), (128, 4, 4, 8), (128, 4, 2, 16)]) : Refines Eq
    (Functions.execute_aarch64_instrs_vector_arithmetic_unary_rev (c : Nat) d D (k : Nat) w n)
    (ArmPilot.execute_aarch64_instrs_vector_arithmetic_unary_rev c d D k w n) := by
  simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at h
  rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  all_goals
    body; widths; go; unroll
    refine V_set' ‹_› (by simp) ?_
    joined; closed
    simp only [Sail.BitVec.updateSubrange']
    bv_decide

theorem moviForm : Form (.movi Rd h g f e d cmode c b a op Q) := by
  refine Form.of rfl ?_; decoders; subst_vars
  simp only [Functions.AdvSIMDExpandImm, Functions.execute_aarch64_instrs_vector_logical, ArmPilot.execute_aarch64_instrs_vector_logical]
  fields op Q <;> closed <;> go
  all_goals
    refine V_set' (by omega) (by simp) ?_
    simp only [Sail.BitVec.replicateBits]
    joined; bv_decide

def isRev : ArmPilot.Fields → Bool
  | .rev32V .. | .rev64V .. | .movi .. => true
  | _ => false

theorem rev : ∀ f, isRev f → Form f := by
  intro f c; cases f <;> first
    | exact absurd c Bool.false_ne_true
    | exact moviForm
    | form fields size Q by [revExec]

end Trial
