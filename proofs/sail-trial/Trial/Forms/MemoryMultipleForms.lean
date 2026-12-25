module
public import Trial.Forms.MemoryMultiple
@[expose] public section

/-! Loads and stores of several vector registers, decoded. -/

namespace Trial
set_option maxHeartbeats 4000000
open Armv9 Register
variable [Hooks] [El0]

macro_rules | `(tactic| go1) => `(tactic| (atExecutor; with_reducible first
  | exact loadsExec (by side) (by side) (by side) (by simp) (by side) (by side) (by decide) (by side) (by table) (by table)
  | exact storesExec (by side) (by side) (by side) (by simp) (by side) (by side) (by decide) (by side) (by table) (by table)
  | exact pairsExec (by side) (by side) (by side) (by simp) (by side) (by side) (by decide) (by side) (by table) (by table)
  | fail))

/-- Work out the decoders for each opcode, size and width. The opcode is the number of registers and how they interleave. -/
scoped macro "multiples" : tactic => `(tactic| (
  intro fixed _ _; heads; dsimp only; heads
  simp only [Fixed] at fixed
  rcases bits4 ‹BitVec 4› with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst e <;> first
    | (exfalso; simp at fixed; done)
    | (simp only [fixed]
       rcases bits2 ‹BitVec 2› with e | e | e | e <;> subst e <;> rcases bits1 ‹BitVec 1› with e | e <;> subst e <;> constants
       all_goals first | exact .rejects | go)))

theorem ld1 : Form (.ld1 Rt Rn size opcode L Q) := by
  refine Form.memory rfl ?_
  multiples

theorem ld1Post : Form (.ld1Post Rt Rn size opcode Rm L Q) := by
  refine Form.memory rfl ?_
  multiples

theorem ld2Post : Form (.ld2Post Rt Rn size opcode Rm L Q) := by
  refine Form.memory rfl ?_
  multiples

theorem st1 : Form (.st1 Rt Rn size opcode L Q) := by
  refine Form.memory rfl ?_
  multiples

theorem st1Post : Form (.st1Post Rt Rn size opcode Rm L Q) := by
  refine Form.memory rfl ?_
  multiples

/-- The loads and stores of several registers. -/
def isMemoryMultiple : ArmPilot.Fields → Bool
  | .ld1 .. | .ld1Post .. | .ld2Post .. | .st1 .. | .st1Post .. => true
  | _ => false

theorem memoryMultiple (f : ArmPilot.Fields) (h : isMemoryMultiple f) : Form f := by
  cases f <;> first
    | (cases h; done)
    | with_reducible exact ld1
    | with_reducible exact ld1Post
    | with_reducible exact ld2Post
    | with_reducible exact st1
    | with_reducible exact st1Post

end Trial
