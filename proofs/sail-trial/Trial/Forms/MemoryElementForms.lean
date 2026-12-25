module
public import Trial.Forms.MemoryReplicate
@[expose] public section

/-! Loads and stores of one vector element, decoded. -/

namespace Trial
set_option maxHeartbeats 4000000
open Armv9 Register
variable [Hooks] [El0]

omit [Hooks] [El0] in
@[sail] theorem scaledOf (a : Nat) (n : Nat) : Functions._shl_int_general (no_index (OfNat.ofNat a) : Int) n = ((OfNat.ofNat a <<< n : Nat) : Int) := by
  rw [← scaled]; simp [Functions._shl_int_general]

omit [Hooks] [El0] in
@[sail] theorem scaledLit (a n : Nat) : Functions._shl_int_general (no_index (OfNat.ofNat a) : Int) (no_index (OfNat.ofNat n) : Int) =
    ((OfNat.ofNat a <<< (OfNat.ofNat n : Nat) : Nat) : Int) := scaledOf a n
attribute [sail] Functions.__UNKNOWN_integer

macro_rules | `(tactic| go1) => `(tactic| (atExecutor; with_reducible first
  | exact loadLaneExec (by side) (by side) (BitVec.isLt _) (by table) (by table)
  | exact storeLaneExec (by side) (by side) (BitVec.isLt _) (by table) (by table)
  | exact replicateExec (by side) (by side) (by side) (by simp) (by side) (by side) (by table) (by table)
  | exact replicateExec (m := 31) (by side) (by side) (by side) (by simp) (by side) (by side) (by table) (by table)
  | fail))

/-- Work out the decoders for each opcode and size. Bits 1 and 2 of the opcode are the scale. -/
scoped macro "elements" : tactic => `(tactic| (
  intro fixed _ _; heads; dsimp only; heads
  simp only [Fixed] at fixed
  rcases bits3 ‹BitVec 3› with e | e | e | e | e | e | e | e <;> subst e <;> first
    | (exfalso; simp at fixed; done)
    | (simp only [fixed]
       rcases bits2 ‹BitVec 2› with e | e | e | e <;> subst e
       all_goals
         constants
         try simp only [
           show ((BitVec.extractLsb' 1 (2 - 1 + 1) 0#3).toNat : Int) = 0 from rfl, show ((BitVec.extractLsb' 1 (2 - 1 + 1) 1#3).toNat : Int) = 0 from rfl,
           show ((BitVec.extractLsb' 1 (2 - 1 + 1) 2#3).toNat : Int) = 1 from rfl, show ((BitVec.extractLsb' 1 (2 - 1 + 1) 3#3).toNat : Int) = 1 from rfl,
           show ((BitVec.extractLsb' 1 (2 - 1 + 1) 4#3).toNat : Int) = 2 from rfl, show ((BitVec.extractLsb' 1 (2 - 1 + 1) 5#3).toNat : Int) = 2 from rfl,
           show ((BitVec.extractLsb' 1 (2 - 1 + 1) 6#3).toNat : Int) = 3 from rfl, show ((BitVec.extractLsb' 1 (2 - 1 + 1) 7#3).toNat : Int) = 3 from rfl]
         constants)))

theorem ld1S : Form (.ld1S Rt Rn size S opcode o2 R L Q) := by
  refine Form.memory rfl ?_
  elements
  all_goals try exact .rejects
  all_goals go

theorem ld4r : Form (.ld4r Rt Rn size S opcode o2 R L Q) := by
  refine Form.memory rfl ?_
  elements
  all_goals try exact .rejects
  all_goals (rcases bits1 S with rfl | rfl <;> rcases bits1 Q with rfl | rfl <;> constants <;> go)

theorem ld4rPost : Form (.ld4rPost Rt Rn size S opcode Rm R L Q) := by
  refine Form.memory rfl ?_
  elements
  all_goals try exact .rejects
  all_goals (rcases bits1 S with rfl | rfl <;> rcases bits1 Q with rfl | rfl <;> constants <;> go)

theorem st1S : Form (.st1S Rt Rn size S opcode o2 R L Q) := by
  refine Form.memory rfl ?_
  elements
  all_goals try exact .rejects
  all_goals go

/-- The loads and stores of one element, or of one element into every lane. -/
def isMemoryElement : ArmPilot.Fields → Bool
  | .ld1S .. | .ld4r .. | .ld4rPost .. | .st1S .. => true
  | _ => false

theorem memoryElement (f : ArmPilot.Fields) (h : isMemoryElement f) : Form f := by
  cases f <;> first
    | (cases h; done)
    | with_reducible exact ld1S
    | with_reducible exact ld4r
    | with_reducible exact ld4rPost
    | with_reducible exact st1S

end Trial
