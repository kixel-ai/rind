module
public import Trial.Forms.Memory
@[expose] public section

/-! Vector registers in loads and stores. -/

namespace Trial
set_option maxHeartbeats 4000000
open Armv9 Register
variable [Hooks] [El0]

omit [Hooks] [El0] in
@[sail] theorem replaceBits (x : BitVec 128) (y : BitVec w) : ArmPilot.replaceBits x lo y = Sail.BitVec.updateSubrange' x lo w y := by
  simp only [ArmPilot.replaceBits, Sail.BitVec.updateSubrange', BitVec.zeroExtend_eq_setWidth, BitVec.and_comm x]

macro_rules | `(tactic| go1) => `(tactic| first
  | (with_reducible refine Refines.skip FPEnabled64 fun _ _ => ?_)
  | (with_reducible refine Refines.bind (V_read (by side) (by side)) ?_; intro _ _ e; subst e)
  | (atCall V_set; with_reducible refine Refines.bind (V_set' (by side) (by side) (by value)) ?_; intro _ _ _)
  | fail)

end Trial
