module
public import Trial.Forms.Memory
@[expose] public section


/-! Loads and stores of two general registers. -/

namespace Trial
set_option maxHeartbeats 4000000
open Armv9 Register
variable [Hooks] [El0]

theorem pairExec [Later j] (hn : n ≤ 31) (ht : t ≤ 31) (ht₂ : t₂ ≤ 31) (hw : w = 32 ∨ w = 64) (h : o = .MemOp_LOAD ∨ o = .MemOp_STORE)
    (hs : s = w / 8) (hst : st = isStore o) : Refines Eq
    (Functions.execute_aarch64_instrs_memory_pair_general_post_idx w o n nt offset post false false t t₂ tag false wb)
    (ArmPilot.execute_aarch64_instrs_memory_pair_general_post_idx w (memOp o) n nt' offset post t t₂ tag' wb >>= checked j s st) := by
  heads
  rcases hw with rfl | rfl <;> rcases h with rfl | rfl <;> go

macro_rules | `(tactic| go1) => `(tactic| (atExecutor; with_reducible first
  | exact pairExec (o := .MemOp_LOAD) (by side) (by side) (by side) (by side) (by simp) (by table) (by table)
  | exact pairExec (o := .MemOp_STORE) (by side) (by side) (by side) (by side) (by simp) (by table) (by table)
  | fail))

/-- Loads and stores of two general registers. -/
def isMemoryPair : ArmPilot.Fields → Bool
  | .ldpPost .. | .ldp .. | .stpPost .. | .stpPre .. | .stp .. => true
  | _ => false


theorem memoryPair : ∀ f, isMemoryPair f → Form f := by memoryForms

end Trial
