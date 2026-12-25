module
public import Trial.Forms.MemoryVectorRules
@[expose] public section

/-! Loads and stores of whole vector registers. -/

namespace Trial
set_option maxHeartbeats 4000000
open Armv9 Register
variable [Hooks] [El0]

/-- Split on the width of a vector register's access. -/
scoped macro "vectorWidths " h:ident : tactic => `(tactic| (
  simp only [List.mem_cons, List.not_mem_nil, or_false] at $h:ident
  rcases $h:ident with e | e | e | e | e <;> subst e))

theorem vectorSingleExec [Later j] (hn : n ≤ 31) (ht : t ≤ 31) (hw : w ∈ [8, 16, 32, 64, 128]) (h : o = .MemOp_LOAD ∨ o = .MemOp_STORE)
    (hs : s = w / 8) (hst : st = isStore o) : Refines Eq
    (Functions.execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx w o n nt offset post t tag wb)
    (ArmPilot.execute_aarch64_instrs_memory_single_simdfp_immediate_signed_post_idx w (memOp o) n nt' offset post t tag' wb >>= checked j s st) := by
  heads
  vectorWidths hw <;> rcases h with rfl | rfl <;> go

theorem vectorIndexedExec [Later j] (hn : n ≤ 31) (hm : m ≤ 31) (ht : t ≤ 31) (hw : w ∈ [8, 16, 32, 64, 128]) (h : o = .MemOp_LOAD ∨ o = .MemOp_STORE)
    (hs : s = w / 8) (hst : st = isStore o) : Refines Eq
    (Functions.execute_aarch64_instrs_memory_single_simdfp_register w x m o n nt post k t tag wb)
    (ArmPilot.execute_aarch64_instrs_memory_single_simdfp_register w (extendType x) m (memOp o) n nt' post k t tag' wb >>= checked j s st) := by
  heads
  vectorWidths hw <;> rcases h with rfl | rfl <;> go

theorem vectorPairExec [Later j] (hn : n ≤ 31) (ht : t ≤ 31) (ht₂ : t₂ ≤ 31) (hw : w ∈ [32, 64, 128]) (h : o = .MemOp_LOAD ∨ o = .MemOp_STORE)
    (hs : s = w / 8) (hst : st = isStore o) : Refines Eq
    (Functions.execute_aarch64_instrs_memory_pair_simdfp_post_idx w o n nt offset post false t t₂ tag wb)
    (ArmPilot.execute_aarch64_instrs_memory_pair_simdfp_post_idx w (memOp o) n nt' offset post t t₂ tag' wb >>= checked j s st) := by
  heads
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;> rcases h with rfl | rfl <;> go

macro_rules | `(tactic| go1) => `(tactic| (atExecutor; with_reducible first
  | exact vectorSingleExec (o := .MemOp_LOAD) (by side) (by side) (by side) (by simp) (by table) (by table)
  | exact vectorSingleExec (o := .MemOp_STORE) (by side) (by side) (by side) (by simp) (by table) (by table)
  | exact vectorIndexedExec (o := .MemOp_LOAD) (by side) (by side) (by side) (by side) (by simp) (by table) (by table)
  | exact vectorIndexedExec (o := .MemOp_STORE) (by side) (by side) (by side) (by side) (by simp) (by table) (by table)
  | exact vectorPairExec (o := .MemOp_LOAD) (by side) (by side) (by side) (by side) (by simp) (by table) (by table)
  | exact vectorPairExec (o := .MemOp_STORE) (by side) (by side) (by side) (by side) (by simp) (by table) (by table)
  | fail))

/-- Loads and stores of one or two whole vector registers. -/
def isMemoryVector : ArmPilot.Fields → Bool
  | .ldrVPost .. | .ldrV .. | .strVPost .. | .strV .. | .strQReg .. | .ldpVPost .. | .ldpV .. | .stpVPost .. | .stpVPre .. | .stpV .. => true
  | _ => false

theorem memoryVector : ∀ f, isMemoryVector f → Form f := by memoryForms

end Trial
