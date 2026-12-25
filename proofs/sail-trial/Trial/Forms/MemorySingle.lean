module
public import Trial.Forms.Memory
@[expose] public section


/-! Loads and stores of one general register. -/

namespace Trial
set_option maxHeartbeats 4000000
open Armv9 Register
variable [Hooks] [El0]

/-- The access and register widths of the general loads and stores. -/
abbrev Widths (w r : Nat) : Prop := (w, r) ∈ [(8, 32), (16, 32), (32, 32), (64, 64)]
/-- Split on them. -/
scoped macro "accessWidths " h:ident : tactic => `(tactic| (
  simp only [Widths, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at $h:ident
  rcases $h:ident with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> subst e₁ e₂))

theorem singleExec [Later j] (hn : n ≤ 31) (ht : t ≤ 31) (hw : Widths w r) (h : o = .MemOp_LOAD ∨ o = .MemOp_STORE)
    (hs : s = w / 8) (hst : st = isStore o) : Refines Eq
    (Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx w o n nt offset post r false false t tag false wb)
    (ArmPilot.execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx w (memOp o) n nt' offset post r ru false t tag' wu wb >>= checked j s st) := by
  heads
  accessWidths hw <;> rcases h with rfl | rfl <;> go

theorem unscaledExec [Later j] (hn : n ≤ 31) (ht : t ≤ 31) (hw : Widths w r) (h : o = .MemOp_LOAD ∨ o = .MemOp_STORE)
    (hs : s = w / 8) (hst : st = isStore o) : Refines Eq
    (Functions.execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal w o n nt offset false r false false t tag false false)
    (ArmPilot.execute_aarch64_instrs_memory_single_general_immediate_signed_offset_normal w (memOp o) n nt' offset post' r ru false t tag' wu wb' >>= checked j s st) := by
  heads
  unfold ArmPilot.execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx
  accessWidths hw <;> rcases h with rfl | rfl <;> go

theorem indexedExec [Later j] (hn : n ≤ 31) (hm : m ≤ 31) (ht : t ≤ 31) (hw : Widths w r) (h : o = .MemOp_LOAD ∨ o = .MemOp_STORE)
    (hs : s = w / 8) (hst : st = isStore o) : Refines Eq
    (Functions.execute_aarch64_instrs_memory_single_general_register w x m o n nt post r false k false t tag false false)
    (ArmPilot.execute_aarch64_instrs_memory_single_general_register w (extendType x) m (memOp o) n nt' post r ru k false t tag' wu false >>= checked j s st) := by
  heads
  accessWidths hw <;> rcases h with rfl | rfl <;> go

macro_rules | `(tactic| go1) => `(tactic| (atExecutor; with_reducible first
  | exact singleExec (o := .MemOp_LOAD) (by side) (by side) (by side) (by simp) (by table) (by table)
  | exact singleExec (o := .MemOp_STORE) (by side) (by side) (by side) (by simp) (by table) (by table)
  | exact unscaledExec (o := .MemOp_LOAD) (by side) (by side) (by side) (by simp) (by table) (by table)
  | exact unscaledExec (o := .MemOp_STORE) (by side) (by side) (by side) (by simp) (by table) (by table)
  | exact indexedExec (o := .MemOp_LOAD) (by side) (by side) (by side) (by side) (by simp) (by table) (by table)
  | exact indexedExec (o := .MemOp_STORE) (by side) (by side) (by side) (by side) (by simp) (by table) (by table)
  | fail))

/-- Loads and stores of one general register. -/
def isMemorySingle : ArmPilot.Fields → Bool
  | .ldrPost .. | .ldrPre .. | .ldr .. | .ldrbPost .. | .ldrbPre .. | .ldrb .. | .strPost .. | .strPre .. | .str ..
  | .strbPost .. | .strb .. | .ldrReg .. | .ldrbReg .. | .strReg .. | .ldur .. | .stur .. => true
  | _ => false


theorem memorySingle : ∀ f, isMemorySingle f → Form f := by memoryForms

end Trial
