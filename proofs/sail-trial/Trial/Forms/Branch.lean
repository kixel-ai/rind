module
public import Trial.Form
public import Trial.Forms.Integer
@[expose] public section

/-! Branches, over a whole step. -/

namespace Trial
open Armv9 Register
variable [Hooks] [El0]
set_option maxHeartbeats 1000000

@[reducible] def branchType : BranchType → ArmPilot.BranchType
  | .BranchType_DIR => .BranchType_DIR | .BranchType_DIRCALL => .BranchType_DIRCALL
  | .BranchType_INDIR => .BranchType_INDIR | .BranchType_INDCALL => .BranchType_INDCALL
  | _ => .BranchType_RET

theorem immediateExec (h : b = .BranchType_DIR ∨ b = .BranchType_DIRCALL) : BranchRefines
    (Functions.execute_aarch64_instrs_branch_unconditional_immediate b o)
    (ArmPilot.execute_aarch64_instrs_branch_unconditional_immediate (branchType b) o) := by
  heads
  unfold BranchRefines
  rcases h with rfl | rfl <;> go

theorem registerExec (hn : n ≤ 31) (h : b = .BranchType_INDIR ∨ b = .BranchType_INDCALL ∨ b = .BranchType_RET) : BranchRefines
    (Functions.execute_aarch64_instrs_branch_unconditional_register b m n pac sp a)
    (ArmPilot.execute_aarch64_instrs_branch_unconditional_register (branchType b) m n pac sp a) := by
  heads
  unfold BranchRefines
  cases pac
  · rcases h with rfl | rfl | rfl <;> go
  · go

theorem condExec : BranchRefines
    (Functions.execute_aarch64_instrs_branch_conditional_cond c o)
    (ArmPilot.execute_aarch64_instrs_branch_conditional_cond c o) := by
  heads
  unfold BranchRefines
  go

theorem compareExec (ht : t ≤ 31) (hw : w = 32 ∨ w = 64) : BranchRefines
    (Functions.execute_aarch64_instrs_branch_conditional_compare w z o t)
    (ArmPilot.execute_aarch64_instrs_branch_conditional_compare w z o t) := by
  heads
  unfold BranchRefines
  go

theorem testExec (ht : t ≤ 31) (hw : w = 32 ∨ w = 64) : BranchRefines
    (Functions.execute_aarch64_instrs_branch_conditional_test p v w o t)
    (ArmPilot.execute_aarch64_instrs_branch_conditional_test p v w o t) := by
  heads
  unfold BranchRefines
  go

macro_rules | `(tactic| go1) => `(tactic| (atExecutor; with_reducible first
  | exact immediateExec (by simp)
  | exact registerExec (by side) (by simp)
  | exact condExec
  | exact compareExec (by side) (by side)
  | exact testExec (by side) (by side)
  | fail))

/-- Branches. -/
def isBranch : ArmPilot.Fields → Bool
  | .b .. | .bl .. | .bcond .. | .blr .. | .br .. | .ret .. | .cbnz .. | .cbz .. | .tbnz .. | .tbz .. => true
  | _ => false

theorem branch : ∀ f, isBranch f → Form f := by forms

end Trial
