module
public import Trial.Decode.Rules
@[expose] public section

namespace Trial
open Armv9
variable [Hooks]

theorem sve (h : w &&& 0x1e000000#32 = 0x04000000) : Decodes w (Functions.__DecodeA64_SVE pc w) (ArmPilot.dispatch w) := by
  enter; unfold Functions.__DecodeA64_SVE; walk

theorem dataProcImm (h : w &&& 0x1c000000#32 = 0x10000000) : Decodes w (Functions.__DecodeA64_DataProcImm pc w) (ArmPilot.dispatch w) := by
  enter; unfold Functions.__DecodeA64_DataProcImm; walk

theorem branchExcSys (h : w &&& 0x1c000000#32 = 0x14000000) : Decodes w (Functions.__DecodeA64_BranchExcSys pc w) (ArmPilot.dispatch w) := by
  enter; unfold Functions.__DecodeA64_BranchExcSys; walk

theorem dataProcReg (h : w &&& 0x0e000000#32 = 0x0a000000) : Decodes w (Functions.__DecodeA64_DataProcReg pc w) (ArmPilot.dispatch w) := by
  enter; unfold Functions.__DecodeA64_DataProcReg; walk
  -- UMULH's clause ends in a check that its unused register field is all ones.
  refine Decodes.clause (by guard) (by decide) (fun h => ?_) (fun _ => by simp only [Fixed] <;> bv_decide) (by listed) (by intros; nothing) .none
  simp only [access]
  rw [ite_eq_right (by bv_decide)]
  rfl

end Trial
