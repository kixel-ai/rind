module
import all ArmPilot.Scope
public import Rind.Aarch64.CompareAsm
public import Rind.Aarch64.SailCall
@[expose] public section

/-! # The inline 16-byte comparison on Arm's Sail model, from the loaded words to the block's exit

The compared bytes are secret, so no fetched PC depends on them. -/

open ArmPilot.Routine Rind.AArch64 Rind.AArch64.Compare
namespace rind.aarch64.compare

theorem ct_compare_16_sail :
    (∀ s, FixedPre s → ∃ t s', SailBlock fixed s t s' ∧ FixedPost s s') ∧
      SailBlockCT fixed FixedPre (fun _ _ => True) ∧ ∃ s, FixedPre s :=
  sailBlock (inlinePlaced (by decide +kernel)) (by decide +kernel) (by decide +kernel) ct_compare_16_correct

end rind.aarch64.compare
