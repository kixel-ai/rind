module
public import Rind.Aarch64.Generated.VgPbkdf2Linked
public import Rind.Aarch64.VgCallWitness
import VerifiedGarbage.Proof.Framework.KernelRfl
-- The kernel evaluates these definitions, whose bodies are private.
import all ArmPilot.Scope
import all Init.Data.Repr
import all Init.Util
@[expose] public section

/-! The checks that link VG's PBKDF2 programs with what they call, which
`Rind.Aarch64.VgWitness` enters. They read the programs alone. -/

open ArmPilot.Routine
namespace rind.aarch64

theorem pbkdf2_links (h) : vgLinks (pbkdf2Code h) [] ∧ OneBody (pbkdf2Code h) := by
  cases h <;> exact ⟨by decide +kernel, by unfold OneBody; kernel_rfl⟩

end rind.aarch64
