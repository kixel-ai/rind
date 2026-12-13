module
public import ArmPilot.Scalar
public import ArmPilot.Vector
public import ArmPilot.Scope

public section
namespace ArmPilot
open VG.AArch64

/-- For each marked form and every legal operand, the emitted word refines
one successful step of either model in the EL0 projection. -/
theorem pilot (i : Instr) (hc : covered i) (hl : Legal i) :
    Refines execute i ∧ RindRefines execute (.vg i) := by
  suffices Refines execute i from ⟨this, this.rind⟩
  unfold covered at hc
  split at hc
  · exact add_refines _ _ _ _ hl
  · exact subs_refines _ _ _ _
  · exact ldr_refines _ _ _ _ hl
  · exact aese_refines _ _
  · exact xar_refines _ _ _ hl
  · contradiction

end ArmPilot
