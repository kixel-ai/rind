module
public import Rind.Abi
public import Rind.Aarch64.SailLayout

/-! The run relation an ABI rule reads for a call-free function, so the rule
trusts Arm's Sail semantics and the loaded words rather than RindIsa's `Exec`.
`SailCall` proves it. -/

@[expose] public section
namespace ArmPilot.Routine
open VG Rind.AArch64

/-- From every machine related to `s` at the loaded function, the machine's
own run returns to the entry link in a machine related to `u`. The model
trace stays unused: `LoadedCode.paired` states leakage over the Sail runs. -/
def SailRun (c : Prog isa) (s : State) (_ : List Leak) (u : State) : Prop :=
  ∀ {im : Image} {a : Machine}, LoadedCode im c a.pc → RindRelated s a → s.vg.syms = im.symbols →
    ∃ pcs x, im.Runs a pcs x ∧ RindRelated u x ∧ x.pc = s.vg.gpr .x30

/-- A call whose ABI rule reads the machine's own Sail run. -/
abbrev SailCall (α : Type) := rind.abi.Invocation isa α (Prog isa) SailRun

end ArmPilot.Routine
