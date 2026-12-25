module
public import Rind.CallBoundary
public import Rind.Aarch64.Aapcs64
public import Rind.Aarch64.VgCallLayout
@[expose] public section

/-! The states each aarch64 run relation describes: a machine's at the loaded words.
`SailRun` and `SailBlock`, which hold of anything at a state without one, have no
instance, so no rule can be stated over them. -/

open ArmPilot ArmPilot.Routine

instance : rind.abi.Represents rind.aarch64.Code.Runs := ⟨fun c s => c.Loaded s.image s.cpu.pc⟩

instance : rind.abi.Represents VgRun := ⟨fun c s => LoadedVg s.image c s.cpu.pc⟩
