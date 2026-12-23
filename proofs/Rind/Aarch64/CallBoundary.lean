module
public import Rind.CallBoundary
public import Rind.Aarch64.SailCallLayout
public import Rind.Aarch64.SailMachineLayout
@[expose] public section

/-! The states each aarch64 run relation describes: a machine's at the loaded
words, since `SailRun` and `SailBlock` hold of anything at a state without one. -/

open ArmPilot ArmPilot.Routine

instance : rind.abi.Represents Rind.AArch64.isa SailRun :=
  ⟨fun c s => ∃ im a, LoadedCode im c a.pc ∧ RindRelated s a ∧ s.vg.syms = im.symbols⟩

instance : rind.abi.Represents Rind.AArch64.isa SailBlock :=
  ⟨fun c s => ∃ im a, LoadedCode im (inlineObject c) a.pc ∧ RindRelated s a ∧ s.vg.syms = im.symbols⟩

instance : rind.abi.Represents (observe Described) CallsRun :=
  ⟨fun c s => LoadedCalls s.image c s.cpu.pc ∧ RindRelated s.state s.cpu ∧ s.state.vg.syms = s.image.symbols⟩
