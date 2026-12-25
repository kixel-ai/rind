module
public import Rind.CallBoundary
public import Rind.Aarch64.Aapcs64
public import Rind.Aarch64.VgCallLayout
@[expose] public section

/-! The states each aarch64 run relation describes: a machine's at the loaded words, with
all code and the run's end below 2^55. `Trial.OnSail` says nothing of any other.
`SailRun` and `SailBlock`, which hold of anything at a state without a machine, have no
instance, so no rule can be stated over them. -/

open ArmPilot ArmPilot.Routine

instance : rind.abi.Represents rind.aarch64.Code.Runs where
  state c s := c.Loaded s.image s.cpu.pc ∧ (∀ p w, s.image.fetch p = some w → p.toNat < 2 ^ 55) ∧
    (c.exit s.cpu).toNat < 2 ^ 55

instance : rind.abi.Represents VgRun where
  state c s := LoadedVg s.image c s.cpu.pc ∧ (∀ p w, s.image.fetch p = some w → p.toNat < 2 ^ 55) ∧
    (s.cpu.x 30).toNat < 2 ^ 55
