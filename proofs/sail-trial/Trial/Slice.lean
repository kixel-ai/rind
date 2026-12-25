module
public import ArmPilot.Generated.Decode
public import ArmPilot.Generated.Execute
@[expose] public section

/-! What the slice does with an instruction word, as rind runs it. `step_same` in `Rind/Aarch64/SailRun.lean` proves it the same. -/

namespace Trial

/-- The forms that set the PC themselves. -/
def branches : ArmPilot.Fields → Bool
  | .b .. | .bl .. | .blr .. | .br .. | .ret .. | .bcond .. | .cbz .. | .cbnz .. | .tbz .. | .tbnz .. => true
  | _ => false

/-- One instruction of the slice, as `ArmPilot/Forward.lean` runs it. -/
def step (w : BitVec 32) (m : ArmPilot.Machine) : Option ArmPilot.Machine := do
  let f ← ArmPilot.dispatch w
  let m' ← ArmPilot.execute f m
  return if branches f then m' else { m' with pc := m'.pc + 4 }

/-- `n` instructions of the slice: `Image.run` of `Rind/Aarch64/SailLayout.lean`. -/
def runs (fetch : BitVec 64 → Option (BitVec 32)) : Nat → ArmPilot.Machine → Option (List (BitVec 64) × ArmPilot.Machine)
  | 0, m => some ([], m)
  | n + 1, m => (fetch m.pc).bind fun w => (step w m).bind fun m' => (runs fetch n m').map fun (pcs, z) => (m.pc :: pcs, z)

end Trial
