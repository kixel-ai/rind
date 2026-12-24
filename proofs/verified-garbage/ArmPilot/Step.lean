module
public import ArmPilot.EL0
public import ArmPilot.Generated.Decode
@[expose] public section

/-!
One instruction of the Sail slice: decode a word, execute it and, unless it
sets the PC, move to the next one, as __InstructionExecute in fetch.sail does
for 32-bit instructions (ThisInstrLength() is 32). No VG definitions enter this
module.
-/

namespace ArmPilot

abbrev Execution := Fields → Machine → Option Machine

/-- Branches set the PC themselves, whether or not they are taken. -/
def Fields.branch : Fields → Bool
  | .b .. | .bl .. | .blr .. | .br .. | .ret .. | .bcond .. | .cbz .. | .cbnz .. | .tbz .. | .tbnz .. => true
  | _ => false

def step (execute : Execution) (w : BitVec 32) (a : Machine) : Option Machine := do
  let f ← dispatch w
  let b ← execute f a
  return if f.branch then b else { b with pc := b.pc + 4 }

end ArmPilot
