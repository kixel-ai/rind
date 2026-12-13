module
public import VerifiedGarbage.TCB.AArch64.Isa

@[expose] public section
namespace ArmPilot
open VG.AArch64

/-- The same predicate marks inventory rows and quantifies the refinement theorem. -/
def covered : Instr → Bool
  | .addImm .. | .subs .. | .ldr .. | .vop (.aese ..) | .vop (.xarS ..) => true
  | _ => false

/-- Operand restrictions, independent of instruction encoding or execution. -/
def Legal : Instr → Prop
  | .addImm _ _ _ imm => imm < 4096
  | .ldr sz _ _ off => off % sz.bytes = 0 ∧ off / sz.bytes < 4096
  | .vop (.xarS _ _ rot) => 1 ≤ rot ∧ rot ≤ 32
  | _ => True

end ArmPilot
