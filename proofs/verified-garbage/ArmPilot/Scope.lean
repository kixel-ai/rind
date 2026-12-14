module
public import RindIsa.AArch64

@[expose] public section
namespace ArmPilot
open VG.AArch64

/-- Straight-line VG instructions, including their RindIsa embedding. -/
def covered : Instr → Bool
  | .addImm .. | .subImm .. | .addSp .. | .add .. | .sub .. | .adds .. | .subs ..
  | .adc .. | .adcs .. | .sbc .. | .sbcs ..
  | .ldr .. | .str .. | .ldrSp .. | .strSp ..
  | .vop (.mov ..) | .vop (.logic ..) | .vop (.bsel ..)
  | .vop (.eor3 ..) | .vop (.bcax ..) | .vop (.rax1 ..) | .vop (.xar ..)
  | .vop (.aese ..) | .vop (.xarS ..) => true
  | _ => false

/-- VG runs frame instructions through push and pop, never through exec. -/
def frame : Instr → Bool
  | .push .. | .pop .. | .alloc .. | .free .. => true
  | _ => false

/-- Operand restrictions, independent of instruction encoding or execution. -/
def Legal : Instr → Prop
  | .addImm _ _ _ imm | .subImm _ _ _ imm | .addSp _ imm => imm < 4096
  | .ldr sz _ _ off | .str sz _ _ off => off % sz.bytes = 0 ∧ off / sz.bytes < 4096
  | .ldrSp _ off | .strSp _ off => off % 8 = 0 ∧ off / 8 < 4096
  | .alloc n | .free n => 0 < n ∧ n < 4096 ∧ n % 16 = 0
  | .vop (.xar _ _ _ imm) => imm < 64
  | .vop (.xarS _ _ rot) => 1 ≤ rot ∧ rot ≤ 32
  | _ => True

instance (i : Instr) : Decidable (Legal i) := by
  unfold Legal
  split <;> infer_instance

/-- RindIsa's own constructors. Embedded VG instructions use covered. -/
def rindCovered : Rind.AArch64.Instr → Bool
  | .movFp | .ldrFp | .cmpImm .. | .cmpReg .. | .addsImm .. | .subsImm .. | .neg .. | .addLsr ..
  | .adcZr .. | .eor8 .. => true
  | _ => false

def RindLegal : Rind.AArch64.Instr → Prop
  | .cmpImm _ imm | .addsImm _ _ imm | .subsImm _ _ imm => imm < 4096
  | _ => True

instance (i : Rind.AArch64.Instr) : Decidable (RindLegal i) := by
  unfold RindLegal
  split <;> infer_instance

end ArmPilot
