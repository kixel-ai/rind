module
public import Rind.Aarch64.SailLayout
public import RindIsa.AArch64.BnMulMont

/-! `bn_mul_mont`'s words, which the ABI's closed call table names without
`BnMontSail`'s proofs. -/

@[expose] public section
namespace ArmPilot.Routine.Mont
open VG Rind.AArch64 Rind.AArch64.BnMulMont

/-- The graph printer emits a single relocation-free list, including RETs. -/
@[irreducible] def object : Object := ⟨code.map (·, [])⟩

abbrev Loaded (im : Image) (p : Addr) := LoadedCode im object p

def location (p : Addr) (s : State) : Option Label → Addr
  | some l => wordPc p l.pc
  | none => s.vg.gpr .x30

end ArmPilot.Routine.Mont
