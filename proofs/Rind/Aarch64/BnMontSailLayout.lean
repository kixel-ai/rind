module
public import Rind.Aarch64.SailLayout
public import RindIsa.AArch64.BnMulMont

/-! `bn_mul_mont`'s words, which the ABI's closed call table names without
`BnMontSail`'s proofs. -/

@[expose] public section
namespace ArmPilot.Routine.Mont
open Rind.AArch64.BnMulMont

/-- The graph printer emits a single relocation-free list, including RETs. -/
@[irreducible] def object : Object := ⟨code.map (·, [])⟩

end ArmPilot.Routine.Mont
