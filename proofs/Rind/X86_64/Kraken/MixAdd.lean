module
public import Rind.X86_64.Kraken.Grounded
public import Rind.X86_64.MixAddProof

/-! The P-256 and P-384 mixed additions, in the linked text. -/

@[expose] public section
namespace Rind.X86_64.Ground
open rind.x86_64 Rind.X86_64.MixAdd

set_option maxRecDepth 100000

private theorem mixAdd_grounded {w : Bool} {f : Field} {code : VG.Prog isa}
    (checked : checks { stack := true } code = true) (free : code.calls = [])
    (proven : ∀ s, mixAdd.Pre w s → ∃ l t, VG.Exec isa code s l t ∧ mixAdd.Post w f s t)
    (starts : mixAdd.Pre w (mixAdd.witness w)) :
    Grounded { stack := true } code (mixAdd.Pre w) (mixAdd.Post w f) :=
  grounded checked rfl ⟨fun _ h => { h with }, fun _ h => { h with }⟩
    (start := mixAdd.witness w) ⟨starts, by cases w <;> decide +kernel⟩ (leaf free) proven

theorem p256_montjmixadd :
    Grounded { stack := true } (block256 p256) (mixAdd.Pre false) (mixAdd.Post false p256) :=
  mixAdd_grounded (by decide +kernel) rfl mixAdd.p256_correct.1 (mixAdd.pre_witness false)

theorem p256_montjmixadd_alt :
    Grounded { stack := true } (block256 p256Alt) (mixAdd.Pre false) (mixAdd.Post false p256Alt) :=
  mixAdd_grounded (by decide +kernel) rfl mixAdd.p256_alt_correct.1 (mixAdd.pre_witness false)

theorem p384_montjmixadd :
    Grounded { stack := true } (block384 p384) (mixAdd.Pre true) (mixAdd.Post true p384) :=
  mixAdd_grounded (by decide +kernel) rfl mixAdd.p384_correct.1 (mixAdd.pre_witness true)

theorem p384_montjmixadd_alt :
    Grounded { stack := true } (block384 p384Alt) (mixAdd.Pre true) (mixAdd.Post true p384Alt) :=
  mixAdd_grounded (by decide +kernel) rfl mixAdd.p384_alt_correct.1 (mixAdd.pre_witness true)

/-- info: 'Rind.X86_64.Ground.p256_montjmixadd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p256_montjmixadd

/-- info: 'Rind.X86_64.Ground.p384_montjmixadd_alt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms p384_montjmixadd_alt

end Rind.X86_64.Ground
