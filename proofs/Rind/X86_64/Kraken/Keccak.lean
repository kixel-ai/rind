module
public import Rind.X86_64.Kraken.Grounded
public import Rind.X86_64.KeccakPermuteProof

/-! The four-way Keccak permutation, in the linked text. -/

@[expose] public section
namespace Rind.X86_64.Ground
open rind.x86_64

set_option maxRecDepth 100000

theorem keccak4x_initial : keccakPermute.Pre keccakPermute.initial := by
  refine ⟨rfl, rfl, by decide, ?_, ?_, ?_, by decide +kernel⟩
  all_goals
    intro x hx hy
    simp [VG.Region.Contains, keccakPermute.tmp, keccakPermute.bufA, keccakPermute.bufK, keccakPermute.aBase,
      keccakPermute.kBase, keccakPermute.initial] at hx hy
    bv_omega

theorem keccak4x_permute :
    Grounded { stack := true } KeccakPermute.prog keccakPermute.Pre keccakPermute.Post :=
  grounded (by decide +kernel) rfl rfl (start := keccakPermute.initial)
    ⟨keccak4x_initial, fun _ => rfl, by decide +kernel⟩ keccakPermute.permute_correct.1

/-- info: 'Rind.X86_64.Ground.keccak4x_permute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms keccak4x_permute

end Rind.X86_64.Ground
