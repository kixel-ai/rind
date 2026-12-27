module
public import Rind.VgSource
@[expose] public section

namespace rind.vg
open VG

variable {target : Target} {routines : List (String × Prog target.isa)} {symbol : String}

/-- Pair one guaranteed execution with itself to witness all premises of a
constant-time theorem, including public agreement. -/
theorem Source.paired (a : Source target routines symbol) (agree : ∀ s, a.contract.pub s s)
    (sat : ∃ s, a.contract.pre s) :
    ∃ s₁ s₂ t₁ t₂ u₁ u₂, ∃ _ : a.contract.pre s₁, ∃ _ : a.contract.pre s₂,
      ∃ _ : a.contract.pub s₁ s₂, ∃ _ : Exec target.isa a.code s₁ t₁ u₁,
      ∃ _ : Exec target.isa a.code s₂ t₂ u₂, True := by
  obtain ⟨s, hp⟩ := sat
  obtain ⟨t, u, run, _⟩ := a.functional s hp
  exact ⟨s, s, t, t, u, u, hp, hp, agree s, run, run, trivial⟩

/-- Pair the execution guaranteed by the registration with itself to witness
all premises of a constant-time theorem, including public agreement. -/
theorem paired (a : Artifact target) (agree : ∀ s, a.contract.pub s s) :
    ∃ s₁ s₂ t₁ t₂ u₁ u₂, ∃ _ : a.contract.pre s₁, ∃ _ : a.contract.pre s₂,
      ∃ _ : a.contract.pub s₁ s₂, ∃ _ : Exec target.isa a.code s₁ t₁ u₁,
      ∃ _ : Exec target.isa a.code s₂ t₂ u₂, True := by
  obtain ⟨s, hp⟩ := a.verified.verified.2.2
  obtain ⟨t, u, run, _⟩ := a.verified.verified.1 s hp
  exact ⟨s, s, t, t, u, u, hp, hp, agree s, run, run, trivial⟩

end rind.vg
