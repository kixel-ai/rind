module
public import VerifiedGarbage.TCB.Registration

/-!
A bridge source is indexed by the symbol and the list vg-print consumes.
The kernel checks the program itself, including call bodies and frame
boundaries that assembly text cannot distinguish. RSA's internal routines
supply correctness and leakage separately, without a non-vacuity witness.
-/

@[expose] public section
namespace rind.vg
open VG

structure Source (target : Target) (routines : List (String × Prog target.isa)) (symbol : String) where
  code : Prog target.isa
  contract : Contract target.isa
  printed : routines.lookup symbol = some code
  functional : ∀ s, contract.pre s → ∃ t s',
    Exec target.isa code s t s' ∧ target.abiPreserved s s' ∧ contract.post s s'
  ct : ConstantTime target.isa contract.pre contract.pub code

variable {target : Target} {routines : List (String × Prog target.isa)} {symbol : String}

/-- Take the code and contract from the same proof. -/
def ofVerified {code : Prog target.isa} {k : Contract target.isa}
    (h : Verified target code k) (printed : routines.lookup symbol = some code) :
    Source target routines symbol :=
  ⟨code, k, printed, h.1, h.2.1⟩

/-- Project the actual registration, including its proof arguments and instances. -/
def artifact (artifacts : List (Artifact target)) (symbol : String)
    (found : (artifacts.find? (·.name == symbol)).isSome) : Artifact target :=
  (artifacts.find? (·.name == symbol)).get found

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
