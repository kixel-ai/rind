module
public import Rind.Aarch64.Aapcs64
public import Trial.Model
@[expose] public section

/-!
# A proof of the calling rule shows that the code stays in the call's memory

`Trial.OnSail` says nothing of a run that leaves the addresses it names. So if
the rule named more than the call's own memory, or let a proof choose, it would
vouch for a routine that reads past a buffer. `Entry.least` and `Entry.inside`
show that it does neither.
-/

open ArmPilot rind.abi
namespace rind.aarch64.aapcs64

variable {α : Type} [Layout α] {d : CallDesc α} {code : Code} {s : Running}

/-- The call's memory: its stack and mutable buffers, then its shared buffers and statics. -/
abbrev CallDesc.Mine (d : CallDesc α) (s : Running) (p : BitVec 64) : Prop :=
  ∃ b ∈ d.owned s.cpu ++ d.inputs s, b.Has p

/-- `s` in a process that may use the call's memory and nothing else. -/
abbrev CallDesc.alone (d : CallDesc α) (s : Running) : Running :=
  { s with loads := d.Mine s, stores := fun p => ∃ b ∈ d.owned s.cpu, b.Has p }

/-- The rule describes such a process too. -/
theorem Entry.least (h : Entry d code s) : Entry d code (d.alone s) :=
  { h with loads := fun b m _ q => ⟨b, m, q⟩, stores := fun b m _ q => ⟨b, m, q⟩ }

/-- So a proof for every entry has a run that loads and stores only in the call's memory. -/
theorem Entry.inside (h : Entry d code s) (proof : ∀ s, Entry d code s → ∃ pcs u, code.Runs s pcs u)
    (low : ∀ p w, s.image.fetch p = some w → p.toNat < 2 ^ 55) (exit : (code.exit s.cpu).toNat < 2 ^ 55) :
    ∃ pcs u, code.Runs (d.alone s) pcs u ∧ ∀ p ∈ u.cpu.trace, p ∈ s.cpu.trace ∨ d.Mine s p := by
  obtain ⟨pcs, u, run⟩ := proof _ h.least
  refine ⟨pcs, u, run, fun p m => ?_⟩
  rcases Trial.Model.stays run.1 low (run.2 ▸ exit) p m with h | h | ⟨b, m, q⟩
  · exact .inl h
  · exact .inr h
  · exact .inr ⟨b, List.mem_append_left _ m, q⟩

end rind.aarch64.aapcs64

/-- info: 'rind.aarch64.aapcs64.Entry.inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.aapcs64.Entry.inside
