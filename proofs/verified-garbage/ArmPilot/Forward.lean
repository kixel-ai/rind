module
public import ArmPilot.Relation

/-!
A successful VG step and its RindIsa embedding refine the same word.
The PC increment is the non-branch path of __InstructionExecute in
fetch.sail (ThisInstrLength() is 32). These are single-step theorems.
-/

@[expose] public section
namespace ArmPilot
open VG.AArch64

abbrev Execution := Fields → Machine → Option Machine

def step (execute : Execution) (w : BitVec 32) (a : Machine) : Option Machine := do
  let b ← execute (← dispatch w) a
  return { b with pc := b.pc + 4 }

/-- EL0 data effects and control flow, including both registers absent from VG. -/
abbrev After (s : State) (a b : Machine) (addresses : List VG.Addr) :=
  Effects s a b addresses (a.pc + 4)

def Refines (execute : Execution) (i : Instr) : Prop :=
  ∃ w : BitVec 32, i.encode = some [w.toNat] ∧
    ∀ s a t, Related s a → exec i s = some t →
      ∃ b, step execute w a = some b ∧ After t a b (addrs i s)

theorem Decodes.refines {execute : Execution} {i f} (word : Decodes i f)
    (run : ∀ s a t, Related s a → exec i s = some t →
      ∃ b, execute f a = some b ∧ Result t a b (addrs i s)) : Refines execute i := by
  obtain ⟨w, enc, dec⟩ := word
  refine ⟨w, enc, ?_⟩
  intro s a t h ok
  obtain ⟨b, hb, r⟩ := run s a t h ok
  refine ⟨{ b with pc := b.pc + 4 }, by simp [step, dec, hb], ?_⟩
  exact ⟨⟨r.gpr, r.sp, r.nzcv, r.dit, r.low, r.mem⟩, r.x18, r.x29, r.vl,
    congrArg (· + 4) r.pc, r.trace⟩

def RindRelated (s : Rind.AArch64.State) (a : Machine) : Prop :=
  Related s.vg a ∧ a.x 29 = s.x29

def RindRefines (execute : Execution) (i : Rind.AArch64.Instr) : Prop :=
  ∃ w : BitVec 32, i.encode = some [w.toNat] ∧
    ∀ s a t, RindRelated s a → Rind.AArch64.exec i s = some t →
      ∃ b, step execute w a = some b ∧ After t.vg a b (Rind.AArch64.addrs i s) ∧ RindRelated t b

theorem Refines.rind {execute i} (h : Refines execute i) : RindRefines execute (.vg i) := by
  obtain ⟨w, enc, run⟩ := h
  refine ⟨w, enc, ?_⟩
  intro s a t rel ok
  simp only [Rind.AArch64.exec, Option.map_eq_some_iff] at ok
  obtain ⟨g, hg, rfl⟩ := ok
  obtain ⟨b, hb, r⟩ := run s.vg a g rel.1 hg
  exact ⟨b, hb, r, r.toRelated, r.x29.trans rel.2⟩

end ArmPilot
