module
public import Rind.X86_64.Kraken.Emit
public import Rind.X86_64.Kraken.Machine

/-!
# A proven routine at the addresses the linker chose

`grounded` turns a routine's proof over RindIsa into one over Kraken. From
any entry state it covers, at any `Site`, the linked text reaches its end in
a state the routine's postcondition relates to the entry. What the unaudited
observer sees is in `Oblivious.lean`, so no functional claim rests on it.
-/

@[expose] public section
namespace Rind.X86_64.Ground

variable {N : Needs} {code : VG.Prog isa}

/-- What the machine `k` shares with the source's entry state `s`. `Matches`
relates their registers and memory, `Holds` puts the linker's names in the
state, and `Calm` picks the source's run in which released stack keeps what
the machine leaves there. -/
structure Enters {T : Text} (S : Site N T) (code : VG.Prog isa) (s : State) (k : MachineData) : Prop where
  same : Matches s.vg k
  link : S.linkage.Holds k.dmem s
  calm : Calm code s

/-- A routine's contract, of the machine rather than of the source's model.
`possible` keeps `correct` from holding for want of a machine to run on. -/
structure Grounded (N : Needs) (code : VG.Prog isa)
    (Pre : State → Prop) (Post : State → State → Prop) : Prop where
  runs : (text code).runs N code = true
  source : ∀ s, Pre s → ∃ l t, VG.Exec isa code s l t ∧ Post s t
  possible : ∃ (S : Site N (text code)) (s : State) (k : MachineData), Enters S code s k ∧ Pre s
  correct : ∀ (S : Site N (text code)) {s k}, Enters S code s k → Pre s →
    Eventually (step1 S.program.toExecutable) (fun out => ∃ t, Post s t ∧ Result k t S.stop out)
      ⟨k, S.start⟩

/-- What the kernel evaluates, in one pass over the routine's text: it runs
the routine and can sit beside the one symbol it names. -/
def checks (N : Needs) (code : VG.Prog isa) : Bool :=
  (text code).runs N code && (text code).names (N.symbols.headD "")

theorem grounded (checked : checks N code = true) (free : code.calls = []) (plain : N.statics = [])
    {Pre : State → Prop} {Post : State → State → Prop} {start : State} (starts : Starts Pre start)
    (proven : ∀ s, Pre s → ∃ l t, VG.Exec isa code s l t ∧ Post s t) : Grounded N code Pre Post := by
  obtain ⟨runs, named⟩ := Bool.and_eq_true_iff.mp checked
  refine ⟨runs, proven, ?_, fun S s k h pre => ?_⟩
  · obtain ⟨k, same, mapped⟩ := machine_exists start starts.fits
    let S := Site.beside N _ start.vg.syms (Bool.and_eq_true_iff.mp runs).1 named
    have none : S.linkage.regions = [] := by
      change VG.Abi.constRegions start.vg.syms N.statics = []
      rw [plain]; rfl
    refine ⟨S, start, k, ⟨same, ?_, .inr starts.zeros⟩, starts.pre⟩
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_, fun _ => mapped⟩
    · rw [none]; exact fun _ h => nomatch h
    · change VG.Abi.constsHeld start.vg.mem start.vg.syms N.statics
      rw [plain]; exact fun _ h => nomatch h
    · rw [none]; exact fun _ h => nomatch h
    · rw [none]; exact fun _ h => nomatch h
  · obtain ⟨_, t, e, post⟩ := proven s pre
    exact eventually_weaken _ _ _ _ (fun _ r => ⟨t, post, r⟩) (Text.correct runs S h.same h.link free h.calm e)

/-- info: 'Rind.X86_64.Ground.grounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms grounded

end Rind.X86_64.Ground
