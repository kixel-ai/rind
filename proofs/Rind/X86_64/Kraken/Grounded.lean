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
relates their registers and memory, and `Holds` puts the linker's names in
the state. A routine that calls needs room below its stack. -/
structure Enters {lib : Library} {T : Text} (S : Site N lib T) (code : VG.Prog isa) (s : State) (k : MachineData) :
    Prop where
  same : Matches s.vg k
  link : S.linkage.Holds k.dmem s
  clear : code.calls ≠ [] → Clear s

/-- A contract that says nothing of the unknowns. The machine picks them. -/
structure Blind (Pre : State → Prop) (Post : State → State → Prop) : Prop where
  pre : ∀ {s} U, Pre s → Pre (fed s U)
  post : ∀ {s t} U, Post (fed s U) t → Post s (fed t s.vg.unknowns)

/-- A routine's contract, of the machine rather than of the source's model.
`possible` keeps `correct` from holding for want of a machine to run on. -/
structure Grounded (N : Needs) (code : VG.Prog isa)
    (Pre : State → Prop) (Post : State → State → Prop) : Prop where
  runs : (text code).runs N (library code) code = true
  blind : Blind Pre Post
  source : ∀ s, Pre s → ∃ l t, VG.Exec isa code s l t ∧ Post s t
  possible : ∃ (S : Site N (library code) (text code)) (s : State) (k : MachineData), Enters S code s k ∧ Pre s
  correct : ∀ (S : Site N (library code) (text code)) {s k}, Enters S code s k → Pre s →
    Eventually (step1 S.program.toExecutable) (fun out => ∃ t, Post s t ∧ Result k t S.stop out)
      ⟨k, S.start⟩

/-- What the kernel evaluates, in one pass over the texts: the routine's own
runs it, and it links beside the functions it calls. -/
def checks (N : Needs) (code : VG.Prog isa) : Bool :=
  (text code).runs N (library code) code && (text code).links N (library code)

/-- A routine that calls nothing asks nothing of the stack below it. -/
theorem leaf {code : VG.Prog isa} {s : State} (h : code.calls = []) : code.calls ≠ [] → Clear s :=
  fun n => absurd h n

theorem grounded (checked : checks N code = true) (plain : N.statics = [])
    {Pre : State → Prop} {Post : State → State → Prop} (blind : Blind Pre Post) {start : State}
    (starts : Starts Pre start) (clear : code.calls ≠ [] → Clear start)
    (proven : ∀ s, Pre s → ∃ l t, VG.Exec isa code s l t ∧ Post s t) : Grounded N code Pre Post := by
  obtain ⟨runs, links⟩ := Bool.and_eq_true_iff.mp checked
  refine ⟨runs, blind, proven, ?_, fun S s k h pre => ?_⟩
  · obtain ⟨k, same, mapped⟩ := machine_exists start starts.fits
    obtain ⟨S, named⟩ := Site.beside start.vg.syms links
    have none : S.linkage.regions = [] := by
      change VG.Abi.constRegions S.addr N.statics = []
      rw [plain]; rfl
    refine ⟨S, start, k, ⟨same, ?_, clear⟩, starts.pre⟩
    refine ⟨fun n hn => (named n hn).symm, ?_, ?_, ?_, ?_, ?_, fun _ => mapped⟩
    · change ∀ c ∈ N.statics, _
      rw [plain]; exact fun _ h => nomatch h
    · rw [none]; exact fun _ h => nomatch h
    · change VG.Abi.constsHeld start.vg.mem S.addr N.statics
      rw [plain]; exact fun _ h => nomatch h
    · rw [none]; exact fun _ h => nomatch h
    · rw [none]; exact fun _ h => nomatch h
  · obtain ⟨U, run⟩ := Text.correct runs S h.same h.link h.clear fun U => proven _ (blind.pre U pre)
    exact eventually_weaken _ _ _ _ (fun _ ⟨t, post, pc, df, ext, same⟩ =>
      ⟨_, blind.post U post, pc, df, ext, same.fed _⟩) run

/-- info: 'Rind.X86_64.Ground.grounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms grounded

end Rind.X86_64.Ground
