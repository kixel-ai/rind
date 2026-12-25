module
public import Rind.X86_64.Kraken.Calls

/-!
# From an inline block's contract to what Rust may conclude

`Rind.X86_64.Kraken.Calls` for `Rind.X86_64.Kraken.Block`: a block's proof ends
where its text does, so it needs `Grounded` alone, and its contract must keep
every register the block does not list.
-/

@[expose] public section
namespace Rind.X86_64.Ground
open Aeneas.Std rind rind.abi rind.x86_64 rind.x86_64.kraken

/-- The lines are a block's text, and nothing more. -/
abbrev bindsBlock := bindsTo List.isEmpty

variable {α : Type} [rind.abi.Layout α]

/-- The model names the sixteen registers of each half apart. -/
theorem vector_cases (r : RegMm) : (∃ x, vec x = r) ∨ ∃ x, high x = r := by
  cases r
  exacts [
    .inl ⟨.xmm0, rfl⟩, .inl ⟨.xmm1, rfl⟩, .inl ⟨.xmm2, rfl⟩, .inl ⟨.xmm3, rfl⟩,
    .inl ⟨.xmm4, rfl⟩, .inl ⟨.xmm5, rfl⟩, .inl ⟨.xmm6, rfl⟩, .inl ⟨.xmm7, rfl⟩,
    .inl ⟨.xmm8, rfl⟩, .inl ⟨.xmm9, rfl⟩, .inl ⟨.xmm10, rfl⟩, .inl ⟨.xmm11, rfl⟩,
    .inl ⟨.xmm12, rfl⟩, .inl ⟨.xmm13, rfl⟩, .inl ⟨.xmm14, rfl⟩, .inl ⟨.xmm15, rfl⟩,
    .inr ⟨.xmm16, rfl⟩, .inr ⟨.xmm17, rfl⟩, .inr ⟨.xmm18, rfl⟩, .inr ⟨.xmm19, rfl⟩,
    .inr ⟨.xmm20, rfl⟩, .inr ⟨.xmm21, rfl⟩, .inr ⟨.xmm22, rfl⟩, .inr ⟨.xmm23, rfl⟩,
    .inr ⟨.xmm24, rfl⟩, .inr ⟨.xmm25, rfl⟩, .inr ⟨.xmm26, rfl⟩, .inr ⟨.xmm27, rfl⟩,
    .inr ⟨.xmm28, rfl⟩, .inr ⟨.xmm29, rfl⟩, .inr ⟨.xmm30, rfl⟩, .inr ⟨.xmm31, rfl⟩]

/-- What Rust may conclude from a bound block that calls nothing. -/
theorem blockSound {N : Needs} {code : VG.Prog isa} {Pre : State → Prop} {Post : State → State → Prop} {b : kraken.Block α}
    (run : b.Sound) (block : Grounded N code Pre Post) (plain : N.statics = []) (calls : code.calls = [])
    (allow : b.code.all (allowed ·.directive) = true) (bound : bindsBlock N code b.code = true) {Q : α → Prop}
    (enter : ∀ s, Started b.desc.toCallDesc s → Pre s)
    (leave : ∀ s t, Started b.desc.toCallDesc s → Post s t →
      ((∀ r, reg r ∉ b.desc.clobbers → t.vg.gpr r = s.vg.gpr r) ∧
        (∀ r, vec r ∉ b.desc.vectors → t.vg.zmm r = s.vg.zmm r) ∧
        ∀ r, high r ∉ b.desc.vectors → (t.vg.zmmHiH r, t.vg.ymmH r) = (s.vg.zmmHiH r, s.vg.ymmH r)) ∧
        ∀ r, b.desc.model.Returned (place s) t.vg.mem r → Q r) : WP.spec b.rust Q := by
  refine run Q ⟨allow, fun prog _ n held k entry => ?_⟩
  let _ := prog.toExecutable.labels
  simp only [bindsTo, Bool.and_eq_true] at bound
  obtain ⟨⟨same, unaligned⟩, runs⟩ := bound
  have length : ((text code).relabel b.code).length = b.code.length := by
    obtain ⟨-, tail, short⟩ := Text.lines_get same
    have := List.length_eq_zero_iff.mpr (List.isEmpty_iff.mp tail)
    rw [List.length_drop] at this
    omega
  let S : Site N [] ((text code).relabel b.code) :=
    ⟨prog, inferInstance, n, Text.sits same unaligned held, fun _ h => nomatch h⟩
  let s := source b.desc.toCallDesc prog k
  have start : Started b.desc.toCallDesc s := .of entry
  have enters : Enters S code s k := Started.enters S plain calls entry
  obtain ⟨places⟩ := Text.places runs S
  obtain ⟨U, _, _, t, run, post⟩ := places.follows enters.clear fun U => block.source _ (block.blind.pre U (enter s start))
  obtain ⟨⟨gprs, low, up⟩, result⟩ := leave s _ start (block.blind.post U post)
  have rel : Matches s.vg k := enters.same
  refine eventually_weaken _ _ _ _ ?_ (Started.ends entry (places.path (enters.link.fed U) run))
  rintro ⟨out, _⟩ ⟨⟨rfl, df, mem⟩, rel', read⟩
  refine ⟨⟨?_, fun r keep => ?_, fun r keep => ?_, mem, df⟩, fun r returned => result r (read r returned)⟩
  · change (span prog (n + _)).lower = _
    rw [length]; rfl
  · rw [← reg_gprOf r] at keep ⊢
    exact (rel'.gpr _).trans ((gprs _ keep).trans (rel.gpr _).symm)
  · obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := vector_cases r
    · exact (rel'.zmm x).trans ((low x keep).trans (rel.zmm x).symm)
    · have := up x keep
      simp only [Prod.mk.injEq] at this
      refine (rel'.upper x).trans (Eq.trans ?_ (rel.upper x).symm)
      exact congrArg₂ (· ++ ·) this.1 this.2

/-- Some program holds the block, with a machine that starts it as described,
and whatever it leaves is some result. -/
def _root_.rind.x86_64.kraken.Block.Possible (b : kraken.Block α) : Prop :=
  (∃ (prog : Program) (_ : Kraken.WellFormedLayout prog) (n : Nat) (k : MachineData),
    Holds b.code prog n ∧ letI := prog.toExecutable.labels; b.desc.Start k) ∧
  ∀ [Kraken.Labels] (k : MachineData) (stop : Int64) (out : MachineState), b.desc.Start k → b.desc.Stop k stop out →
    ∃ r, b.desc.Returned k out.data r

/-- The function with the same code and places is possible, and it asks more of its entry. -/
theorem blockPossible {b : kraken.Block α} (sym : String) (one : ∀ a ∈ b.desc.args, ∀ l, a.1 = .symbol l → l = sym)
    (ok : links sym b.code = true) : b.Possible := by
  obtain ⟨prog, layout, n, k, ra, held, entry⟩ := (possible (c := ⟨b.rust, b.code, b.desc.toCallDesc⟩) sym one ok).1
  let _ := prog.toExecutable.labels
  exact ⟨⟨prog, layout, n, k, held, entry.start⟩, fun _ _ _ _ _ => b.desc.onto _ _⟩

/-- info: 'Rind.X86_64.Ground.blockSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms blockSound

/-- info: 'Rind.X86_64.Ground.blockPossible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms blockPossible

end Rind.X86_64.Ground
