module
public import Rind.Asm
public import VerifiedGarbage.Proof.Framework.Mem
public meta import Lean.Meta.Tactic.Simp.Attr
public import Lean.Meta.Tactic.Simp.RegisterCommand
@[expose] public section

/-! # Triples for assembly programs, on any machine

What a proof of an assembly routine needs before it says anything about the
routine, over any `VG.ISA`, so for x86_64 and AArch64 alike. Start here rather
than writing a local `Runs`, `Pub` or `Pre`:

* `Runs M c A B` is the triple for a structured program. `A` and `B` relate the
  state on entry to the routine, `o`, to the state now, `s`, so an invariant can
  speak of the secret inputs. The trace is chosen *before* `o` and `s`: one
  trace serves every state `A` allows, so a proof of `Runs` is a proof of
  constant time as well as of the result (`Runs.constantTime`). Put in `A` only
  what is public or already fixed.
* `Runs.seq`, `Runs.assoc`, `Runs.conseq`, `Runs.post`, `Runs.ite` and
  `Runs.loop` follow the program's shape. `Runs.frame` carries a fact the
  program preserves.
* `Keeps P s t` is the parameterized preservation predicate used by frames.
* `Steps M is s t` says that a straight-line block runs from `s` to `t`, with
  any trace. It is for a proof whose constant time comes from a taint check.
  `Steps.range` runs a block made of numbered pieces.
* `PubAgree E s t` says that `s` and `t` are entry states with the same public
  inputs `p`, for a precondition `E p`.
* `MemDisjoint rs a n` says that `n` bytes at `a` meet none of the regions `rs`.

`Rind.Asm.Tactics` has `step_block`, which runs one block, and `frame_solve`,
which closes what a block leaves alone. -/

/-- What an instruction set's `exec` and `addrs` unfold to, for `step_block`. -/
register_simp_attr asm_simp

open VG
namespace rind.asm

/-- A relation between the state on entry to a routine and the state now. -/
abbrev Rel (M : ISA) := M.State → M.State → Prop

/-- A state predicate that a transition preserves. -/
def Keeps (P : M.State → Prop) (s u : M.State) : Prop := P s → P u

theorem Keeps.refl (P : M.State → Prop) (s : M.State) : Keeps P s s := fun h => h

theorem Keeps.trans {P : M.State → Prop} {s u v : M.State} (h : Keeps P s u) (h' : Keeps P u v) :
    Keeps P s v := fun hs => h' (h hs)

/-- From any state `A` allows, `c` runs to one `B` allows, always with the same trace. -/
def Runs (M : ISA) (c : Prog M) (A B : Rel M) : Prop :=
  ∃ tr, ∀ o s, A o s → ∃ u, Exec M c s tr u ∧ B o u

variable {M : ISA} {a b c : Prog M} {A B C D : Rel M}

theorem Runs.seq (ha : Runs M a A B) (hb : Runs M b B C) : Runs M (.seq a b) A C := by
  obtain ⟨ta, ha⟩ := ha
  obtain ⟨tb, hb⟩ := hb
  refine ⟨ta ++ tb, fun o s h => ?_⟩
  obtain ⟨u, e, hu⟩ := ha o s h
  obtain ⟨v, f, hv⟩ := hb o u hu
  exact ⟨_, .seq e f, hv⟩

theorem Runs.conseq (h : Runs M a A B) (pre : ∀ o s, C o s → A o s)
    (post : ∀ o s, B o s → D o s) : Runs M a C D := by
  obtain ⟨tr, h⟩ := h
  refine ⟨tr, fun o s hs => ?_⟩
  obtain ⟨t, e, ht⟩ := h o s (pre o s hs)
  exact ⟨_, e, post o t ht⟩

theorem Runs.post (h : Runs M a A B) (post : ∀ o s, B o s → C o s) : Runs M a A C :=
  h.conseq (fun _ _ h => h) post

/-- Sequencing is associative: the code is right-nested, the proof is often not. -/
theorem Runs.assoc (h : Runs M (.seq (.seq a b) c) A B) : Runs M (.seq a (.seq b c)) A B := by
  obtain ⟨tr, go⟩ := h
  refine ⟨tr, fun o s hs => ?_⟩
  obtain ⟨u, e, hu⟩ := go o s hs
  cases e with
  | seq f g => cases f with
    | seq f₁ f₂ => exact ⟨_, by rw [List.append_assoc]; exact .seq f₁ (.seq f₂ g), hu⟩

/-- A fact the program preserves, from any state `A` allows, stays true around it. -/
theorem Runs.frame {F : Rel M} (h : Runs M a A B)
    (keep : ∀ o s tr u, A o s → Exec M a s tr u → Keeps (F o) s u) :
    Runs M a (fun o s => A o s ∧ F o s) (fun o s => B o s ∧ F o s) := by
  obtain ⟨tr, h⟩ := h
  refine ⟨tr, fun o s ⟨hs, hf⟩ => ?_⟩
  obtain ⟨u, e, hu⟩ := h o s hs
  exact ⟨u, e, hu, keep o s tr u hs e hf⟩

/-- A branch every allowed state takes the same way. -/
theorem Runs.ite {q : M.Cond} (taken : Bool) (test : ∀ o s, A o s → M.eval q s = some taken)
    (h : Runs M (if taken then a else b) A B) : Runs M (.ite q a b) A B := by
  obtain ⟨tr, h⟩ := h
  refine ⟨.branch taken :: tr, fun o s hs => ?_⟩
  obtain ⟨u, e, hu⟩ := h o s hs
  have ev := test o s hs
  cases taken
  · exact ⟨u, .iteF ev e, hu⟩
  · exact ⟨u, .iteT ev e, hu⟩

/-- `do c while q` from an invariant: iteration `j` of `n` leaves `I (j + 1)`,
and goes round again while `j + 1 < n`. -/
theorem Runs.loop {q : M.Cond} (I : Nat → Rel M) (n : Nat)
    (step : ∀ j, j < n → Runs M c (I j)
      fun o s => I (j + 1) o s ∧ M.eval q s = some (decide (j + 1 < n))) :
    ∀ j, j < n → Runs M (.loop c q) (I j) (I n) := by
  suffices ∀ k j, j + k = n → j < n → Runs M (.loop c q) (I j) (I n) from
    fun j hj => this (n - j) j (by omega) hj
  intro k
  induction k with
  | zero => intro j eq hj; omega
  | succ k ih =>
    intro j eq hj
    obtain ⟨t, ht⟩ := step j hj
    by_cases h : j + 1 < n
    · obtain ⟨u, hu⟩ := ih (j + 1) (by omega) h
      refine ⟨t ++ .branch true :: u, fun o s hs => ?_⟩
      obtain ⟨v, e, hv, he⟩ := ht o s hs
      obtain ⟨w, f, hw⟩ := hu o v hv
      exact ⟨_, .loopNext e (by simpa [h] using he) f, hw⟩
    · refine ⟨t ++ [.branch false], fun o s hs => ?_⟩
      obtain ⟨v, e, hv, he⟩ := ht o s hs
      exact ⟨_, .loopExit e (by simpa [h] using he), by rwa [show n = j + 1 by omega]⟩

/-- One block, from its run. -/
theorem block {is : List M.Instr} {s u : M.State} {tr : List Leak} {Q : M.State → Prop}
    (e : execBlock M is s = some (u, tr)) (h : Q u) :
    ∃ t, Exec M (.block is) s tr t ∧ Q t := ⟨_, .block e, h⟩

/-! ## The theorems about a routine -/

/-- The routine started in `s`, when the state on entry is the state now. -/
theorem Runs.correct {P : M.State → Prop} (h : Runs M c (fun o s => P o ∧ s = o) B)
    {s : M.State} (hs : P s) : ∃ tr u, Exec M c s tr u ∧ B s u := by
  obtain ⟨tr, go⟩ := h
  exact ⟨tr, go s s ⟨hs, rfl⟩⟩

/-- Two entry states with the same public inputs, for a precondition `E p`. -/
def PubAgree {α σ : Type} (E : α → σ → Prop) (s t : σ) : Prop := ∃ p, E p s ∧ E p t

/-- A triple for each choice of public inputs is constant time in everything else. -/
theorem Runs.constantTime {α : Type} {E : α → M.State → Prop} {B : α → Rel M}
    (h : ∀ p, Runs M c (fun o s => E p o ∧ s = o) (B p)) :
    ConstantTime M (fun s => ∃ p, E p s) (PubAgree E) c := by
  rintro s t _ _ _ _ _ _ ⟨p, hs, ht⟩ es et
  obtain ⟨tr, go⟩ := h p
  obtain ⟨_, fs, _⟩ := go s s ⟨hs, rfl⟩
  obtain ⟨_, ft, _⟩ := go t t ⟨ht, rfl⟩
  exact (exec_det es fs).1.trans (exec_det et ft).1.symm

/-! ## Straight-line blocks, with any trace -/

/-- The block runs from `s` to `t`. -/
def Steps (M : ISA) (is : List M.Instr) (s t : M.State) : Prop :=
  ∃ tr, execBlock M is s = some (t, tr)

theorem Steps.append {is js : List M.Instr} {s t u : M.State} (ha : Steps M is s t)
    (hb : Steps M js t u) : Steps M (is ++ js) s u := by
  obtain ⟨_, h⟩ := ha
  obtain ⟨_, h'⟩ := hb
  exact ⟨_, by rw [execBlock_append, h, Option.bind_some, h']; rfl⟩

theorem Steps.of {is : List M.Instr} {s u : M.State} {P : M.State → Prop} {tr : List Leak}
    (h : execBlock M is s = some (u, tr)) (hu : P u) : ∃ t, Steps M is s t ∧ P t :=
  ⟨u, ⟨tr, h⟩, hu⟩

/-- A block made of `m` pieces, each taking `Q` one step further. -/
theorem Steps.range (f : Nat → List M.Instr) (Q : Nat → M.State → Prop) {s : M.State} (h0 : Q 0 s) :
    ∀ m, (∀ j u, j < m → Q j u → ∃ u', Steps M (f j) u u' ∧ Q (j + 1) u') →
      ∃ u, Steps M ((List.range m).flatMap f) s u ∧ Q m u
  | 0, _ => ⟨s, ⟨[], rfl⟩, h0⟩
  | m + 1, step => by
    obtain ⟨u, r, q⟩ := Steps.range f Q h0 m (fun j u hj => step j u (by omega))
    obtain ⟨u', r', q'⟩ := step m u (by omega) q
    refine ⟨u', ?_, q'⟩
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact r.append r'

/-! ## Memory -/

/-- `n` bytes at `a` meet none of the regions `rs`. -/
def MemDisjoint (rs : List Region) (a : Addr) (n : Nat) : Prop :=
  ∃ r : Region, r.Contains a n ∧ ∀ q ∈ rs, r.Disjoint q

/-- What a routine that writes only `rs` leaves, read back. -/
theorem MemDisjoint.readW {rs : List Region} {a : Addr} {w : Nat} {m m' : Mem}
    (h : MemDisjoint rs a (w / 8)) (f : VG.Frame rs m m') (hw : w / 8 < 2 ^ 64) :
    m'.readW a w = m.readW a w := by
  obtain ⟨_, hr, sep⟩ := h
  exact f.readW hr sep hw

end rind.asm
