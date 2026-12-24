module

public import VerifiedGarbage.Proof.Framework.Semantics

/-!
# Code up to how its blocks are cut

`Code.merge c` is `c` with its sequences in one order and its adjacent blocks
joined. It runs as `c` does, with the same leakage (`Exec.merge`), so two
codes with the same `merge` differ only in how their straight-line code is
cut into blocks and their sequences are grouped, and what is verified of one
holds of the other (`Verified.of_merge`): a step towards making part of a
block a function of its own.
-/

@[expose] public section

namespace VG

/-- The block `x`, then `k`, joined with the block `k` starts with, if any. -/
def Code.consBlock {I C : Type} (x : List I) : Code I C → Code I C
  | .block y => .block (x ++ y)
  | .seq (.block y) r => .seq (.block (x ++ y)) r
  | k => .seq (.block x) k

/-- `c`, then `k`, with adjacent blocks joined. -/
def Code.mergeK {I C : Type} : Code I C → Code I C → Code I C
  | .block x, k => Code.consBlock x k
  | .seq a b, k => a.mergeK (b.mergeK k)
  | .ite c t e, k => .seq (.ite c (t.mergeK (.block [])) (e.mergeK (.block []))) k
  | .loop b c, k => .seq (.loop (b.mergeK (.block [])) c) k
  | .call n b, k => .seq (.call n (b.mergeK (.block []))) k
  | .frame i b j, k => .seq (.frame i (b.mergeK (.block [])) j) k
  | .icall i n b nx, k => .seq (.icall i n b nx) k

/-- `c` with adjacent blocks joined. -/
def Code.merge {I C : Type} (c : Code I C) : Code I C := c.mergeK (.block [])

variable {M : ISA}

theorem Exec.seq_assoc {a b c : Prog M} {s s' : M.State} {t : List Leak} :
    Exec M (.seq (.seq a b) c) s t s' ↔ Exec M (.seq a (.seq b c)) s t s' := by
  constructor
  · rintro (_ | ⟨_ | ⟨ha, hb⟩, hc⟩)
    rw [List.append_assoc]; exact .seq ha (.seq hb hc)
  · rintro (_ | ⟨ha, _ | ⟨hb, hc⟩⟩)
    rw [← List.append_assoc]; exact .seq (.seq ha hb) hc

theorem Exec.seq_block_nil {c : Prog M} {s s' : M.State} {t : List Leak} :
    Exec M (.seq c (.block [])) s t s' ↔ Exec M c s t s' := by
  constructor
  · intro h
    cases h with | seq hc hb =>
    cases hb with | block hb =>
    cases hb
    rw [List.append_nil]; exact hc
  · intro hc
    rw [← List.append_nil t]; exact .seq hc (.block rfl)

theorem Exec.block_append {x y : List M.Instr} {s s' : M.State} {t : List Leak} :
    Exec M (.block (x ++ y)) s t s' ↔ Exec M (.seq (.block x) (.block y)) s t s' := by
  constructor
  · intro h
    cases h with | block h =>
    rw [execBlock_append] at h
    obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, hq, h⟩ := Option.map_eq_some_iff.mp h
    cases h
    exact .seq (.block hp) (.block hq)
  · intro h
    cases h with | seq hx hy =>
    cases hx with | block hx =>
    cases hy with | block hy =>
    refine .block ?_
    rw [execBlock_append, hx, Option.bind_some, hy]; rfl

theorem Exec.seq_congr_left {a a' b : Prog M} (h : ∀ s t s', Exec M a s t s' ↔ Exec M a' s t s')
    {s s' : M.State} {t : List Leak} : Exec M (.seq a b) s t s' ↔ Exec M (.seq a' b) s t s' := by
  constructor
  · rintro (_ | ⟨ha, hb⟩); exact .seq ((h _ _ _).mp ha) hb
  · rintro (_ | ⟨ha, hb⟩); exact .seq ((h _ _ _).mpr ha) hb

theorem Exec.seq_congr_right {a b b' : Prog M} (h : ∀ s t s', Exec M b s t s' ↔ Exec M b' s t s')
    {s s' : M.State} {t : List Leak} : Exec M (.seq a b) s t s' ↔ Exec M (.seq a b') s t s' := by
  constructor
  · rintro (_ | ⟨ha, hb⟩); exact .seq ha ((h _ _ _).mp hb)
  · rintro (_ | ⟨ha, hb⟩); exact .seq ha ((h _ _ _).mpr hb)

theorem Exec.loop_mono {b b' : Prog M} {c : M.Cond} (h : ∀ s t s', Exec M b s t s' → Exec M b' s t s')
    {s s' : M.State} {t : List Leak} (he : Exec M (.loop b c) s t s') : Exec M (.loop b' c) s t s' := by
  generalize hL : (Code.loop b c : Prog M) = L at he
  induction he with
  | loopExit hb hc => cases hL; exact .loopExit (h _ _ _ hb) hc
  | loopNext hb hc _ _ ih => cases hL; exact .loopNext (h _ _ _ hb) hc (ih rfl)
  | _ => cases hL

theorem Exec.consBlock {x : List M.Instr} {k : Prog M} {s s' : M.State} {t : List Leak} :
    Exec M (Code.consBlock x k) s t s' ↔ Exec M (.seq (.block x) k) s t s' := by
  unfold Code.consBlock
  split
  · exact Exec.block_append
  · exact (Exec.seq_congr_left fun _ _ _ => Exec.block_append).trans Exec.seq_assoc
  · exact Iff.rfl

theorem Exec.mergeK {c : Prog M} : ∀ {k : Prog M} {s s' : M.State} {t : List Leak},
    Exec M (c.mergeK k) s t s' ↔ Exec M (.seq c k) s t s' := by
  have nil : ∀ {c : Prog M}, (∀ {k : Prog M} {s s' : M.State} {t : List Leak},
      Exec M (c.mergeK k) s t s' ↔ Exec M (.seq c k) s t s') →
      ∀ s t s', Exec M (c.mergeK (.block [])) s t s' ↔ Exec M c s t s' :=
    fun h _ _ _ => h.trans Exec.seq_block_nil
  induction c with
  | block x => intro k s s' t; exact Exec.consBlock
  | seq a b iha ihb =>
    intro k s s' t
    exact (iha.trans (Exec.seq_congr_right fun _ _ _ => ihb)).trans Exec.seq_assoc.symm
  | ite c t e iht ihe =>
    intro k s s' tr
    refine Exec.seq_congr_left fun s t s' => ⟨?_, ?_⟩
    · rintro (_ | _ | ⟨hc, h⟩ | ⟨hc, h⟩)
      · exact .iteT hc ((nil iht _ _ _).mp h)
      · exact .iteF hc ((nil ihe _ _ _).mp h)
    · rintro (_ | _ | ⟨hc, h⟩ | ⟨hc, h⟩)
      · exact .iteT hc ((nil iht _ _ _).mpr h)
      · exact .iteF hc ((nil ihe _ _ _).mpr h)
  | loop b c ih =>
    intro k s s' t
    exact Exec.seq_congr_left fun s t s' =>
      ⟨Exec.loop_mono fun _ _ _ => (nil ih _ _ _).mp, Exec.loop_mono fun _ _ _ => (nil ih _ _ _).mpr⟩
  | call n b ih =>
    intro k s s' t
    refine Exec.seq_congr_left fun s t s' => ⟨?_, ?_⟩
    · intro h; cases h with | call h₁ h h₂ => exact .call h₁ ((nil ih _ _ _).mp h) h₂
    · intro h; cases h with | call h₁ h h₂ => exact .call h₁ ((nil ih _ _ _).mpr h) h₂
  | frame i b j ih =>
    intro k s s' t
    refine Exec.seq_congr_left fun s t s' => ⟨?_, ?_⟩
    · intro h; cases h with | frame h₁ h h₂ => exact .frame h₁ ((nil ih _ _ _).mp h) h₂
    · intro h; cases h with | frame h₁ h h₂ => exact .frame h₁ ((nil ih _ _ _).mpr h) h₂
  | icall i n b nx _ _ => intro k s s' t; exact Iff.rfl

/-- `c.merge` runs as `c` does, with the same leakage. -/
theorem Exec.merge {c : Prog M} {s s' : M.State} {t : List Leak} : Exec M c.merge s t s' ↔ Exec M c s t s' :=
  Exec.mergeK.trans Exec.seq_block_nil

/-- Code that differs from verified code only in how it is cut into blocks is
verified. -/
theorem Verified.of_merge {T : Target} {old c : Prog T.isa} {k : Contract T.isa} (he : c.merge = old.merge)
    (h : Verified T old k) : Verified T c k := by
  have hx : ∀ {s s' t}, Exec T.isa c s t s' ↔ Exec T.isa old s t s' := fun {_ _ _} =>
    Exec.merge.symm.trans (by rw [he]; exact Exec.merge)
  obtain ⟨hcor, hct, hsat⟩ := h
  refine ⟨fun s hs => ?_, fun s₁ s₂ t₁ t₂ s₁' s₂' h₁ h₂ hp e₁ e₂ =>
    hct _ _ _ _ _ _ h₁ h₂ hp (hx.mp e₁) (hx.mp e₂), hsat⟩
  obtain ⟨t, s', e, r⟩ := hcor s hs
  exact ⟨t, s', hx.mpr e, r⟩

end VG
