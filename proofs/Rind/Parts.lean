module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# Associated data in parts

`mid::util`'s `total_len` and `sole_part`, which the AES and ChaCha20
translations each hold a copy of. The lemmas take the translated body as a
hypothesis, so one proof serves both.
-/

namespace rind

/-- The bytes of `parts`, one after another. -/
def joined (parts : Slice (Slice U8)) : List U8 := parts.val.flatMap (·.val)

/-- The bytes of the `n` parts from `i` on. -/
def joinedRange (parts : Slice (Slice U8)) (i n : Nat) : List U8 := ((parts.val.drop i).take n).flatMap (·.val)

theorem joinedRange_all (parts : Slice (Slice U8)) : joinedRange parts 0 parts.val.length = joined parts := by
  simp [joinedRange, joined]

theorem joinedRange_zero (parts : Slice (Slice U8)) (i : Nat) : joinedRange parts i 0 = [] := by
  simp [joinedRange]

theorem joinedRange_one (parts : Slice (Slice U8)) (i : Nat) (h : i < parts.val.length) :
    joinedRange parts i 1 = parts.val[i].val := by
  rw [joinedRange, List.drop_eq_getElem_cons h, List.take_succ_cons, List.take_zero, List.flatMap_singleton]

theorem joinedRange_add (parts : Slice (Slice U8)) (i a b : Nat) :
    joinedRange parts i (a + b) = joinedRange parts i a ++ joinedRange parts (i + a) b := by
  rw [joinedRange, List.take_add, List.flatMap_append, List.drop_drop, joinedRange, joinedRange]

/-- Associated data past AES-GCM's limit of 2^61 - 1 bytes, or past what a
`usize` counts, which only parts that overlap can be. -/
def gcm.AadTooLong (aad : Slice (Slice U8)) : Prop :=
  2 ^ 61 ≤ (joined aad).length ∨ Usize.max < (joined aad).length

instance (aad : Slice (Slice U8)) : Decidable (gcm.AadTooLong aad) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- One slice of associated data, as a caller of the AEAD API writes it. -/
theorem joined_one (s : Slice U8) (parts : Slice (Slice U8)) (h : parts.val = [s]) :
    joined parts = s.val := by
  simp [joined, h]

/-- `total_len_from` adds the lengths of the `n` parts from `i` on, or fails
where the sum is past `usize::MAX`. -/
theorem total_len_from_spec {E : Type} (err : E)
    (f : Slice (Slice U8) → Usize → Usize → Usize → Result (core.result.Result Usize E))
    (hf : ∀ parts i n total, f parts i n total =
      if n > 1#usize then do
        let half ← n / 2#usize
        let r ← f parts i half total
        match r with
        | core.result.Result.Ok total1 => do
          let i1 ← i + half
          let i2 ← n - half
          f parts i1 i2 total1
        | core.result.Result.Err _ => ok r
      else if n = 1#usize then do
        let s ← Slice.index_usize parts i
        let o ← lift (Usize.checked_add total (Slice.len s))
        match o with
        | none => ok (core.result.Result.Err err)
        | some total1 => ok (core.result.Result.Ok total1)
      else ok (core.result.Result.Ok total))
    (parts : Slice (Slice U8)) (k : Nat) : ∀ (i n total : Usize), n.val = k → i.val + n.val ≤ parts.val.length →
    f parts i n total ⦃ r =>
      if Usize.max < total.val + (joinedRange parts i.val n.val).length then r = .Err err
      else ∃ t, r = .Ok t ∧ t.val = total.val + (joinedRange parts i.val n.val).length ⦄ := by
  have hpl : parts.val.length ≤ Usize.max := parts.property
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro i n total hk hn
  rw [hf]
  by_cases h1 : n > 1#usize
  · rw [ite_eq_left h1]
    have h1 : 1 < n.val := by scalar_tac
    step as ⟨half, hh⟩
    have hj := joinedRange_add parts i.val half.val (n.val - half.val)
    rw [show half.val + (n.val - half.val) = n.val by omega] at hj
    have hl := congrArg List.length hj
    rw [List.length_append] at hl
    apply WP.spec_bind (ih half.val (by omega) i half total rfl (by omega))
    intro r hr
    by_cases hm : Usize.max < total.val + (joinedRange parts i.val half.val).length
    · rw [ite_eq_left hm] at hr
      subst hr
      exact (WP.spec_ok _).2 (by rw [ite_eq_left (by omega)])
    · rw [ite_eq_right hm] at hr
      obtain ⟨t, rfl, ht⟩ := hr
      dsimp only
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      have hi2 : i2.val = n.val - half.val := by omega
      apply WP.spec_mono (ih i2.val (by omega) i1 i2 t rfl (by omega))
      intro r hr
      rwa [hi1, hi2, ht, Nat.add_assoc, ← hl] at hr
  · rw [ite_eq_right h1]
    by_cases h2 : n = 1#usize
    · subst h2
      have hi : i.val < parts.val.length := by have : (1#usize).val = 1 := rfl; omega
      rw [ite_eq_left rfl, show (1#usize).val = 1 from rfl, joinedRange_one parts i.val hi]
      step as ⟨s, hs⟩
      rw [← hs]
      have hsl : (Slice.len s).val = s.val.length := Slice.len_val s
      simp only [lift, bind_ok]
      have hc := Usize.checked_add_bv_spec total s.len
      rcases ho : Usize.checked_add total s.len with _ | t
      · rw [ho] at hc
        have hc : Usize.max < total.val + s.len.val := hc
        exact (WP.spec_ok _).2 (by rw [ite_eq_left (by omega)])
      · rw [ho] at hc
        obtain ⟨hb, ht, -⟩ := hc
        refine (WP.spec_ok _).2 ?_
        rw [ite_eq_right (by scalar_tac)]
        exact ⟨t, rfl, by rw [ht, hsl]⟩
    · have h0 : n.val = 0 := by scalar_tac
      rw [ite_eq_right h2, h0, joinedRange_zero, WP.spec_ok, ite_eq_right (by scalar_tac)]
      exact ⟨total, rfl, rfl⟩

/-- `sole_part` gives the one part, or no bytes for no parts, and nothing for
more. -/
theorem sole_part_spec (parts : Slice (Slice U8)) :
    (do
      let i := Slice.len parts
      match i.val with
      | 0 => let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
             ok (some s)
      | 1 => let s ← Slice.index_usize parts 0#usize
             ok (some s)
      | _ => ok none) ⦃ o => (o = none → 1 < parts.val.length) ∧
        ∀ s, o = some s → s.val = joined parts ∧ parts.val.length ≤ 1 ⦄ := by
  have hl : (Slice.len parts).val = parts.val.length := by scalar_tac
  dsimp only
  split
  · rename_i h
    have : parts.val = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [lift, bind_ok, WP.spec_ok]
    refine ⟨by simp, ?_⟩
    rintro s hs
    cases hs
    simp [joined, this, Std.Array.to_slice, Std.Array.empty]
  · rename_i h
    obtain ⟨p, hp⟩ := List.length_eq_one_iff.mp (show parts.val.length = 1 by omega)
    step as ⟨s, hs⟩
    refine ⟨by simp, ?_⟩
    rintro _ ⟨⟩
    rw [hs, joined_one p parts hp]
    simp [hp]
  · refine (WP.spec_ok _).2 ⟨fun _ => ?_, by simp⟩
    rename_i h0 h1 _
    have : parts.val.length ≠ 0 := fun h => h0 (hl.trans h)
    have : parts.val.length ≠ 1 := fun h => h1 (hl.trans h)
    omega

/-- Every target's `usize` counts 2^30 bytes, `admin/prove`'s bound on a `Vec`
that a 32-bit target grows within `isize::MAX` whatever its capacity. -/
theorem room_32 {n : Nat} (h : n ≤ 2 ^ 30) : n ≤ Usize.max := by
  rcases Usize.bounds_eq with hm | hm <;> simp only [hm, U32.max_eq, U64.max_eq] <;> omega

end rind
