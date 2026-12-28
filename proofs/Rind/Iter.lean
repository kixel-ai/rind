module
public import Rind.Core.Basic
public import Rind.Core.Iter
public section
open Aeneas Aeneas.Std Result

/-!
# Iterators

HPKE's counter search, a slice iterator's steps, and `as_chunks`' split of a slice into whole chunks
and a tail.
-/

namespace rind

/-- `find_map` over the bytes `r` has yet to yield returns what the model `f`
finds first over their values, as `Q` relates them, when the closure returns
`f`'s value at each byte, so related, and keeps its state. -/
theorem find_map_u8_spec {F A B : Type} (fnInst : core.ops.function.FnMut F U8 (Option B))
    (c : F) (f : Nat → Option A) (Q : A → B → Prop)
    (hf : ∀ i : U8, fnInst.call_mut c i ⦃ r => r.2 = c ∧ Option.Rel Q (f i.val) r.1 ⦄)
    (r : core.ops.range.RangeInclusive U8) :
    core.iter.traits.iterator.Iterator.find_map.default
      (core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator core.iter.range.StepU8)
      fnInst r c
    ⦃ o _ => Option.Rel Q ((if r.exhausted then [] else
      List.range' r.start.val (r.«end».val + 1 - r.start.val)).findSome? f) o ⦄ := by
  generalize hn : (if r.exhausted then 0 else r.«end».val + 1 - r.start.val) = n
  induction n generalizing r with
  | zero =>
    have hl : (if r.exhausted then [] else
        List.range' r.start.val (r.«end».val + 1 - r.start.val)) = [] := by
      split <;> simp_all
    rw [hl, core.iter.traits.iterator.Iterator.find_map.default]
    have he : r.exhausted = true ∨ r.«end».val < r.start.val := by
      split at hn <;> simp_all
      omega
    step as ⟨o, r', ho⟩
    simp only [he, ↓reduceIte] at ho
    obtain ⟨rfl, rfl⟩ := ho
    simp
  | succ n ih =>
    have he : ¬ (r.exhausted = true ∨ r.«end».val < r.start.val) := by
      split at hn <;> simp_all
      omega
    have hx : r.exhausted = false := by simp_all
    have hl : (if r.exhausted then [] else
        List.range' r.start.val (r.«end».val + 1 - r.start.val)) =
        r.start.val :: (if r.start.val < r.«end».val then
          List.range' (r.start.val + 1) (r.«end».val + 1 - (r.start.val + 1)) else []) := by
      simp only [hx, Bool.false_eq_true, ↓reduceIte]
      rw [show r.«end».val + 1 - r.start.val = (r.«end».val + 1 - (r.start.val + 1)) + 1 by omega,
        List.range'_succ]
      split
      · rfl
      · rw [show r.«end».val + 1 - (r.start.val + 1) = 0 by omega]; rfl
    rw [hl, core.iter.traits.iterator.Iterator.find_map.default]
    simp only [hx, Bool.false_eq_true, ↓reduceIte] at hn
    step as ⟨o, r', ho⟩
    simp only [he, ↓reduceIte] at ho
    rw [List.findSome?_cons]
    split at ho
    · rename_i hlt
      obtain ⟨rfl, hs, hend, hexh⟩ := ho
      step with hf r.start as ⟨y, c', hc, hy⟩
      subst hc
      generalize f r.start.val = fv at hy ⊢
      cases hy with
      | some hq => simpa using Option.Rel.some hq
      | none =>
        have := ih r' (by simp [hexh, hs, hend]; omega)
        simp only [hexh, Bool.false_eq_true, ↓reduceIte, hs, hend] at this
        simpa [hlt] using this
    · rename_i hlt
      obtain ⟨rfl, hs, hend, hexh⟩ := ho
      step with hf r.start as ⟨y, c', hc, hy⟩
      subst hc
      generalize f r.start.val = fv at hy ⊢
      cases hy with
      | some hq => simpa using Option.Rel.some hq
      | none =>
        have := ih r' (by simp [hexh]; omega)
        simpa [hexh, hlt] using this

/-- A slice iterator past its end yields nothing and stays put. -/
theorem slice_next_none {T : Type _} (it : core.slice.iter.Iter T) (h : it.slice.val.length ≤ it.i) :
    core.slice.iter.IteratorSliceIter.next it = ok (none, it) := by
  unfold core.slice.iter.IteratorSliceIter.next
  rw [dif_neg (by simp [Slice.len_val]; omega)]

/-- A slice iterator before its end yields its next element and advances. -/
theorem slice_next_some {T : Type _} (it : core.slice.iter.Iter T) (h : it.i < it.slice.val.length) :
    core.slice.iter.IteratorSliceIter.next it = ok (some (it.slice.val[it.i]'h), { it with i := it.i + 1 }) := by
  unfold core.slice.iter.IteratorSliceIter.next
  rw [dif_pos (by simp [Slice.len_val]; omega)]; rfl

/-- `as_chunks`' whole chunks, flattened, then the tail it leaves, are the
slice. -/
theorem as_chunks_spec {T : Type} (n : Usize) (hn : n.val ≠ 0) (s : Slice T) :
    core.slice.Slice.as_chunks n s ⦃ bs rest =>
      bs.val.flatMap (·.val) ++ rest.val = s.val ∧ rest.length = s.length % n.val ⦄ := by
  have flat (k : Nat) (f : Fin k → Std.Array T n)
      (hf : ∀ i, (f i).val = (s.val.drop (i.val*n.val)).take n.val) :
      (List.ofFn f).flatMap (·.val) = s.val.take (k*n.val) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.ofFn_succ_last, List.flatMap_append, ih _ (fun _ => hf _), List.flatMap_cons,
        List.flatMap_nil, List.append_nil, hf, Nat.succ_mul, List.take_add]
      rfl
  simp only [core.slice.Slice.as_chunks, hn, ite_false, WP.spec_ok, WP.uncurry'_pair,
    Slice.length, Slice.from_val]
  refine ⟨?_,?_⟩
  · rw [flat _ _ (fun i => by simp [Std.Array.from_val])]
    exact List.take_append_drop _ _
  · rw [List.length_drop, Nat.mod_eq_sub_div_mul, Nat.mul_comm]

/-- `as_chunks` of a slice of whole chunks leaves no tail. -/
theorem as_chunks_whole {T : Type} (n : Usize) (hn : n.val ≠ 0) (s : Slice T) (hs : s.length % n.val = 0) :
    core.slice.Slice.as_chunks n s ⦃ bs _ => bs.val.flatMap (·.val) = s.val ⦄ := by
  apply WP.spec_mono (as_chunks_spec n hn s)
  rintro ⟨bs,t⟩ ⟨h,ht⟩
  have : t.val = [] := List.eq_nil_of_length_eq_zero (ht.trans hs)
  simpa [this] using h

end rind
