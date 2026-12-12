module
public import Rind.Core
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# Iterators

A slice iterator's steps, and `as_chunks`' split of a slice into whole chunks
and a tail.
-/

namespace rind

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
