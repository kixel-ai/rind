import Rind.Core
import Rind.SumPasses
open Aeneas Aeneas.Std Result

/-!
# Iterators the protocols run

`Rind.Core`'s model of `find_map` over `RangeInclusive<u8>`, with a closure
that keeps its state, finds what `List.findSome?` finds over the range's
values, item by item related as the closure's results are to a model's.
ECVRF's try-and-increment searches its counters this way. An array's
iterator yields its elements in order, as the public sums' `Yields` takes
them.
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

/-- An array's iterator starts at its first element. -/
theorem array_into_iter {T : Type _} {N : Usize} (a : Array T N) :
    Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter a = ok ⟨a.val⟩ := rfl

/-- An array's iterator yields its elements in order. -/
theorem yields_array {T : Type _} {N : Usize} (l : List T) :
    publicSum.Yields (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next (N := N))
      ⟨l⟩ l := by
  induction l with
  | nil => exact publicSum.Yields.nil rfl
  | cons x xs ih => exact publicSum.Yields.cons rfl ih

end rind
