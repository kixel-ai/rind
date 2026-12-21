-- Copyright (c) Individual contributors.
-- SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause

module
public import VerifiedGarbage.Proof.Framework.Contract

@[expose] public section

namespace VG.Proof.Framework.RegionList

/-! Generic list and region identities shared by proof clients. -/
/-- List/region identity used by proof clients. -/
theorem filter_true' (l : List Region) : l.filter (fun _ => true) = l :=
  List.filter_eq_self.mpr (by simp)

/-- List/region identity used by proof clients. -/
theorem filter_false' (l : List Region) : l.filter (fun _ => false) = [] :=
  List.filter_eq_nil_iff.mpr (by simp)

/-- List/region identity used by proof clients. -/
theorem filterMap_some' {β : Type} (f : Region → β) (l : List Region) :
    l.filterMap (fun x => some (f x)) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- List/region identity used by proof clients. -/
theorem filterMap_none' {β : Type} (l : List Region) : l.filterMap (fun _ => (none : Option β)) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- List/region identity used by proof clients. -/
theorem pairFacts_ro (l : List (Region × Bool)) (h : ∀ a ∈ l, a.2 = false) : Sig.pairFacts l = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [Sig.pairFacts, ih (fun b hb => h b (List.mem_cons_of_mem _ hb)), List.append_nil]
    refine List.filterMap_eq_nil_iff.mpr fun b hb => ?_
    rw [h a List.mem_cons_self, h b (List.mem_cons_of_mem _ hb)]
    rfl

end VG.Proof.Framework.RegionList
