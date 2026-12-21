module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.MixingSpec
public import Rind.Loop
public import Mathlib.Tactic.IntervalCases
@[expose] public section
open Aeneas Aeneas.Std rind.Loop

namespace Rind.Argon2

/-- GB on one quartet, before scattering its words back into the line. -/
def quartet (a b c d : U64) :=
  let a := modifiedAdd a b
  let d := rotateXor d a 32#u32
  let c := modifiedAdd c d
  let b := rotateXor b c 24#u32
  let a := modifiedAdd a b
  let d := rotateXor d a 16#u32
  let c := modifiedAdd c d
  (a, rotateXor b c 63#u32, c, d)

def line (s : State) : State :=
  let x := quartet s.val[0]! s.val[4]! s.val[8]! s.val[12]!
  let y := quartet s.val[1]! s.val[5]! s.val[9]! s.val[13]!
  let z := quartet s.val[2]! s.val[6]! s.val[10]! s.val[14]!
  let w := quartet s.val[3]! s.val[7]! s.val[11]! s.val[15]!
  let p := quartet x.1 y.2.1 z.2.2.1 w.2.2.2
  let q := quartet y.1 z.2.1 w.2.2.1 x.2.2.2
  let r := quartet z.1 w.2.1 x.2.2.1 y.2.2.2
  let t := quartet w.1 x.2.1 y.2.2.1 z.2.2.2
  Std.Array.make 16#usize [p.1, q.1, r.1, t.1, t.2.1, p.2.1, q.2.1, r.2.1,
    r.2.2.1, t.2.2.1, p.2.2.1, q.2.2.1, q.2.2.2, r.2.2.2, t.2.2.2, p.2.2.2]

private theorem read_set (v : State) (i j : Usize) (x : U64) (hj : j.val < 16) :
    word (v.set i x) j = if i = j then x else word v j := by
  simp only [word, Array.set_val_eq]
  split
  · subst i
    rw [getElem!_set_self _ _ _ (by simp; omega)]
  · rename_i hn
    exact getElem!_set_ne _ _ _ _ (fun h => hn (UScalar.eq_of_val_eq h))

private theorem read_mix (v : State) (a b c d i : Usize) (ha : a.val < 16)
    (hb : b.val < 16) (hc : c.val < 16) (hd : d.val < 16) (hi : i.val < 16)
    (hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    word (mix modifiedAdd modifiedAdd modifiedAdd v a b c d) i =
      (let q := quartet (word v a) (word v b) (word v c) (word v d)
       if b = i then q.2.1 else if c = i then q.2.2.1 else if d = i then q.2.2.2
       else if a = i then q.1 else word v i) := by
  obtain ⟨ab, ac, ad, bc, bd, cd⟩ := hne
  simp (disch := assumption) only [mix, read_set, ab, ac, ad, bc, bd, cd, Ne.symm ab,
    Ne.symm ac, Ne.symm ad, Ne.symm bc, Ne.symm bd, Ne.symm cd, ite_false, ite_true]
  split_ifs <;> rfl

-- Discharge the equality of concrete indices before looking inside the
-- quartet. Each read then traverses only the writes it depends on.
private theorem other (v : State) (a b c d i : Usize) (hi : i.val < 16)
    (hne : a ≠ i ∧ b ≠ i ∧ c ≠ i ∧ d ≠ i) :
    word (mix modifiedAdd modifiedAdd modifiedAdd v a b c d) i = word v i := by
  obtain ⟨ha, hb, hc, hd⟩ := hne
  simp (disch := assumption) only [mix, ↓read_set, ha, hb, hc, hd, ite_false]

private theorem words (s : State) : s.val =
    [word s 0#usize, word s 1#usize, word s 2#usize, word s 3#usize,
     word s 4#usize, word s 5#usize, word s 6#usize, word s 7#usize,
     word s 8#usize, word s 9#usize, word s 10#usize, word s 11#usize,
     word s 12#usize, word s 13#usize, word s 14#usize, word s 15#usize] := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  have h : i < 16 := by simpa using hi
  rw [← getElem!_pos s.val i hi]
  interval_cases i <;> rfl

set_option maxHeartbeats 600000 in
theorem permute_eq (s : State) : permute s = line s := by
  apply Std.Array.ext
  refine (words (permute s)).trans ?_
  simp +decide (maxSteps := 1000000) (disch := decide) only [permute, schedule, ↓other, read_mix,
    ite_true, ite_false]
  rfl

end Rind.Argon2
