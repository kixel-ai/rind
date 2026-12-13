module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Avx2.Mixing
public import Rind.Argon2Avx2.Rounds
public import Rind.Loop
@[expose] public section
open Aeneas Aeneas.Std Result rind.Loop rind.simd rind.x86_64.Avx2Vec
open rind.argon2avx2.low.x86_64.argon2

namespace Rind.Argon2.Avx2
local notation "V" => BitVec 256

/-- GB on one quartet, before scattering its words back into the line. -/
private def quartet (a b c d : U64) :=
  let a := modifiedAdd a b
  let d := rotateXor d a 32#u32
  let c := modifiedAdd c d
  let b := rotateXor b c 24#u32
  let a := modifiedAdd a b
  let d := rotateXor d a 16#u32
  let c := modifiedAdd c d
  (a, rotateXor b c 63#u32, c, d)

private def line (s : State) : State :=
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
private theorem permute_eq (s : State) : permute s = line s := by
  apply Std.Array.ext
  refine (words (permute s)).trans ?_
  simp +decide (maxSteps := 1000000) (disch := decide) only [permute, schedule, ↓other, read_mix,
    ite_true, ite_false]
  rfl

def pack (a b c d : U64) : V := d.bv ++ c.bv ++ b.bv ++ a.bv

theorem lane_pack (a b c d : U64) {i : Nat} (hi : i < 4) :
    lane64x4 (pack a b c d) i = [a, b, c, d][i]!.bv := by
  have h : pack a b c d = ofLanes64x4 fun j => [a, b, c, d][j]!.bv := rfl
  rw [h, lane64x4_ofLanes64x4 _ hi]

private theorem plus_pack (a b c d e f g h : U64) :
    plus (pack a b c d) (pack e f g h) =
      pack (modifiedAdd a e) (modifiedAdd b f) (modifiedAdd c g) (modifiedAdd d h) := by
  simp (disch := decide) only [plus, ofLanes64x4, lane_pack]
  rfl

private def turn (x y : U64) (n : Nat) : U64 := ⟨(x.bv ^^^ y.bv).rotateRight n⟩

private theorem rot_pack (a b c d e f g h : U64) (n : Nat) :
    rot (pack a b c d ^^^ pack e f g h) n =
      pack (turn a e n) (turn b f n) (turn c g n) (turn d h n) := by
  have lane_xor (x y : V) (i : Nat) :
      lane64x4 (x ^^^ y) i = lane64x4 x i ^^^ lane64x4 y i := by
    simp only [lane64x4, BitVec.extractLsb'_xor]
  simp (disch := decide) only [rot, ofLanes64x4, lane_xor, lane_pack]
  rfl

private theorem gb_pack (a b c d e f g h i j k l m n o p : U64) :
    gb (pack a b c d) (pack e f g h) (pack i j k l) (pack m n o p) =
      (let x := quartet a e i m
       let y := quartet b f j n
       let z := quartet c g k o
       let w := quartet d h l p
       ok (pack x.1 y.1 z.1 w.1, pack x.2.1 y.2.1 z.2.1 w.2.1,
         pack x.2.2.1 y.2.2.1 z.2.2.1 w.2.2.1, pack x.2.2.2 y.2.2.2 z.2.2.2 w.2.2.2)) := by
  simp only [avx2_gb_spec, plus_pack, rot_pack]
  rfl

private theorem shifts (a b c d : U64) :
    shift 1 (pack a b c d) = pack b c d a ∧
    shift 2 (pack a b c d) = pack c d a b ∧
    shift 3 (pack a b c d) = pack d a b c := by
  simp (disch := decide) only [shift, ofLanes64x4, lane_pack]
  exact ⟨rfl, rfl, rfl⟩

private theorem across_pack (a b c d e f g h : U64) :
    across (pack a b c d) (pack e f g h) = pack b e d g := by
  simp (disch := decide) only [across, lane_pack]
  rfl

abbrev Registers := V × V × V × V × V × V × V × V

def rows (x y : State) : Registers :=
  let group := fun (s : State) (i : Nat) =>
    pack s.val[i]! s.val[i + 1]! s.val[i + 2]! s.val[i + 3]!
  (group x 0, group y 0, group x 4, group y 4, group x 8, group y 8, group x 12, group y 12)

def columns (x y : State) : Registers :=
  let pair := fun (i : Nat) => pack x.val[i]! x.val[i + 1]! y.val[i]! y.val[i + 1]!
  (pair 0, pair 2, pair 4, pair 6, pair 8, pair 10, pair 12, pair 14)

def runRows (v : Registers) :=
  let (a, e, b, f, c, g, d, h) := v
  round_rows a e b f c g d h

def runColumns (v : Registers) :=
  let (a, e, b, f, c, g, d, h) := v
  round_columns a e b f c g d h

/-- Each of the two contiguous lines runs the scalar permutation. -/
theorem runRows_spec (x y : State) :
    runRows (rows x y) = ok (rows (permute x) (permute y)) := by
  simp only [runRows, rows, rows_spec, gb_pack, bind_ok, shifts, permute_eq]
  rfl

/-- Each of the two interleaved lines runs the same scalar permutation. -/
theorem runColumns_spec (x y : State) :
    runColumns (columns x y) = ok (columns (permute x) (permute y)) := by
  simp only [runColumns, columns, columns_spec, gb_pack, bind_ok, across_pack, permute_eq]
  rfl

end Rind.Argon2.Avx2
