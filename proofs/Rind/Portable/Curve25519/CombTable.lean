module
public import Rind.Portable.Curve25519.Point
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.edwards

/-!
# `low::portable::curve25519`'s fixed-base table

`COMB_c` holds the points `(j + 1) * 256^(4c + b) * B` for `b < 4` and `j < 8`,
each as the limbs of `y + x`, `y - x`, and `2dxy`. The kernel adds each block's
base to the last point and compares, then doubles a block's last five times for
the next block's base.
-/

namespace rind.portable
open low.portable.curve25519

/-- The base point. -/
abbrev Bpt : Point dF := toPoint edB edOnCurve_B

/-- The table that holds the blocks from `4 * c`. -/
def comb : Nat → List Limb
  | 0 => tables.COMB_0.val
  | 1 => tables.COMB_1.val
  | 2 => tables.COMB_2.val
  | 3 => tables.COMB_3.val
  | 4 => tables.COMB_4.val
  | 5 => tables.COMB_5.val
  | 6 => tables.COMB_6.val
  | _ => tables.COMB_7.val

/-- Coordinate `m` of row `r` of a table. -/
def rowLimbs (t : List Limb) (r m : Nat) : List Limb := (t.drop ((r * 3 + m) * nLimbs)).take nLimbs

/-- Coordinate `m` of point `j` of block `i`. -/
def combLimbs (i j m : Nat) : List Limb := rowLimbs (comb (i / 4)) (8 * (i % 4) + j) m

/-- Whether limbs are tight. -/
def tightB (l : List Limb) : Bool := (List.range nLimbs).all fun i => l[i]!.val ≤ tight25519 nLimbs i

/-- Point `j` of block `i` as numbers. -/
def combRow (i j : Nat) : Nat × Nat × Nat :=
  (limbsNat (combLimbs i j 0), limbsNat (combLimbs i j 1), limbsNat (combLimbs i j 2))

/-- The point whose row holds `y + x` and `y - x`. -/
def rowCoords (r : Nat × Nat × Nat) : Nat × Nat :=
  ((r.1 + (4 * p25519 - r.2.1)) * ((p25519 + 1) / 2) % p25519, (r.1 + r.2.1) * ((p25519 + 1) / 2) % p25519)

/-- Whether a row holds `2dxy` for its point. -/
def rowOk (r : Nat × Nat × Nat) (Q : Nat × Nat) : Bool :=
  r.2.1 ≤ 4 * p25519 && r.2.2 % p25519 == 2 * d25519 * Q.1 * Q.2 % p25519

/-- Whether rows hold the multiples of `X` that follow `Q`, and 32 times the last. -/
def rowsCheck (X : Nat × Nat) : Nat × Nat → List (Nat × Nat × Nat) → Option (Nat × Nat)
  | Q, [] => edMulCheck Q 7 32
  | Q, r :: rs =>
    if edAddOk X Q (rowCoords r) && rowOk r (rowCoords r) then rowsCheck X (rowCoords r) rs else none

/-- Whether blocks hold the multiples of `X`, `256 * X`, and so on. -/
def blocksCheck : Nat × Nat → List (List (Nat × Nat × Nat)) → Bool
  | _, [] => true
  | X, b :: bs =>
    match rowsCheck X (0, 1) b with
    | some X' => blocksCheck X' bs
    | none => false

theorem comb_check :
    blocksCheck (edB.1.toNat, edB.2.toNat)
      ((List.range 32).map fun i => (List.range 8).map (combRow i)) = true := by
  decide +kernel

theorem comb_tight : ((List.range 32).all fun i => (List.range 8).all fun j =>
    (List.range 3).all fun m => tightB (combLimbs i j m)) = true := by
  decide +kernel

/-- A row's numbers hold a point. -/
def RowHolds (r : Nat × Nat × Nat) (P : Point dF) : Prop :=
  IsCached P (r.2.1 : Fp) (r.1 : Fp) 2 (r.2.2 : Fp)

theorem half_two : ((((p25519 + 1) / 2 : Nat) : Fp)) * 2 = 1 := by
  decide +kernel

theorem rowOk_spec {r : Nat × Nat × Nat} {P : Point dF} (hc : coords P = rowCoords r)
    (h : rowOk r (rowCoords r) = true) : RowHolds r P := by
  obtain ⟨a, b, c⟩ := r
  simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨hb, hc'⟩ := h
  have h1 := congrArg (Nat.cast (R := Fp)) (congrArg Prod.fst hc)
  have h2 := congrArg (Nat.cast (R := Fp)) (congrArg Prod.snd hc)
  have h3 := congrArg (Nat.cast (R := Fp)) hc'
  rw [← hc] at h3
  simp only [coords, rowCoords, ZMod.natCast_val, ZMod.cast_id', id_eq, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add,
    Nat.cast_sub hb, CharP.cast_eq_zero, mul_zero, zero_sub] at h1 h2 h3
  have hh := half_two
  refine ⟨1, one_ne_zero, ?_, ?_, by ring, ?_⟩
  · rw [h1, h2]
    linear_combination (-(b : Fp)) * hh
  · rw [h1, h2]
    linear_combination (-(a : Fp)) * hh
  · rw [h3]
    ring

theorem rowsCheck_spec (X : Point dF) : ∀ (rs : List (Nat × Nat × Nat)) (n : Nat) (R : Nat × Nat),
    rowsCheck (coords X) (coords (n • X)) rs = some R →
      (∀ j < rs.length, RowHolds rs[j]! ((n + j + 1) • X)) ∧ coords ((32 * (n + rs.length)) • X) = R
  | [], n, R, h => by
    refine ⟨by simp, ?_⟩
    rw [List.length_nil, add_zero, mul_smul]
    exact edMulCheck_spec _ _ _ _ h
  | r :: rs, n, R, h => by
    rw [rowsCheck] at h
    split at h
    · rename_i hr
      rw [Bool.and_eq_true] at hr
      have hs : coords ((n + 1) • X) = rowCoords r := by
        rw [succ_nsmul']
        exact edAddOk_spec hr.1
      rw [← hs] at h
      obtain ⟨ih, he⟩ := rowsCheck_spec X rs (n + 1) R h
      refine ⟨?_, by rw [← he, List.length_cons, add_right_comm, add_assoc]⟩
      rintro (_ | j) hj
      · exact rowOk_spec hs hr.2
      · rw [List.getElem!_cons_succ, show n + (j + 1) + 1 = n + 1 + j + 1 by ring]
        exact ih j (by simpa using hj)
    · simp at h

theorem blocksCheck_spec : ∀ (bs : List (List (Nat × Nat × Nat))) (X : Point dF),
    (∀ b ∈ bs, b.length = 8) → blocksCheck (coords X) bs = true →
      ∀ i < bs.length, ∀ j < 8, RowHolds (bs[i]!)[j]! (((j + 1) * 256 ^ i) • X)
  | [], _, _, _ => by simp
  | b :: bs, X, hl, h => by
    rw [blocksCheck] at h
    split at h
    · rename_i X' hX
      have hb : b.length = 8 := hl b (List.mem_cons_self ..)
      rw [show ((0, 1) : Nat × Nat) = coords ((0 : Nat) • X) by simp [coords, ZMod.val_one]] at hX
      obtain ⟨h1, h2⟩ := rowsCheck_spec X b 0 X' hX
      rw [← h2, hb] at h
      rintro (_ | i) hi j hj
      · simpa using h1 j (by omega)
      · rw [List.getElem!_cons_succ, pow_succ, ← mul_assoc, mul_smul]
        exact blocksCheck_spec bs _ (fun b h => hl b (List.mem_cons_of_mem _ h)) h i (by simpa using hi) j hj
    · simp at h

theorem combRow_spec (i j : Nat) (hi : i < 32) (hj : j < 8) :
    RowHolds (combRow i j) (((j + 1) * 256 ^ i) • Bpt) := by
  have h := blocksCheck_spec _ Bpt (by simp) ((coords_toPoint edB edOnCurve_B).symm ▸ comb_check) i (by simpa) j hj
  rw [getElem!_pos _ i (by simpa), List.getElem_map, List.getElem_range, getElem!_pos _ j (by simpa),
    List.getElem_map, List.getElem_range] at h
  exact h

/-- Point `j` of block `i` holds `(j + 1) * 256 ^ i * B`. -/
theorem combLimbs_spec (i j : Nat) (hi : i < 32) (hj : j < 8) :
    IsCached (((j + 1) * 256 ^ i) • Bpt) (limbsNat (combLimbs i j 1) : Fp) (limbsNat (combLimbs i j 0) : Fp) 2
      (limbsNat (combLimbs i j 2) : Fp) :=
  combRow_spec i j hi hj

/-- The table's limbs are tight. -/
theorem combLimbs_tight (i j m n : Nat) (hi : i < 32) (hj : j < 8) (hm : m < 3) (hn : n < nLimbs) :
    (combLimbs i j m)[n]!.val ≤ tight25519 nLimbs n := by
  have h := comb_tight
  simp only [List.all_eq_true, List.mem_range, tightB, decide_eq_true_eq] at h
  exact h i hi j hj m hm n hn

end rind.portable
