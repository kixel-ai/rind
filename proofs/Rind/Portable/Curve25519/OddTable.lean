module
public import Rind.Portable.Curve25519.FiatScalar
public import Rind.Portable.Curve25519.CombTable
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.edwards

/-!
# `low::portable::curve25519`'s verification tables

Row `i` of `BASE` holds `(2 * i + 1) * B`, and of `BASE128` that times 2¹²⁸.
The kernel adds twice each table's first point to a row for the next.
-/

namespace rind.portable.edwards
open rind.portable.edwards.low.portable.curve25519

/-- Row `i` as numbers. -/
def oddRow (t : List Limb) (i : Nat) : Nat × Nat × Nat :=
  (limbsNat (rowLimbs t i 0), limbsNat (rowLimbs t i 1), limbsNat (rowLimbs t i 2))

/-- Whether rows hold `Q`, `Q + D`, `Q + 2 * D`, and so on. -/
def oddCheck (D : Nat × Nat) : Nat × Nat → List (Nat × Nat × Nat) → Bool
  | _, [] => true
  | Q, r :: rs => rowCoords r == Q && rowOk r Q &&
    match rs with
    | [] => true
    | s :: _ => edAddOk D Q (rowCoords s) && oddCheck D (rowCoords s) rs

/-- Whether a table's rows hold the odd multiples of `k * B` in tight limbs. -/
def oddTableCheck (k : Nat) (t : List Limb) : Bool :=
  (match edMulCheck (edB.1.toNat, edB.2.toNat) 130 k, edMulCheck (edB.1.toNat, edB.2.toNat) 131 (2 * k) with
    | some P, some D => oddCheck D P ((List.range 64).map (oddRow t))
    | _, _ => false) &&
  (List.range 64).all fun i => (List.range 3).all fun m => tightB (rowLimbs t i m)

theorem base_check : oddTableCheck 1 tables.BASE.val = true := by
  decide +kernel

theorem base128_check : oddTableCheck (2 ^ 128) tables.BASE128.val = true := by
  decide +kernel

theorem oddCheck_spec (X : Point dF) : ∀ (rs : List (Nat × Nat × Nat)) (n : Nat),
    oddCheck (coords (2 • X)) (coords ((2 * n + 1) • X)) rs = true →
      ∀ j < rs.length, RowHolds rs[j]! ((2 * (n + j) + 1) • X)
  | [], _, _ => by simp
  | [r], n, h => by
    simp only [oddCheck, Bool.and_eq_true, beq_iff_eq, and_true] at h
    intro j hj
    obtain rfl : j = 0 := by simpa using hj
    exact rowOk_spec h.1.symm (h.1 ▸ h.2)
  | r :: s :: rs, n, h => by
    rw [oddCheck] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    have hs : coords ((2 * (n + 1) + 1) • X) = rowCoords s := by
      rw [show 2 * (n + 1) + 1 = 2 + (2 * n + 1) by ring, add_smul]
      exact edAddOk_spec h3
    rw [← hs] at h4
    rintro (_ | j) hj
    · exact rowOk_spec h1.symm (h1 ▸ h2)
    · rw [List.getElem!_cons_succ, show n + (j + 1) = n + 1 + j by ring]
      exact oddCheck_spec X (s :: rs) (n + 1) h4 j (by simpa using hj)

/-- A table's rows are the odd multiples of `X`. -/
structure IsOddTable (t : BaseTable) (X : Point dF) : Prop where
  tight : ∀ i < 64, ∀ m < 3, ∀ n < nLimbs, (rowLimbs t.val i m)[n]!.val ≤ tight25519 nLimbs n
  coords : ∀ i < 64, IsCached ((2 * i + 1) • X) (limbsNat (rowLimbs t.val i 1) : Fp)
    (limbsNat (rowLimbs t.val i 0) : Fp) 2 (limbsNat (rowLimbs t.val i 2) : Fp)

theorem oddTableCheck_spec (k : Nat) (t : BaseTable) (h : oddTableCheck k t.val = true) :
    IsOddTable t (k • Bpt) := by
  rw [oddTableCheck, Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · simp only [List.all_eq_true, List.mem_range, tightB, decide_eq_true_eq] at h2
    exact h2
  · split at h1
    · rename_i P D hP hD
      rw [← coords_toPoint edB edOnCurve_B] at hP hD
      rw [← edMulCheck_spec _ _ _ _ hP, ← edMulCheck_spec _ _ _ _ hD, mul_smul] at h1
      intro i hi
      have := oddCheck_spec (k • Bpt) _ 0 (by simpa using h1) i (by simpa)
      rw [getElem!_pos _ i (by simpa), List.getElem_map, List.getElem_range, Nat.zero_add] at this
      exact this
    · simp at h1

theorem base_table : IsOddTable tables.BASE Bpt := by
  simpa using oddTableCheck_spec 1 _ base_check

theorem base128_table : IsOddTable tables.BASE128 (2 ^ 128 • Bpt) := oddTableCheck_spec _ _ base128_check

end rind.portable.edwards
