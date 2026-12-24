module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.BlockSpec
@[expose] public section
open Aeneas Aeneas.Std

namespace Rind.Argon2
open rind.argon2 rind.argon2.low.generic.argon2

/-- SIMD drivers fold the old destination into the input xor before
combining it with the permuted block. -/
theorem xor_swap (a b c : Argon2Block) :
    low.argon2Xor a (low.argon2Xor b c) =
      low.argon2Xor c (low.argon2Xor a b) := by
  apply Std.Array.ext
  simp only [low.argon2Xor, Array.make_val]
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp only [List.getElem_zipWith]
  apply UScalar.eq_of_val_eq
  simp only [UScalar.val, UScalar.bv_xor]
  rw [← BitVec.xor_assoc, BitVec.xor_comm]

theorem row_word (b : Argon2Block) (r j : Nat) (hj : j < 16) :
    (row b r).val[j]! = b.val[16 * r + j]! := by
  rw [row, Array.make_val, getElem!_pos _ _ (by simp; omega), List.getElem_ofFn]

theorem column_word (b : Argon2Block) (c j : Nat) (hj : j < 16) :
    (column b c).val[j]! = b.val[16 * (j / 2) + 2 * c + j % 2]! := by
  rw [column, Array.make_val, getElem!_pos _ _ (by simp; omega), List.getElem_ofFn]

theorem row_update (b : Argon2Block) (r i : Nat) (hr : r < 8) :
    row (rowStep b i) r = if i = r then permute (row b r) else row b r := by
  apply Std.Array.ext
  apply List.ext_getElem (by simp)
  intro j hj hj'
  have h : j < 16 := by simpa using hj
  rw [← getElem!_pos _ j hj, ← getElem!_pos _ j hj', row_word _ _ _ h,
    rowStep, Array.setSlice!_val]
  split
  · subst i
    rw [List.getElem!_setSlice!_middle _ _ _ _ (by simp; omega), Nat.add_sub_cancel_left]
  · rw [List.getElem!_setSlice!_same _ _ _ _ (by simp; omega), row_word _ _ _ h]

theorem column_update (b : Argon2Block) (c i : Nat) (hc : c < 8) :
    column (columnStep b i) c = if i = c then permute (column b c) else column b c := by
  apply Std.Array.ext
  apply List.ext_getElem (by simp)
  intro j hj hj'
  have h : j < 16 := by simpa using hj
  let k := 16 * (j / 2) + 2 * c + j % 2
  have hk : k < 128 := by unfold k; omega
  have hc' : k % 16 / 2 = c := by unfold k; omega
  have hj'' : 2 * (k / 16) + k % 2 = j := by unfold k; omega
  rw [← getElem!_pos _ j hj, ← getElem!_pos _ j hj', column_word _ _ _ h,
    columnStep, putColumn, Array.make_val, getElem!_pos _ _ (by rw [List.length_ofFn]; exact hk), List.getElem_ofFn]
  change (if k % 16 / 2 = i then (permute (column b i)).val[2 * (k / 16) + k % 2]! else b.val[k]!) = _
  rw [hc', hj'']
  by_cases he : i = c
  · subst i; simp
  · rw [ite_eq_right (Ne.symm he), ite_eq_right he]; exact (column_word _ _ _ h).symm

-- Lines within one phase are disjoint, so SIMD can process them in groups.
private theorem lines (read : Argon2Block → Nat → State) (step : Argon2Block → Nat → Argon2Block)
    (update : ∀ b r i, r < 8 → read (step b i) r = if i = r then permute (read b r) else read b r)
    (b : Argon2Block) (r : Nat) (hr : r < 8) :
    read ((List.range 8).foldl step b) r = permute (read b r) := by
  suffices ∀ n, read ((List.range n).foldl step b) r =
      if r < n then permute (read b r) else read b r by simpa [hr] using this 8
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, update _ _ _ hr, ih]
    split_ifs <;> first | omega | rfl

theorem rows_permute (b : Argon2Block) (r : Nat) (hr : r < 8) :
    row ((List.range 8).foldl rowStep b) r = permute (row b r) :=
  lines row rowStep row_update b r hr

theorem columns_permute (b : Argon2Block) (c : Nat) (hc : c < 8) :
    column ((List.range 8).foldl columnStep b) c = permute (column b c) :=
  lines column columnStep column_update b c hc

end Rind.Argon2
