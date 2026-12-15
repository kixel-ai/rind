module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Lanes
public import Rind.ValeBytes
@[expose] public section
open Aeneas Aeneas.Std rind.simd rind.vale

namespace Rind.Argon2.Pairs

def pair (a b : U64) : BitVec 128 := b.bv ++ a.bv

theorem lo (x y : BitVec 64) : lane64 (x ++ y) 0 = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [lane64, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hk,
    decide_true, Bool.true_and, Nat.mul_zero, Nat.zero_add, ite_true]

theorem hi (x y : BitVec 64) : lane64 (x ++ y) 1 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [lane64, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hk,
    decide_true, Bool.true_and, Nat.mul_one, show ¬(64 + k < 64) by omega, ite_false, Nat.add_sub_cancel_left]

theorem even (x y : BitVec 64) : lane32 (x ++ y) 0 = y.setWidth 32 ∧
    lane32 (x ++ y) 2 = x.setWidth 32 := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro k hk <;>
    simp only [lane32, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
      Nat.reduceMul, Nat.zero_add, show k < 64 by omega, show ¬(64 + k < 64) by omega,
      ite_true, ite_false, Nat.add_sub_cancel_left]

theorem append_xor (a b c d : BitVec 64) :
    ((a ++ b : BitVec 128) ^^^ (c ++ d)) = (a ^^^ c) ++ (b ^^^ d) := BitVec.xor_append

theorem xor_pair (a b c d : U64) : pair a b ^^^ pair c d = pair (a ^^^ c) (b ^^^ d) := by
  exact BitVec.xor_append

/-- Both TBL and PSHUFB read the same source byte within each doubleword. -/
theorem shift_byte (a b : U64) (n : Nat) (hn : n < 8) (k : Nat) (hk : k < 128) :
    (byte (pair a b) (k / 8 / 8 * 8 + (k / 8 + n) % 8)).getLsbD (k % 8) =
      (b.bv.rotateRight (8 * n) ++ a.bv.rotateRight (8 * n)).getLsbD k := by
  rw [getLsbD_byte _ _ (show k % 8 < 8 by omega)]
  by_cases hk' : k < 64
  · simp only [pair, BitVec.getLsbD_append, hk', ite_true, BitVec.getLsbD_rotateRight,
      show k / 8 / 8 = 0 by omega, show 8 * n % 64 = 8 * n by omega]
    split_ifs <;> first | omega | (congr 1; omega)
  simp only [pair, BitVec.getLsbD_append, hk', ite_false, BitVec.getLsbD_rotateRight,
    show k / 8 / 8 = 1 by omega, show 8 * n % 64 = 8 * n by omega,
    show decide (k - 64 < 64) = true by simp; omega, Bool.true_and]
  split_ifs <;> first | omega | (congr 1; omega)

end Rind.Argon2.Pairs
