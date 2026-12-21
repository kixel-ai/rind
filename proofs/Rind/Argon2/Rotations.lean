module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Aeneas
@[expose] public section

namespace Rind.Argon2

private theorem double (x : BitVec 64) : x + x = x <<< 1 := by
  rw [← BitVec.mul_two, BitVec.shiftLeft_eq_mul_twoPow]
  rfl

theorem rotate63_word (x : BitVec 64) :
    (x >>> 63) ^^^ (x + x) = x.rotateRight 63 := by
  rw [double]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_rotateRight]
  by_cases hz : k = 0
  · simp [hz]
  · rw [BitVec.getLsbD_of_ge x (63 + k) (by omega)]
    simp [hk, show ¬k < 1 by omega]

end Rind.Argon2
