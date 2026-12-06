module
public import Rind.X86_64.Mul4xSub
@[expose] public section

/-! # bn_mulx4x_internal's final subtraction, as numbers

The passes leave `V = t + 2^(64k)·c` with `2^(64k)·V = a·b + Q·n` and `V < a + n`. The routine subtracts `n`
from `t`, modulo `2^(64k)`, where `t` carried or its top word exceeds `n`'s, and copies `t` where neither: either
way the result is `V` or `V - n`, so `2^(64k)` times it is `a·b` modulo `n`. -/

open rind.x86_64.mul4x

namespace rind.x86_64.mulx4xi

/-- A top word above `n`'s puts the number at or above `n`. -/
theorem le_of_top (T n : Nat → BitVec 64) (k : Nat) (hk : 0 < k)
    (h : (n (k - 1)).toNat < (T (k - 1)).toNat) : val n k ≤ val T k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h
  show val n j + (n j).toNat * 2 ^ (64 * j) ≤ val T j + (T j).toNat * 2 ^ (64 * j)
  have h1 := val_lt n j
  have h2 : ((n j).toNat + 1) * 2 ^ (64 * j) ≤ (T j).toNat * 2 ^ (64 * j) := Nat.mul_le_mul_right _ h
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

/-- The subtraction's result, `V` or `V - n`, times `2^(64k)`, is `a·b` modulo `n`. -/
theorem final_mont (T N A B Q R r : Nat) (c d : Bool) (hN : N < R) (hV : T + R * c.toNat < A + N)
    (hA : A < R) (hQ : R * (T + R * c.toNat) = A * B + Q * N) (hd : d = true → c = false → N ≤ T)
    (hr : r = (T + (c || d).toNat * (R - N)) % R) (hT : T < R) : r * R % N = A * B % N := by
  have key : r + (c || d).toNat * N = T + R * c.toNat := by
    cases c <;> cases d <;> simp only [Bool.toNat_false, Bool.toNat_true, Bool.or_false, Bool.or_true,
      Bool.false_or, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.one_mul, Nat.mul_one] at hr hV ⊢
    · rw [hr, Nat.mod_eq_of_lt hT]
    · have := hd rfl rfl
      rw [hr, show T + (R - N) = T - N + R by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hr, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hr, Nat.mod_eq_of_lt (by omega)]; omega
  have e : r * R + (c || d).toNat * N * R = A * B + Q * N := by
    rw [← hQ, ← key]; ring
  have : (r * R + N * ((c || d).toNat * R)) % N = (A * B + N * Q) % N := by
    rw [show N * ((c || d).toNat * R) = (c || d).toNat * N * R by ring, e, Nat.mul_comm N Q]
  simpa [Nat.add_mul_mod_self_left] using this

end rind.x86_64.mulx4xi
