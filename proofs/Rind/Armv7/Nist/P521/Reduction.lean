module
public import Rind.Nist
import Mathlib.Tactic.Ring
@[expose] public section
open rind.spec

/-! The 576-bit input has at most 55 bits above bit 520. Folding those
bits into the low part costs two multiply-add passes on ARMv7. The same
split reduces a field input, where 2^521 is congruent to one. -/

namespace rind.armv7.nist.P521
set_option exponentiation.threshold 1200

/-- The amount to add per unit above bit 520. -/
def complement := 2 ^ 521 - n521

theorem fold_bound (lo hi : Nat) (hl : lo < 2 ^ 521) (hh : hi < 2 ^ 55) :
    lo + hi * complement < 2 * n521 := by
  unfold complement n521
  omega

theorem fold_order (lo hi : Nat) :
    (lo + hi * complement) % n521 = (lo + 2 ^ 521 * hi) % n521 := by
  rw [show 2 ^ 521 = complement + n521 by unfold complement n521; decide,
    add_mul, ← add_assoc, Nat.add_mul_mod_self_left, mul_comm complement]

theorem fold_field (lo hi : Nat) :
    ((lo : ZMod p521) + (hi : ZMod p521)) = ((lo + 2 ^ 521 * hi : Nat) : ZMod p521) := by
  rw [show 2 ^ 521 = p521 + 1 by unfold p521; decide]
  simp

/-- The 32-bit digit of the order used to zero an accumulator's low word. -/
theorem low_cancel (t : Nat) :
    2 ^ 32 ∣ t + (t % 2 ^ 32 * 2041157063 % 2 ^ 32) * n521 := by
  rw [Nat.dvd_iff_mod_eq_zero]
  unfold n521
  omega

/-- The Montgomery radix inverse for eighteen limbs. -/
def nInv : Nat :=
  3456741608341858044226647312734204742178973885991393882627514146021406702243005561891980523351771275216371199276427210526853736535481236138591504083100465013

theorem nInv_spec : 2 ^ 576 * nInv % n521 = 1 % n521 := by unfold nInv n521; decide

/-- `y` denotes the prefix already consumed from the multiplier. `q` is the
corresponding prefix of the cancellation digits. -/
def Interleaved (x y t i : Nat) : Prop :=
  t < 2 * n521 ∧ ∃ q < (2 ^ 32) ^ i, (2 ^ 32) ^ i * t = x * y + q * n521

theorem Interleaved.zero (x : Nat) : Interleaved x 0 0 0 :=
  ⟨by unfold n521; decide, 0, by decide, by simp⟩

theorem Interleaved.step {x y t i : Nat} (h : Interleaved x y t i)
    (hx : x < n521) (d m u : Nat) (hd : d < 2 ^ 32) (hm : m < 2 ^ 32)
    (he : 2 ^ 32 * u = t + x * d + m * n521) :
    Interleaved x (y + (2 ^ 32) ^ i * d) u (i + 1) := by
  obtain ⟨ht, q, hq, hp⟩ := h
  have hd' := Nat.mul_le_mul (show x ≤ n521 by omega) (show d ≤ 2 ^ 32 - 1 by omega)
  refine ⟨by unfold n521 at *; omega, q + (2 ^ 32) ^ i * m, ?_, ?_⟩
  · have h := Nat.mul_le_mul_left ((2 ^ 32) ^ i) (show m + 1 ≤ 2 ^ 32 by omega)
    rw [Nat.mul_add, Nat.mul_one] at h
    rw [pow_succ (2 ^ 32 : Nat) i]
    omega
  · rw [pow_succ, Nat.mul_assoc, he, Nat.mul_add, Nat.mul_add, hp]
    ring

theorem Interleaved.finish {x y t : Nat} (h : Interleaved x y t 18) :
    t % n521 = nInv * (x * y) % n521 := by
  obtain ⟨-, q, -, hq⟩ := h
  have hc : 2 ^ 576 * t % n521 = x * y % n521 := by
    change 2 ^ 576 * t = _ at hq
    rw [hq, Nat.add_mul_mod_self_right]
  rw [← Nat.mul_mod_mod, ← hc, Nat.mul_mod_mod, ← Nat.mul_assoc, Nat.mul_comm nInv,
    ← Nat.mod_mul_mod, nInv_spec, Nat.mod_mul_mod, one_mul]

end rind.armv7.nist.P521
