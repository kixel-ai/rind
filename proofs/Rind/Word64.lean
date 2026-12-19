module
public import Mathlib.Tactic
@[expose] public section

/-! Unsigned double-word products and carry chains shared by the assembly proofs. -/

namespace rind.word64

/-- The products `mul` leaves: the high and low words of `a·b`. -/
def mulHi (a b : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64)
def mulLo (a b : BitVec 64) : BitVec 64 := BitVec.ofNat 64 (a.toNat * b.toNat)
/-- The carry out of `a + b`. -/
def carry (a b : BitVec 64) : Bool := decide (2 ^ 64 ≤ a.toNat + b.toNat)

theorem decide_carry (a b : BitVec 64) : decide (2 ^ 64 ≤ a.toNat + b.toNat) = carry a b := rfl

theorem decide_carry' (a b : BitVec 64) : decide (18446744073709551616 ≤ a.toNat + b.toNat) = carry a b := rfl

/-! ## Products and carries -/

theorem mul_toNat (a b : BitVec 64) :
    (mulHi a b).toNat * 2 ^ 64 + (mulLo a b).toNat = a.toNat * b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  have : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
  simp only [mulHi, mulLo, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64)]
  omega

theorem mul_le (a b : BitVec 64) : a.toNat * b.toNat + 2 * 2 ^ 64 ≤ 2 ^ 64 * 2 ^ 64 + 1 := by
  have ha : a.toNat ≤ 2 ^ 64 - 1 := by have := a.isLt; omega
  have hb : b.toNat ≤ 2 ^ 64 - 1 := by have := b.isLt; omega
  have := Nat.mul_le_mul ha hb
  have e : (2 ^ 64 - 1) * (2 ^ 64 - 1) + 2 * 2 ^ 64 = 2 ^ 64 * 2 ^ 64 + 1 := by norm_num
  omega

theorem ofBool_toNat (c : Bool) : ((BitVec.ofBool c).setWidth 64).toNat = c.toNat := by
  cases c <;> rfl

/-- An add into `x` whose carry goes into `h`, the word above, which does not
overflow. -/
theorem addc_toNat (h x y : BitVec 64) (hb : h.toNat * 2 ^ 64 + x.toNat + y.toNat < 2 ^ 64 * 2 ^ 64) :
    (h + (BitVec.ofBool (carry x y)).setWidth 64).toNat * 2 ^ 64 + (x + y).toNat =
      h.toNat * 2 ^ 64 + x.toNat + y.toNat := by
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.toNat_add, ofBool_toNat, carry]
  by_cases hc : 2 ^ 64 ≤ x.toNat + y.toNat
  · simp only [hc, decide_true, Bool.toNat_true]
    rw [Nat.mod_eq_of_lt (by omega : h.toNat + 1 < 2 ^ 64)]
    omega
  · simp only [hc, decide_false, Bool.toNat_false]
    omega

/-- `a·b + c` as `mul`, then `add` of `c` to the low word and `adc` of 0 to
the high one leave it: `(lo, hi)`. -/
def mac (a b c : BitVec 64) : BitVec 64 × BitVec 64 :=
  (c + mulLo a b, mulHi a b + (BitVec.ofBool (carry c (mulLo a b))).setWidth 64)

/-- `(lo, hi)` with `d` added, by `add` to `lo` and `adc` of 0 to `hi`. -/
def acc (p : BitVec 64 × BitVec 64) (d : BitVec 64) : BitVec 64 × BitVec 64 :=
  (p.1 + d, p.2 + (BitVec.ofBool (carry p.1 d)).setWidth 64)

theorem mac_toNat (a b c : BitVec 64) :
    (mac a b c).2.toNat * 2 ^ 64 + (mac a b c).1.toNat = a.toNat * b.toNat + c.toNat := by
  have h1 := mul_toNat a b; have h2 := mul_le a b; have h3 := c.isLt
  show (mulHi a b + (BitVec.ofBool (carry c (mulLo a b))).setWidth 64).toNat * 2 ^ 64 + (c + mulLo a b).toNat = _
  rw [addc_toNat _ _ _ (by linarith)]
  linarith

theorem acc_toNat (p : BitVec 64 × BitVec 64) (d : BitVec 64)
    (h : p.2.toNat * 2 ^ 64 + p.1.toNat + d.toNat < 2 ^ 64 * 2 ^ 64) :
    (acc p d).2.toNat * 2 ^ 64 + (acc p d).1.toNat = p.2.toNat * 2 ^ 64 + p.1.toNat + d.toNat :=
  addc_toNat _ _ _ h

end rind.word64
