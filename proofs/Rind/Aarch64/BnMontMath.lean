module
public import Rind.Aarch64.Asm
public import Rind.Aarch64.BnMontLayout
public import Rind.MontSub
public import Rind.HolInverseMod
public import Mathlib.Data.BitVec
@[expose] public section

/-! The two pipelined products share the word-serial Montgomery recurrence.
The first pass is the same recurrence with an all-zero accumulator. -/

open rind.aarch64.asm rind.mont
open rind.word64 (mac acc)

namespace rind.aarch64.bn

abbrev Digits := Nat → W
abbrev bit (c : Bool) : W := BitVec.ofNat 64 c.toNat

theorem bit_eq (c : Bool) : (BitVec.ofBool c).setWidth 64 = bit c := by cases c <;> rfl

theorem mac_arm (x y z : W) :
    mac x y z = (x * y + z, mulHi x y + bit (carry (x * y) z false)) := by
  simp only [mac, mulLo_eq, bit_eq, word64.carry, carry, Bool.toNat_false, Nat.add_zero,
    Nat.add_comm z.toNat, BitVec.add_comm z]
  rfl

theorem acc_arm (p : C) (z : W) :
    acc p z = (p.1 + z, p.2 + bit (carry p.1 z false)) := by
  simp only [acc, bit_eq, word64.carry, carry, Bool.toNat_false, Nat.add_zero]

theorem mac_zero (x y : W) : mac x y 0 = (x * y, mulHi x y) := by
  rw [mac_arm]
  have h : carry (x * y) 0 false = false := by
    have := (x * y).isLt
    unfold carry
    exact decide_eq_false (by simp only [Bool.toNat_false, show (0 : W).toNat = 0 from rfl]; omega)
  rw [h]; simp [bit]

theorem acc_zero (p : C) : acc p 0 = p := by
  rw [acc_arm]
  have h : carry p.1 0 false = false := by
    have := p.1.isLt
    unfold carry
    exact decide_eq_false (by simp only [Bool.toNat_false, show (0 : W).toNat = 0 from rfl]; omega)
  rw [h]; simp [bit]

/-- CMP low, #1 recovers the carry of the omitted cancelling addition. -/
theorem omitted (m q x : W) (h : (mac m q x).1 = 0) :
    (mac m q x).2 = mulHi m q + bit (carry x (~~~1#64) true) := by
  rw [mac_arm] at h ⊢
  change m * q + x = 0 at h
  have hx := congrArg BitVec.toNat h
  rw [BitVec.toNat_add, show (0 : W).toNat = 0 from rfl] at hx
  have := (m * q).isLt
  have := x.isLt
  have he : carry (m * q) x false = carry x (~~~1#64) true := by
    simp only [carry, Bool.toNat_false, Bool.toNat_true, show (~~~1#64).toNat = 2^64-2 from rfl]
    congr 1
    apply propext
    omega
  simp only [he]

/-- ADCS combines the final high products and the previous overflow word.
The two additions may produce a carry each. -/
theorem high_pair (x y t : W) (c d : Bool)
    (hx : x.toNat + c.toNat < 2^64) (hd : x.toNat + c.toNat + d.toNat < 2^64) :
    let u := adcV x t c
    let v := carry x t c
    (adcV u y d, bit v + bit (carry u y d)) =
      top (y, x + bit c + bit d) t := by
  intro u v
  have h1 := adc_carry x t c
  have h2 := adc_carry u y d
  have h3 := top_nat (y, x + bit c + bit d) t
  have hb : (x + bit c + bit d).toNat = x.toNat + c.toNat + d.toNat := by
    cases c <;> cases d <;> simp only [bit, BitVec.toNat_add, BitVec.toNat_ofNat, Bool.toNat_true,
      Bool.toNat_false] at * <;> omega
  have hv : (bit v + bit (carry u y d)).toNat = v.toNat + (carry u y d).toNat := by
    cases v <;> cases carry u y d <;> rfl
  change u.toNat + 2^64 * v.toNat = _ at h1
  simp only [csum, hb] at h3
  have := (adcV u y d).isLt
  have := (top (y, x + bit c + bit d) t).1.isLt
  apply Prod.ext <;> apply BitVec.eq_of_toNat_eq <;> simp only [hv] <;> omega

theorem high_bound (n q z w : W) :
    (mulHi n q).toNat + (carry (n*q) z false).toNat < 2^64 ∧
    (mulHi n q).toNat + (carry (n*q) z false).toNat +
      (carry (n*q + z) w false).toNat < 2^64 := by
  have ha := adc_carry (n*q) z false
  have hb := adc_carry (n*q + z) w false
  have hc := mul_toNat n q
  have hd := word64.mul_le n q
  have := z.isLt
  have := w.isLt
  simp [adcV] at ha hb
  omega

structure Pass where
  a : Digits
  n : Digits
  t : Digits
  b : W
  w : W

namespace Pass
variable (p : Pass)

/-- The software pipeline defers the last carry in the modulus stream to
the beginning of the next iteration. -/
def low := mac (p.a 0) p.b (p.t 0)
def q := p.low.1 * p.w
def init : C := (p.low.2, (mac (p.n 0) p.q p.low.1).2)
def f (j : Nat) := step (p.a (j+1)) (p.n (j+1)) (p.t (j+1)) p.b p.q
def c := carries p.f p.init
def out (k : Nat) := passOut p.f p.init k (p.t k)

theorem cancel (h : ((p.n 0).toNat * p.w.toNat + 1) % 2^64 = 0) :
    (mac (p.n 0) p.q p.low.1).1 = 0 := by
  rw [q, BitVec.mul_comm]
  exact mac_q _ _ _ h

theorem value (k : Nat) (hk : 0 < k) (h : ((p.n 0).toNat * p.w.toNat + 1) % 2^64 = 0) :
    2^64 * val (p.out k) (k+1) =
      val p.t (k+1) + val p.a k * p.b.toNat + p.q.toNat * val p.n k := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact pass_nat p.a p.n p.t p.b p.q K (p.cancel h)

theorem next (j : Nat) : p.c (j+1) = (p.f j (p.c j)).2 := rfl

theorem store (j k : Nat) (hj : j+1 < k) : p.out k j = (p.f j (p.c j)).1 := by
  simp only [out, passOut, hj, ↓reduceIte, stored, c]

theorem last (j k : Nat) (hj : j+2 = k) :
    (p.out k (j+1), p.out k k) = top (p.f j (p.c j)).2 (p.t k) := by
  subst k
  simp [out, passOut, c, carries]

end Pass

/-- The natural-number inverse condition also gives the word cancellation
condition, even when neither multiplicand is reduced. -/
theorem low_inv (n : Digits) (k : Nat) (w : W) (hk : 0 < k)
    (h : (val n k * w.toNat + 1) % 2^64 = 0) :
    ((n 0).toNat * w.toNat + 1) % 2^64 = 0 := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have he : val n (K+1) % 2^64 = (n 0).toNat % 2^64 := by
    rw [val, gsum_succ, Nat.add_mul_mod_self_left]
  rwa [Nat.add_mod, Nat.mul_mod, he, ← Nat.mul_mod, ← Nat.add_mod] at h

/-- Track the full quotient bound through all passes. This permits the
product bound to be used only in the final postcondition. -/
def Result (a b n t : Digits) (k i : Nat) : Prop :=
  ∃ Q < 2^(64*i), 2^(64*i) * val t (k+1) = val a k * val b i + Q * val n k

theorem Result.next {p : Pass} {b : Digits} {k i : Nat} (h : Result p.a b p.n p.t k i)
    (hk : 0 < k) (hw : ((p.n 0).toNat * p.w.toNat + 1) % 2^64 = 0) (hb : p.b = b i) :
    Result p.a b p.n (p.out k) k (i+1) := by
  obtain ⟨Q, hQ, he⟩ := h
  have hp := p.value k hk hw
  rw [hb] at hp
  refine ⟨Q + 2^(64*i)*p.q.toNat, ?_, ?_⟩
  · rw [Nat.mul_succ, Nat.pow_add]
    have := Nat.mul_le_mul_left (2^(64*i)) (Nat.succ_le_of_lt p.q.isLt)
    rw [Nat.mul_succ] at this
    omega
  · rw [Nat.mul_succ, Nat.pow_add, Nat.mul_assoc, hp,
      show val b (i+1) = val b i + (b i).toNat * 2^(64*i) from rfl]
    linear_combination he

end rind.aarch64.bn
