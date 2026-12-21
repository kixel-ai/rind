module
public import Rind.Nist
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination
@[expose] public section
open rind.spec

/-! Arithmetic at the boundaries of the unsaturated Solinas representation.
An input digit can equal its radix. The subtraction and add-back must work
at that endpoint, even with a borrow into or out of the digit. -/

namespace rind.armv7.nist.P521
set_option exponentiation.threshold 768

/-- Bit position of limb i in the generated unsaturated Solinas evaluation. -/
def offset (i : Nat) := (521 * i + 18) / 19

/-- One past the largest canonical digit of limb i. -/
def radix (i : Nat) := 2 ^ (offset (i + 1) - offset i)

theorem width (i : Nat) : offset (i + 1) - offset i = 27 ∨ offset (i + 1) - offset i = 28 := by
  unfold offset
  omega

theorem radix_cases (i : Nat) : radix i = 2 ^ 27 ∨ radix i = 2 ^ 28 := by
  unfold radix
  rcases width i with h | h <;> simp [h]

theorem scale_next (i : Nat) : 2 ^ offset (i + 1) = 2 ^ offset i * radix i := by
  rw [radix, ← pow_add, Nat.add_sub_of_le (by unfold offset; omega)]

/-- Value of the first n digits, including all carry bits. -/
def digits (x : Nat → Nat) (n : Nat) : Nat :=
  ∑ i ∈ Finset.range n, 2 ^ offset i * x i

theorem digits_succ (x : Nat → Nat) (n : Nat) :
    digits x (n + 1) = digits x n + 2 ^ offset n * x n :=
  Finset.sum_range_succ _ _

theorem digits_bound (x : Nat → Nat) (n : Nat) (hx : ∀ i < n, x i < radix i) :
    digits x n < 2 ^ offset n := by
  induction n with
  | zero => simp [digits, offset]
  | succ n ih =>
    have h := ih fun i hi => hx i (by omega)
    have h' := Nat.mul_le_mul_left (2 ^ offset n) (hx n (by omega) : x n + 1 ≤ radix n)
    rw [digits_succ, scale_next]
    rw [Nat.mul_succ] at h'
    omega

/-- Even with every extra carry bit set, one subtraction suffices. -/
theorem tight_bound (x : Nat → Nat) (hx : ∀ i < 19, x i ≤ radix i) :
    digits x 19 < 2 * p521 := by
  have h (n : Nat) (hn : n ≤ 19) : 2 * digits x n + 3 ≤ 3 * 2 ^ offset n := by
    induction n with
    | zero => simp [digits, offset]
    | succ n ih =>
      have hp := ih (by omega)
      have hd : 2 * x n + 3 ≤ 3 * radix n := by
        have := hx n hn
        rcases radix_cases n with h | h <;> omega
      have hm := Nat.mul_le_mul_left (2 ^ offset n) hd
      rw [digits_succ, scale_next]
      zify at hm hp ⊢
      linear_combination hm + hp
  have := h 19 le_rfl
  rw [show offset 19 = 521 by decide] at this
  unfold p521
  omega

/-- Cutting a value at each offset recovers its low 521 bits. -/
theorem digits_cut (m : Nat) (x : Nat → Nat)
    (hx : ∀ i < 19, x i = m / 2 ^ offset i % radix i) :
    digits x 19 = m % 2 ^ 521 := by
  suffices ∀ n ≤ 19, digits x n + 2 ^ offset n * (m / 2 ^ offset n) = m by
    have h := this 19 le_rfl
    rw [show offset 19 = 521 by decide] at h
    have := Nat.mod_add_div m (2 ^ 521)
    omega
  intro n hn
  induction n with
  | zero => simp [digits, offset]
  | succ n ih =>
    rw [digits_succ, hx n hn, scale_next, ← Nat.div_div_eq_div_mul, Nat.mul_assoc, Nat.add_assoc,
      ← Nat.mul_add, Nat.mod_add_div]
    exact ih (by omega)

/-- Truncation to the digit width changes the weight of the outgoing
borrow from 2^32 to the digit radix. -/
theorem borrow_digit (i x b d c : Nat) (hx : x ≤ radix i) (hb : b ≤ 1)
    (hd : d < 2 ^ 32)
    (he : x + 2 ^ 32 * c = d + (radix i - 1) + b) :
    x + radix i * c = d % radix i + (radix i - 1) + b := by
  rcases radix_cases i with h | h <;> rw [h] at hx he ⊢ <;> omega

/-- Add back all ones precisely when the final subtraction borrowed. -/
theorem carry_digit (i d f c : Nat) (hd : d < radix i) (hf : f ≤ 1) (hc : c ≤ 1) :
    let s := d + (radix i - 1) * f + c
    s < 2 ^ 32 ∧ s / radix i ≤ 1 ∧ s % radix i + radix i * (s / radix i) = s := by
  dsimp only
  refine ⟨?_, ?_, Nat.mod_add_div _ _⟩ <;>
    rcases radix_cases i with h | h <;> rw [h] at hd ⊢ <;> omega

/-- Cancel the two whole-array carries after subtraction and add-back. -/
theorem reduced (x d r b c : Nat) (hx : x < 2 * p521) (hd : d < 2 ^ 521)
    (hr : r < 2 ^ 521) (hb : b ≤ 1) (_hc : c ≤ 1)
    (hs : x + 2 ^ 521 * b = d + p521)
    (ha : d + p521 * b = r + 2 ^ 521 * c) :
    r = x % p521 := by
  unfold p521 at *
  by_cases h : b = 0
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega


/-- Prefix invariant for a little-endian subtraction of the all-ones modulus.
The outgoing bit restores precisely the weight of the next digit. -/
def Subtracted (x r : Nat → Nat) (i b : Nat) : Prop :=
  b ≤ 1 ∧ (∀ k < i, r k < radix k) ∧
  digits x i + 2 ^ offset i * b + 1 = digits r i + 2 ^ offset i

/-- The source stays unchanged beyond the prefix being overwritten. -/
def Restored (d r : Nat → Nat) (f i c : Nat) : Prop :=
  c ≤ 1 ∧ (∀ k < i, r k < radix k) ∧ (∀ k ≥ i, k < 19 → r k = d k) ∧
  digits d i + 2 ^ offset i * f = digits r i + 2 ^ offset i * c + f

theorem digits_congr {r s : Nat → Nat} {i : Nat} (h : ∀ k < i, s k = r k) :
    digits s i = digits r i := by
  apply Finset.sum_congr rfl
  intro j hj
  rw [h j (Finset.mem_range.mp hj)]

theorem Subtracted.step {x r s : Nat → Nat} {i b c : Nat} (hr : Subtracted x r i b)
    (hs : ∀ k < i, s k = r k) (hc : c ≤ 1) (hl : s i < radix i)
    (he : x i + radix i * c = s i + (radix i - 1) + b) :
    Subtracted x s (i + 1) c := by
  obtain ⟨-, hd, hp⟩ := hr
  refine ⟨hc, fun k hk => ?_, ?_⟩
  · by_cases h : k = i
    · exact h.symm ▸ hl
    rw [hs k (by omega)]
    exact hd k (by omega)
  · have hr : 0 < radix i := Nat.two_pow_pos _
    have he' : x i + radix i * c + 1 = s i + radix i + b := by omega
    rw [digits_succ, digits_succ, digits_congr hs, scale_next]
    zify at hp he' ⊢
    linear_combination hp + (2 : ℤ) ^ offset i * he'

theorem Restored.step {d r s : Nat → Nat} {f i c e : Nat} (hr : Restored d r f i c)
    (hs : ∀ k < 19, k ≠ i → s k = r k) (hi : i < 19) (hc : e ≤ 1) (hl : s i < radix i)
    (he : s i + radix i * e = r i + (radix i - 1) * f + c) :
    Restored d s f (i + 1) e := by
  obtain ⟨-, hd, ht, hp⟩ := hr
  have hs' (k : Nat) (hk : k < i) : s k = r k := hs k (by omega) (by omega)
  refine ⟨hc, fun k hk => ?_, fun k hk hk' => ?_, ?_⟩
  · by_cases h : k = i
    · exact h.symm ▸ hl
    rw [hs' k (by omega)]
    exact hd k (by omega)
  · rw [hs k hk' (by omega), ht k (by omega) hk']
  · have hr : 0 < radix i := Nat.two_pow_pos _
    rw [ht i le_rfl hi] at he
    rw [digits_succ, digits_succ, digits_congr hs', scale_next]
    zify [hr] at hp he ⊢
    linear_combination hp - (2 : ℤ) ^ offset i * he

end rind.armv7.nist.P521
