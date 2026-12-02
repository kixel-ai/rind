module
public import Rind.X86_64.Funs
public import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
@[expose] public section
open Aeneas Aeneas.Std Result

namespace rind.x86_64

/-- The field operations used by RFC 9380 Appendix F.2.1.2, on the curve's
representation of reduced field elements (Montgomery on P-256 and P-384). -/
structure SqrtRatioField {C : Type} (ops : mid.hash_to_curve.Curve C) (p : ℕ)
    (repr : ZMod p → C) (c₂ : ZMod p) where
  mul : ∀ a b, ops.mul (repr a) (repr b) = ok (repr (a * b))
  sqr : ∀ a, ops.sqr (repr a) = ok (repr (a ^ 2))
  pow_c1 : ∀ a, ops.pow_c1 (repr a) = ok (repr (a ^ ((p - 3) / 4)))
  c2 : ops.SQRT_MINUS_Z = ok (repr c₂)
  eq : ∀ a b, ops.ct_eq (repr a) (repr b) = ok (decide (a = b))
  select : ∀ a b (choice : Bool), ops.select (repr a) (repr b) choice =
    ok (repr (if choice then b else a))

/-- For a nonzero denominator, the translated square-root ratio test succeeds
exactly on squares and returns a root of u/v or Z·u/v in the two cases. -/
theorem sqrt_ratio_spec {C : Type} (ops : mid.hash_to_curve.Curve C)
    (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) (repr : ZMod p → C)
    (z c₂ : ZMod p) (hc₂ : c₂ ^ 2 = -z) (h : SqrtRatioField ops p repr c₂)
    (u v : ZMod p) (hv : v ≠ 0) :
    ∃ (qr : Bool) (y : ZMod p),
      mid.hash_to_curve.sqrt_ratio ops (repr u) (repr v) = ok (qr, repr y) ∧
      (qr = true ↔ IsSquare (u / v)) ∧ y ^ 2 * v = (if qr then u else z * u) := by
  let a := v ^ 2 * (u * v)
  let r := a ^ ((p - 3) / 4) * (u * v)
  have hr : r ^ 2 * v = u * a ^ (p / 2) := by
    calc r ^ 2 * v = u * ((a ^ ((p - 3) / 4)) ^ 2 * a) := by
           change (a ^ ((p - 3) / 4) * (u * v)) ^ 2 * v =
             u * ((a ^ ((p - 3) / 4)) ^ 2 * (v ^ 2 * (u * v)))
           ring
         _ = u * a ^ (p / 2) := by
           rw [← pow_mul, ← pow_succ, show (p - 3) / 4 * 2 + 1 = p / 2 by omega]
  have run : mid.hash_to_curve.sqrt_ratio ops (repr u) (repr v) =
      ok (decide (r ^ 2 * v = u), repr (if r ^ 2 * v = u then r else r * c₂)) := by
    simp [mid.hash_to_curve.sqrt_ratio, h.mul, h.sqr, h.pow_c1, h.c2, h.eq, h.select,
      bind_ok, r, a]
  by_cases hs : r ^ 2 * v = u
  · refine ⟨true, r, by simpa [hs] using run, ?_, by simpa using hs⟩
    simp only [true_iff]
    exact ⟨r, by rw [← hs, mul_div_cancel_right₀ _ hv, pow_two]⟩
  · have hu : u ≠ 0 := by
      rintro rfl
      exact hs (by simp [r])
    have ha : a ≠ 0 := mul_ne_zero (pow_ne_zero _ hv) (mul_ne_zero hu hv)
    have hχ : a ^ (p / 2) ≠ 1 := fun e => hs (by rw [hr, e, mul_one])
    have hn := (ZMod.pow_div_two_eq_neg_one_or_one p ha).resolve_left hχ
    refine ⟨false, r * c₂, by simpa [hs] using run, ?_, ?_⟩
    · simp only [Bool.false_eq_true, false_iff]
      rintro ⟨w, hw⟩
      apply hχ
      apply (ZMod.euler_criterion p ha).mp
      refine ⟨w * v ^ 2, ?_⟩
      have he := (div_eq_iff hv).mp hw
      dsimp [a]
      rw [he]
      ring
    · simp only [Bool.false_eq_true, ite_false, mul_pow, hc₂]
      rw [hn, mul_neg_one] at hr
      linear_combination (-z) * hr

end rind.x86_64
