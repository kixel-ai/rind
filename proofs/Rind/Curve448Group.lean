module
public import Rind.Curve448
public import Rind.Edwards
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Int.GCD
public import Mathlib.Tactic.NormNum.LegendreSymbol
@[expose] public section
open Aeneas Aeneas.Std rind.spec rind.edwards
set_option exponentiation.threshold 512
set_option maxRecDepth 4096

/-!
# Edwards448's group law, 4-isogeny, and half-GCD verification

1. **Untwisted Edwards group law (`UntwPoint d`)**:
   Over any field `F` with `2 ≠ 0` and `¬IsSquare d`, the untwisted Edwards
   curve `x² + y² = 1 + d x² y²` has a complete unified addition law forming an
   `AddCommGroup`. Its closure and associativity polynomial identities are
   derived directly from `Rind.Edwards`'s twisted (`a = -1`) identities by
   evaluating them in `R[i]` (`i² = -1`) at `x_k ↦ i · u_k`, `d ↦ -d`.

2. **Edwards448 group order and exact 4-torsion**:
   `p448_prime` and `n448_prime` (from `Rind.Curve448`) make `ZMod p448` and
   `ZMod n448` fields. Using projective arithmetic checked by the kernel,
   `[n448]B = 0` with `B ≠ 0`, so `addOrderOf B = n448`. Together with the
   order-4 point `(1, 0)` and the algebraic non-existence of order-8 points
   (`y² - x² = 0` would make `1 - d = 39082` a square), every point on
   Edwards448 satisfies `(4 * n448) • P = 0` and
   `4 • P = 0 ↔ P.1 = 0 ∨ P.2 = 0`.

3. **The 4-isogeny pair `(ψ, φ)` between untwisted Ed448 and twisted Ed448**:
   - `ψ(x, y) = (2xy / (y² - x²), (x² + y²) / (2 - (x² + y²)))` maps untwisted
     Ed448 (`a = +1, d = -39081`) totally onto twisted Ed448
     (`a' = -1, d' = -39082`).
   - Twisted Edwards addition is complete on `Im(ψ)` (its denominators
     `1 ± d' x₁ x₂ y₁ y₂` never vanish on `Im(ψ)`), `ψ` is a group homomorphism,
     and `ker(ψ) = E[4]`.
   - The dual `φ(x, y) = (2xy / (y² + x²), (y² - x²) / (2 - (y² - x²)))` is
     total on twisted Ed448 and satisfies `φ(ψ(P)) = 4 • P`.

4. **Half-GCD verification equivalence (`half_gcd_verify_iff`)** and the
   **birational map to Curve448 Montgomery (`untwisted_to_montgomery_curve`)**.
-/

namespace rind.curve448_group

/-! ## Untwisted Edwards polynomial identities from `Rind.Edwards` via `R[i]` -/

section UntwCore

/-- The ring `R[i] = R[X]/(X² + 1)` for pulling `a = -1` polynomial identities
back to untwisted Edwards `a = +1`. -/
@[ext]
structure ComplexRing (R : Type*) where
  re : R
  im : R

namespace ComplexRing

variable {R : Type*} [CommRing R]

instance : Zero (ComplexRing R) := ⟨⟨0, 0⟩⟩
instance : One (ComplexRing R) := ⟨⟨1, 0⟩⟩
instance : Add (ComplexRing R) := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg (ComplexRing R) := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub (ComplexRing R) := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Mul (ComplexRing R) :=
  ⟨fun a b => ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
instance : NatCast (ComplexRing R) := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast (ComplexRing R) := ⟨fun z => ⟨z, 0⟩⟩

@[simp] theorem re_zero : (0 : ComplexRing R).re = 0 := rfl
@[simp] theorem im_zero : (0 : ComplexRing R).im = 0 := rfl
@[simp] theorem re_one : (1 : ComplexRing R).re = 1 := rfl
@[simp] theorem im_one : (1 : ComplexRing R).im = 0 := rfl
@[simp] theorem re_add (a b : ComplexRing R) : (a + b).re = a.re + b.re := rfl
@[simp] theorem im_add (a b : ComplexRing R) : (a + b).im = a.im + b.im := rfl
@[simp] theorem re_sub (a b : ComplexRing R) : (a - b).re = a.re - b.re := rfl
@[simp] theorem im_sub (a b : ComplexRing R) : (a - b).im = a.im - b.im := rfl
@[simp] theorem re_neg (a : ComplexRing R) : (-a).re = -a.re := rfl
@[simp] theorem im_neg (a : ComplexRing R) : (-a).im = -a.im := rfl
@[simp] theorem re_mul (a b : ComplexRing R) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] theorem im_mul (a b : ComplexRing R) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] theorem re_natCast (n : ℕ) : (n : ComplexRing R).re = n := rfl
@[simp] theorem im_natCast (n : ℕ) : (n : ComplexRing R).im = 0 := rfl
@[simp] theorem re_intCast (z : ℤ) : (z : ComplexRing R).re = z := rfl
@[simp] theorem im_intCast (z : ℤ) : (z : ComplexRing R).im = 0 := rfl

instance : CommRing (ComplexRing R) where
  add_assoc a b c := by apply ComplexRing.ext <;> simp only [re_add, im_add] <;> ring
  zero_add a := by apply ComplexRing.ext <;> simp only [re_add, im_add, re_zero, im_zero] <;> ring
  add_zero a := by apply ComplexRing.ext <;> simp only [re_add, im_add, re_zero, im_zero] <;> ring
  nsmul := nsmulRec
  add_comm a b := by apply ComplexRing.ext <;> simp only [re_add, im_add] <;> ring
  zsmul := zsmulRec
  neg_add_cancel a := by apply ComplexRing.ext <;> simp only [re_add, im_add, re_neg, im_neg, re_zero, im_zero] <;> ring
  sub_eq_add_neg a b := by apply ComplexRing.ext <;> simp only [re_sub, im_sub, re_add, im_add, re_neg, im_neg] <;> ring
  mul_assoc a b c := by apply ComplexRing.ext <;> simp only [re_mul, im_mul] <;> ring
  one_mul a := by apply ComplexRing.ext <;> simp only [re_mul, im_mul, re_one, im_one] <;> ring
  mul_one a := by apply ComplexRing.ext <;> simp only [re_mul, im_mul, re_one, im_one] <;> ring
  left_distrib a b c := by apply ComplexRing.ext <;> simp only [re_mul, im_mul, re_add, im_add] <;> ring
  right_distrib a b c := by apply ComplexRing.ext <;> simp only [re_mul, im_mul, re_add, im_add] <;> ring
  zero_mul a := by apply ComplexRing.ext <;> simp only [re_mul, im_mul, re_zero, im_zero] <;> ring
  mul_zero a := by apply ComplexRing.ext <;> simp only [re_mul, im_mul, re_zero, im_zero] <;> ring
  mul_comm a b := by apply ComplexRing.ext <;> simp only [re_mul, im_mul] <;> ring
  natCast_zero := by apply ComplexRing.ext <;> simp
  natCast_succ n := by apply ComplexRing.ext <;> simp
  intCast_ofNat n := by apply ComplexRing.ext <;> simp
  intCast_negSucc n := by apply ComplexRing.ext <;> simp

@[simp] theorem re_sq (a : ComplexRing R) : (a ^ 2).re = a.re ^ 2 - a.im ^ 2 := by
  rw [sq, re_mul, sq, sq]
@[simp] theorem im_sq (a : ComplexRing R) : (a ^ 2).im = 2 * a.re * a.im := by
  rw [sq, im_mul]; ring

end ComplexRing

variable {R : Type*} [CommRing R]

private theorem lift_curve (d x y : R) (h : x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2) :
    -(⟨0, x⟩ : ComplexRing R) ^ 2 + ⟨y, 0⟩ ^ 2 =
      1 + ⟨-d, 0⟩ * (⟨0, x⟩ : ComplexRing R) ^ 2 * ⟨y, 0⟩ ^ 2 := by
  apply ComplexRing.ext
  · simp; linear_combination h
  · simp

/-- Closure for untwisted Edwards `x² + y² = 1 + d x² y²`, with denominators cleared. -/
theorem untw_closure_core (d x1 y1 x2 y2 : R)
    (h1 : x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2)
    (h2 : x2 ^ 2 + y2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2) :
    (x1 * y2 + y1 * x2) ^ 2 * (1 - d * x1 * x2 * y1 * y2) ^ 2 +
      (y1 * y2 - x1 * x2) ^ 2 * (1 + d * x1 * x2 * y1 * y2) ^ 2 =
    (1 + d * x1 * x2 * y1 * y2) ^ 2 * (1 - d * x1 * x2 * y1 * y2) ^ 2 +
      d * (x1 * y2 + y1 * x2) ^ 2 * (y1 * y2 - x1 * x2) ^ 2 := by
  have hc := closure_core (⟨-d, 0⟩ : ComplexRing R) ⟨0, x1⟩ ⟨y1, 0⟩ ⟨0, x2⟩ ⟨y2, 0⟩
    (lift_curve d x1 y1 h1) (lift_curve d x2 y2 h2)
  have hre := congrArg ComplexRing.re hc
  simp only [ComplexRing.re_add, ComplexRing.re_sub, ComplexRing.re_neg, ComplexRing.re_mul,
    ComplexRing.im_add, ComplexRing.im_sub, ComplexRing.im_neg, ComplexRing.im_mul,
    ComplexRing.re_sq, ComplexRing.im_sq, ComplexRing.re_one, ComplexRing.im_one] at hre
  linear_combination hre

/-- Associativity of the x-coordinate for untwisted Edwards, with denominators cleared. -/
theorem untw_assoc_x_core (d x1 y1 x2 y2 x3 y3 : R)
    (h1 : x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2)
    (h2 : x2 ^ 2 + y2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2)
    (h3 : x3 ^ 2 + y3 ^ 2 = 1 + d * x3 ^ 2 * y3 ^ 2) :
    ((x1 * y2 + y1 * x2) * y3 * (1 - d * x1 * x2 * y1 * y2) +
        (y1 * y2 - x1 * x2) * x3 * (1 + d * x1 * x2 * y1 * y2)) *
      ((1 + d * x2 * x3 * y2 * y3) * (1 - d * x2 * x3 * y2 * y3) +
        d * x1 * y1 * (x2 * y3 + y2 * x3) * (y2 * y3 - x2 * x3)) =
    (x1 * (y2 * y3 - x2 * x3) * (1 + d * x2 * x3 * y2 * y3) +
        y1 * (x2 * y3 + y2 * x3) * (1 - d * x2 * x3 * y2 * y3)) *
      ((1 + d * x1 * x2 * y1 * y2) * (1 - d * x1 * x2 * y1 * y2) +
        d * x3 * y3 * (x1 * y2 + y1 * x2) * (y1 * y2 - x1 * x2)) := by
  have hx := assoc_x_core (⟨-d, 0⟩ : ComplexRing R)
    ⟨0, x1⟩ ⟨y1, 0⟩ ⟨0, x2⟩ ⟨y2, 0⟩ ⟨0, x3⟩ ⟨y3, 0⟩
    (lift_curve d x1 y1 h1) (lift_curve d x2 y2 h2) (lift_curve d x3 y3 h3)
  have him := congrArg ComplexRing.im hx
  simp only [ComplexRing.re_add, ComplexRing.re_sub, ComplexRing.re_mul,
    ComplexRing.im_add, ComplexRing.im_sub, ComplexRing.im_mul,
    ComplexRing.re_one, ComplexRing.im_one] at him
  linear_combination him

/-- Associativity of the y-coordinate for untwisted Edwards, with denominators cleared. -/
theorem untw_assoc_y_core (d x1 y1 x2 y2 x3 y3 : R)
    (h1 : x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2)
    (h2 : x2 ^ 2 + y2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2)
    (h3 : x3 ^ 2 + y3 ^ 2 = 1 + d * x3 ^ 2 * y3 ^ 2) :
    ((y1 * y2 - x1 * x2) * y3 * (1 + d * x1 * x2 * y1 * y2) -
        (x1 * y2 + y1 * x2) * x3 * (1 - d * x1 * x2 * y1 * y2)) *
      ((1 + d * x2 * x3 * y2 * y3) * (1 - d * x2 * x3 * y2 * y3) -
        d * x1 * y1 * (x2 * y3 + y2 * x3) * (y2 * y3 - x2 * x3)) =
    (y1 * (y2 * y3 - x2 * x3) * (1 + d * x2 * x3 * y2 * y3) -
        x1 * (x2 * y3 + y2 * x3) * (1 - d * x2 * x3 * y2 * y3)) *
      ((1 + d * x1 * x2 * y1 * y2) * (1 - d * x1 * x2 * y1 * y2) -
        d * x3 * y3 * (x1 * y2 + y1 * x2) * (y1 * y2 - x1 * x2)) := by
  have hy := assoc_y_core (⟨-d, 0⟩ : ComplexRing R)
    ⟨0, x1⟩ ⟨y1, 0⟩ ⟨0, x2⟩ ⟨y2, 0⟩ ⟨0, x3⟩ ⟨y3, 0⟩
    (lift_curve d x1 y1 h1) (lift_curve d x2 y2 h2) (lift_curve d x3 y3 h3)
  have hre := congrArg ComplexRing.re hy
  simp only [ComplexRing.re_add, ComplexRing.re_sub, ComplexRing.re_mul,
    ComplexRing.im_add, ComplexRing.im_sub, ComplexRing.im_mul,
    ComplexRing.re_one, ComplexRing.im_one] at hre
  linear_combination hre

end UntwCore

/-! ## Complete untwisted Edwards group over a field `F` -/

section UntwGroup

variable {F : Type*} [Field F]

/-- `P` is on the untwisted Edwards curve `x² + y² = 1 + d x² y²`. -/
def UntwOnCurve (d : F) (P : F × F) : Prop :=
  P.1 ^ 2 + P.2 ^ 2 = 1 + d * P.1 ^ 2 * P.2 ^ 2

/-- Unified addition formula for untwisted Edwards (`a = +1`). -/
def untwAdd (d : F) (P Q : F × F) : F × F :=
  ((P.1 * Q.2 + P.2 * Q.1) / (1 + d * P.1 * Q.1 * P.2 * Q.2),
   (P.2 * Q.2 - P.1 * Q.1) / (1 - d * P.1 * Q.1 * P.2 * Q.2))

/-- Sufficient conditions for untwisted Edwards addition to be complete: `2 ≠ 0` and `¬IsSquare d`. -/
class UntwComplete (d : F) : Prop where
  two_ne_zero : (2 : F) ≠ 0
  not_square : ¬IsSquare d

variable {d : F}

/-- Bernstein–Lange completeness for untwisted Edwards: `(d x₁ x₂ y₁ y₂)² ≠ 1`. -/
theorem untw_sq_ne_one [hc : UntwComplete d] {x1 y1 x2 y2 : F}
    (h1 : UntwOnCurve d (x1, y1)) (h2 : UntwOnCurve d (x2, y2)) :
    (d * x1 * x2 * y1 * y2) ^ 2 ≠ 1 := by
  intro ht
  simp only [UntwOnCurve] at h1 h2
  have hne : d * x1 * x2 * y1 * y2 ≠ 0 := by
    intro h0; rw [h0] at ht; simp at ht
  have hx1 : x1 ≠ 0 := by rintro rfl; simp at hne
  have hy1 : y1 ≠ 0 := by rintro rfl; simp at hne
  have hx2 : x2 ≠ 0 := by rintro rfl; simp at hne
  have eP : (x1 + d * x1 * x2 * y1 * y2 * y1) ^ 2 = d * (x1 * y1) ^ 2 * (x2 + y2) ^ 2 := by
    linear_combination h1 - d * x1 ^ 2 * y1 ^ 2 * h2 + (y1 ^ 2 - 1) * ht
  have eM : (x1 - d * x1 * x2 * y1 * y2 * y1) ^ 2 = d * (x1 * y1) ^ 2 * (x2 - y2) ^ 2 := by
    linear_combination h1 - d * x1 ^ 2 * y1 ^ 2 * h2 + (y1 ^ 2 - 1) * ht
  have sq : ∀ u v : F, v ≠ 0 → u ^ 2 = d * (x1 * y1) ^ 2 * v ^ 2 → False := by
    intro u v hv huv
    refine hc.not_square ⟨u / (x1 * y1 * v), ?_⟩
    field_simp
    linear_combination -huv
  by_cases hp : x2 + y2 = 0
  · by_cases hm : x2 - y2 = 0
    · have : 2 * x2 = 0 := by linear_combination hp + hm
      simp [hc.two_ne_zero, hx2] at this
    · exact sq _ _ hm eM
  · exact sq _ _ hp eP

theorem untw_one_add_ne_zero [UntwComplete d] {x1 y1 x2 y2 : F}
    (h1 : UntwOnCurve d (x1, y1)) (h2 : UntwOnCurve d (x2, y2)) :
    1 + d * x1 * x2 * y1 * y2 ≠ 0 := fun h =>
  untw_sq_ne_one h1 h2 (by linear_combination (d * x1 * x2 * y1 * y2 - 1) * h)

theorem untw_one_sub_ne_zero [UntwComplete d] {x1 y1 x2 y2 : F}
    (h1 : UntwOnCurve d (x1, y1)) (h2 : UntwOnCurve d (x2, y2)) :
    1 - d * x1 * x2 * y1 * y2 ≠ 0 := fun h =>
  untw_sq_ne_one h1 h2 (by linear_combination (-1 - d * x1 * x2 * y1 * y2) * h)

private theorem untw_onCurve_div {a b c e : F} (hb : b ≠ 0) (he : e ≠ 0)
    (h : a ^ 2 * e ^ 2 + c ^ 2 * b ^ 2 = b ^ 2 * e ^ 2 + d * a ^ 2 * c ^ 2) :
    UntwOnCurve d (a / b, c / e) := by
  simp only [UntwOnCurve]
  field_simp [hb, he]
  linear_combination h

theorem untw_add_onCurve [UntwComplete d] {P Q : F × F}
    (hP : UntwOnCurve d P) (hQ : UntwOnCurve d Q) :
    UntwOnCurve d (untwAdd d P Q) := by
  obtain ⟨x1, y1⟩ := P
  obtain ⟨x2, y2⟩ := Q
  refine untw_onCurve_div (untw_one_add_ne_zero hP hQ) (untw_one_sub_ne_zero hP hQ) ?_
  simp only [UntwOnCurve] at hP hQ
  exact untw_closure_core d x1 y1 x2 y2 hP hQ

theorem untw_add_comm (P Q : F × F) : untwAdd d P Q = untwAdd d Q P := by
  simp only [untwAdd]; ring_nf

theorem untw_add_zero (P : F × F) : untwAdd d P (0, 1) = P := by
  simp [untwAdd]

theorem untw_add_neg [UntwComplete d] {P : F × F} (hP : UntwOnCurve d P) :
    untwAdd d P (-P.1, P.2) = (0, 1) := by
  obtain ⟨x, y⟩ := P
  have hN : UntwOnCurve d (-x, y) := by simp only [UntwOnCurve] at hP ⊢; linear_combination hP
  have hs := untw_one_sub_ne_zero hP hN
  simp only [UntwOnCurve, untwAdd, Prod.mk.injEq] at hP hs ⊢
  constructor
  · rw [show x * y + y * -x = 0 by ring, zero_div]
  · rw [div_eq_one_iff_eq hs]
    linear_combination hP

private theorem assoc_x_clear {d x1 y1 x3 y3 a1 b1 a2 b2 c1 e1 c2 e2 : F}
    (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0) (he1 : e1 ≠ 0) (he2 : e2 ≠ 0)
    (hL : 1 + d * (a1 / b1) * x3 * (a2 / b2) * y3 ≠ 0)
    (hR : 1 + d * x1 * (c1 / e1) * y1 * (c2 / e2) ≠ 0)
    (h : (a1 * y3 * b2 + a2 * x3 * b1) * (e1 * e2 + d * x1 * y1 * c1 * c2) =
         (x1 * c2 * e1 + y1 * c1 * e2) * (b1 * b2 + d * x3 * y3 * a1 * a2)) :
    (a1 / b1 * y3 + a2 / b2 * x3) / (1 + d * (a1 / b1) * x3 * (a2 / b2) * y3) =
    (x1 * (c2 / e2) + y1 * (c1 / e1)) / (1 + d * x1 * (c1 / e1) * y1 * (c2 / e2)) := by
  rw [div_eq_div_iff hL hR]
  field_simp
  linear_combination h

private theorem assoc_y_clear {d x1 y1 x3 y3 a1 b1 a2 b2 c1 e1 c2 e2 : F}
    (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0) (he1 : e1 ≠ 0) (he2 : e2 ≠ 0)
    (hL : 1 - d * (a1 / b1) * x3 * (a2 / b2) * y3 ≠ 0)
    (hR : 1 - d * x1 * (c1 / e1) * y1 * (c2 / e2) ≠ 0)
    (h : (a2 * y3 * b1 - a1 * x3 * b2) * (e1 * e2 - d * x1 * y1 * c1 * c2) =
         (y1 * c2 * e1 - x1 * c1 * e2) * (b1 * b2 - d * x3 * y3 * a1 * a2)) :
    (a2 / b2 * y3 - a1 / b1 * x3) / (1 - d * (a1 / b1) * x3 * (a2 / b2) * y3) =
    (y1 * (c2 / e2) - x1 * (c1 / e1)) / (1 - d * x1 * (c1 / e1) * y1 * (c2 / e2)) := by
  rw [div_eq_div_iff hL hR]
  field_simp
  linear_combination h

theorem untw_add_assoc [UntwComplete d] {P Q R : F × F}
    (hP : UntwOnCurve d P) (hQ : UntwOnCurve d Q) (hR : UntwOnCurve d R) :
    untwAdd d (untwAdd d P Q) R = untwAdd d P (untwAdd d Q R) := by
  obtain ⟨x1, y1⟩ := P
  obtain ⟨x2, y2⟩ := Q
  obtain ⟨x3, y3⟩ := R
  have hPQ := untw_add_onCurve hP hQ
  have hQR := untw_add_onCurve hQ hR
  have d12p := untw_one_add_ne_zero hP hQ
  have d12m := untw_one_sub_ne_zero hP hQ
  have d23p := untw_one_add_ne_zero hQ hR
  have d23m := untw_one_sub_ne_zero hQ hR
  have dLP := untw_one_add_ne_zero hPQ hR
  have dLM := untw_one_sub_ne_zero hPQ hR
  have dRP := untw_one_add_ne_zero hP hQR
  have dRM := untw_one_sub_ne_zero hP hQR
  simp only [untwAdd] at dLP dLM dRP dRM ⊢
  simp only [UntwOnCurve] at hP hQ hR
  rw [Prod.mk.injEq]
  exact ⟨assoc_x_clear d12p d12m d23p d23m dLP dRP (untw_assoc_x_core d x1 y1 x2 y2 x3 y3 hP hQ hR),
         assoc_y_clear d12p d12m d23p d23m dLM dRM (untw_assoc_y_core d x1 y1 x2 y2 x3 y3 hP hQ hR)⟩

/-- Points on the untwisted Edwards curve `x² + y² = 1 + d x² y²` over `F`. -/
abbrev UntwPoint (d : F) := { P : F × F // UntwOnCurve d P }

namespace UntwPoint

@[ext] theorem ext {P Q : UntwPoint d} (h : P.1 = Q.1) : P = Q := Subtype.ext h

instance [UntwComplete d] : Zero (UntwPoint d) :=
  ⟨⟨(0, 1), by simp [UntwOnCurve]⟩⟩

instance [UntwComplete d] : Add (UntwPoint d) :=
  ⟨fun P Q => ⟨untwAdd d P.1 Q.1, untw_add_onCurve P.2 Q.2⟩⟩

instance [UntwComplete d] : Neg (UntwPoint d) :=
  ⟨fun P => ⟨(-P.1.1, P.1.2), by
    have h := P.2; simp only [UntwOnCurve] at h ⊢; linear_combination h⟩⟩

@[simp] theorem val_zero [UntwComplete d] : ((0 : UntwPoint d) : F × F) = (0, 1) := rfl
@[simp] theorem val_add [UntwComplete d] (P Q : UntwPoint d) :
    ((P + Q : UntwPoint d) : F × F) = untwAdd d P.1 Q.1 := rfl
@[simp] theorem val_neg [UntwComplete d] (P : UntwPoint d) :
    ((-P : UntwPoint d) : F × F) = (-P.1.1, P.1.2) := rfl

instance [UntwComplete d] : AddCommGroup (UntwPoint d) where
  add_assoc P Q R := ext (untw_add_assoc P.2 Q.2 R.2)
  zero_add P := ext (by rw [val_add, val_zero, untw_add_comm, untw_add_zero])
  add_zero P := ext (untw_add_zero P.1)
  add_comm P Q := ext (untw_add_comm P.1 Q.1)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel P := ext (by rw [val_add, untw_add_comm]; exact untw_add_neg P.2)

end UntwPoint

end UntwGroup

/-! ## Edwards448 field constants and completeness -/

/-- `d448` in `ZMod p448`. -/
abbrev d448F : ZMod p448 := d448

/-- `dTw448` in `ZMod p448`. -/
abbrev dTw448F : ZMod p448 := dTw448

theorem d448F_eq : d448F = -39081 := by
  unfold d448F d448
  rw [Nat.cast_sub (by unfold p448; decide), ZMod.natCast_self, zero_sub]
  norm_num

theorem dTw448F_eq : dTw448F = -39082 := by
  unfold dTw448F dTw448
  rw [Nat.cast_sub (by unfold p448; decide), ZMod.natCast_self, zero_sub]
  norm_num

theorem dTw448F_eq_sub_one : dTw448F = d448F - 1 := by
  rw [dTw448F_eq, d448F_eq]; ring

theorem two_ne_zero_448 : (2 : ZMod p448) ≠ 0 := by
  rw [show (2 : ZMod p448) = ((2 : ℕ) : ZMod p448) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
  decide +kernel

/-- `-1` is not a square mod `p448` (since `p448 ≡ 3 (mod 4)`). -/
theorem neg_one_not_square_448 : ¬IsSquare (-1 : ZMod p448) := by
  rw [ZMod.exists_sq_eq_neg_one_iff]
  unfold p448; decide

/-- Non-squareness via Euler's criterion: `a ^ ((p448 - 1) / 2) = -1` in `ZMod p448`. -/
private theorem not_square_of_powMod {a : Nat}
    (h : powMod p448 448 a ((p448 - 1) / 2) = p448 - 1) :
    ¬IsSquare (a : ZMod p448) := by
  rintro ⟨r, hr⟩
  have he : ((a : ZMod p448) ^ ((p448 - 1) / 2)) = -1 := by
    have hpow := powMod_eq p448 448 a ((p448 - 1) / 2) (by unfold p448; decide)
    have h1 : (a ^ ((p448 - 1) / 2) : Nat) % p448 = p448 - 1 := by rw [← hpow, h]
    have h2 := congrArg (fun n : Nat => (n : ZMod p448)) h1
    rw [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_sub (by unfold p448; decide),
      ZMod.natCast_self, Nat.cast_one, zero_sub] at h2
    exact h2
  have ha0 : (a : ZMod p448) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by unfold p448; decide)] at he
    exact absurd he.symm (by rw [neg_eq_zero]; exact one_ne_zero)
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact ha0 hr
  have hfermat : r ^ (p448 - 1) = 1 := ZMod.pow_card_sub_one_eq_one hr0
  have h2 : (a : ZMod p448) ^ ((p448 - 1) / 2) = 1 := by
    rw [hr, ← sq, ← pow_mul, show 2 * ((p448 - 1) / 2) = p448 - 1 by unfold p448; decide, hfermat]
  rw [he] at h2
  exact two_ne_zero_448 (by linear_combination -h2)

/-- `d = -39081` is not a square mod `p448`. -/
theorem d448F_not_square : ¬IsSquare d448F :=
  not_square_of_powMod (by decide +kernel)

/-- `1 - d = 39082` is not a square mod `p448`. -/
theorem one_sub_d448F_not_square : ¬IsSquare (1 - d448F) := by
  rw [d448F_eq, show (1 - (-39081 : ZMod p448)) = ((39082 : Nat) : ZMod p448) by norm_num]
  exact not_square_of_powMod (by decide +kernel)

/-- `d' = -39082` is a square mod `p448` (`sqrt(d') = d'^((p448 + 1) / 4)` since `p448 ≡ 3 (mod 4)`). -/
theorem dTw448F_is_square : IsSquare dTw448F := by
  let s : Nat := powMod p448 448 dTw448 ((p448 + 1) / 4)
  have hsq : s * s % p448 = dTw448 := by decide +kernel
  refine ⟨(s : ZMod p448), ?_⟩
  have h2 := congrArg (fun n : Nat => (n : ZMod p448)) hsq
  rw [ZMod.natCast_mod, Nat.cast_mul] at h2
  exact h2.symm

instance : UntwComplete d448F where
  two_ne_zero := two_ne_zero_448
  not_square := d448F_not_square

/-! ## Bridge between `Ed448Point` (`Int × Int`) and `UntwPoint d448F` -/

def ofUntwPoint (Q : UntwPoint d448F) : Ed448Point := ((Q.1.1.val : Int), (Q.1.2.val : Int))

theorem onCurve448_iff (P : Ed448Point) :
    ed448OnCurve P ↔ 0 ≤ P.1 ∧ P.1 < p448 ∧ 0 ≤ P.2 ∧ P.2 < p448 ∧
      UntwOnCurve d448F ((P.1 : ZMod p448), (P.2 : ZMod p448)) := by
  unfold ed448OnCurve UntwOnCurve
  rw [← ZMod.intCast_eq_intCast_iff']
  push_cast
  constructor <;> rintro ⟨h0, h1, h2, h3, h4⟩ <;> exact ⟨h0, h1, h2, h3, by linear_combination h4⟩

theorem ed448OnCurve_ofUntwPoint (Q : UntwPoint d448F) : ed448OnCurve (ofUntwPoint Q) := by
  rw [onCurve448_iff]
  simp only [ofUntwPoint, Int.cast_natCast, ZMod.natCast_zmod_val]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt Q.1.1), Int.natCast_nonneg _,
    Int.ofNat_lt.mpr (ZMod.val_lt Q.1.2), Q.2⟩

def toUntwPoint (P : Ed448Point) (h : ed448OnCurve P) : UntwPoint d448F :=
  ⟨((P.1 : ZMod p448), (P.2 : ZMod p448)), ((onCurve448_iff P).mp h).2.2.2.2⟩

theorem ofUntwPoint_toUntwPoint (P : Ed448Point) (h : ed448OnCurve P) :
    ofUntwPoint (toUntwPoint P h) = P := by
  obtain ⟨h0, h1, h2, h3, -⟩ := (onCurve448_iff P).mp h
  simp only [ofUntwPoint, toUntwPoint, ZMod.val_intCast, Int.emod_eq_of_lt h0 h1,
    Int.emod_eq_of_lt h2 h3]

theorem ed448Add_ofUntwPoint (P Q : UntwPoint d448F) :
    ed448Add (ofUntwPoint P) (ofUntwPoint Q) = ofUntwPoint (P + Q) := by
  simp only [ed448Add, ofUntwPoint, UntwPoint.val_add, untwAdd, Int.cast_natCast,
    ZMod.natCast_zmod_val, div_eq_mul_inv]
  congr 2 <;> ring_nf

theorem ed448Neg_ofUntwPoint (P : UntwPoint d448F) :
    ed448Neg (ofUntwPoint P) = ofUntwPoint (-P) := by
  simp only [ed448Neg, ofUntwPoint, UntwPoint.val_neg, Prod.mk.injEq]
  refine ⟨?_, trivial⟩
  have h1 : ((((-(P.1.1.val : Int) : Int) : ZMod p448).val) : Int) =
      (-(P.1.1.val : Int)) % (p448 : Int) := ZMod.val_intCast (-(P.1.1.val : Int))
  have h2 : (((-(P.1.1.val : Int) : Int) : ZMod p448)) = -P.1.1 := by
    rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [← h1, h2]

theorem ed448Pow_ofUntwPoint (P : UntwPoint d448F) (n : Nat) :
    ed448Pow (ofUntwPoint P) n = ofUntwPoint (n • P) := by
  induction n with
  | zero => simp [ed448Pow, ed448Id, ofUntwPoint, ZMod.val_one]
  | succ n ih =>
    rw [ed448Pow, ih, ed448Add_ofUntwPoint, succ_nsmul']

theorem ed448OnCurve_B : ed448OnCurve ed448B := by
  have hlt1 : ed448B.1 < p448 := by unfold ed448B p448; decide
  have hlt2 : ed448B.2 < p448 := by unfold ed448B p448; decide
  have h01 : 0 ≤ ed448B.1 := by unfold ed448B; decide
  have h02 : 0 ≤ ed448B.2 := by unfold ed448B; decide
  have heq : (ed448B.1.toNat ^ 2 + ed448B.2.toNat ^ 2) % p448 =
      (1 + d448 * ed448B.1.toNat ^ 2 * ed448B.2.toNat ^ 2) % p448 := by
    decide +kernel
  refine ⟨h01, hlt1, h02, hlt2, ?_⟩
  have h1 : ed448B.1 = (ed448B.1.toNat : Int) := (Int.toNat_of_nonneg h01).symm
  have h2 : ed448B.2 = (ed448B.2.toNat : Int) := (Int.toNat_of_nonneg h02).symm
  rw [h1, h2]
  exact_mod_cast heq

/-- RFC 8032's base point `B` as an element of `UntwPoint d448F`. -/
def B448 : UntwPoint d448F := toUntwPoint ed448B ed448OnCurve_B

theorem ofUntwPoint_B448 : ofUntwPoint B448 = ed448B :=
  ofUntwPoint_toUntwPoint ed448B ed448OnCurve_B

/-! ## Projective untwisted Edwards arithmetic for kernel order verification -/

/-- Projective doubling on untwisted Edwards (`a = +1`). -/
def projDoubleNat (P : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let (X, Y, Z) := P
  let B := (X + Y) ^ 2 % p448
  let C := X ^ 2 % p448
  let D := Y ^ 2 % p448
  let E := (C + D) % p448
  let H := Z ^ 2 % p448
  let J := (E + 2 * p448 - 2 * H % p448) % p448
  let X3 := (B + p448 - E) % p448 * J % p448
  let Y3 := E * ((C + p448 - D) % p448) % p448
  let Z3 := E * J % p448
  (X3, Y3, Z3)

/-- Projective addition on untwisted Edwards (`a = +1`, `-d = 39081`). -/
def projAddNat (P Q : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let (X1, Y1, Z1) := P
  let (X2, Y2, Z2) := Q
  let A := Z1 * Z2 % p448
  let B := A ^ 2 % p448
  let C := X1 * X2 % p448
  let D := Y1 * Y2 % p448
  let Eneg := 39081 * C % p448 * D % p448
  let F := (B + Eneg) % p448
  let G := (B + p448 - Eneg) % p448
  let H := ((X1 + Y1) * (X2 + Y2) % p448 + 2 * p448 - C - D) % p448
  let X3 := A * F % p448 * H % p448
  let Y3 := A * G % p448 * ((D + p448 - C) % p448) % p448
  let Z3 := F * G % p448
  (X3, Y3, Z3)

/-- Projective point `(X, Y, Z)` represents affine `Q : UntwPoint d448F`. -/
def ProjRep (P : Nat × Nat × Nat) (Q : UntwPoint d448F) : Prop :=
  (P.2.2 : ZMod p448) ≠ 0 ∧
  (P.1 : ZMod p448) = Q.1.1 * (P.2.2 : ZMod p448) ∧
  (P.2.1 : ZMod p448) = Q.1.2 * (P.2.2 : ZMod p448)

private lemma nat_sub_mod_cast (a b : Nat) (h : b ≤ a) :
    (((a - b) % p448 : Nat) : ZMod p448) = (a : ZMod p448) - (b : ZMod p448) := by
  rw [ZMod.natCast_mod, Nat.cast_sub h]

theorem projDoubleNat_spec {P : Nat × Nat × Nat} {Q : UntwPoint d448F}
    (h : ProjRep P Q) : ProjRep (projDoubleNat P) (Q + Q) := by
  obtain ⟨X, Y, Z⟩ := P
  obtain ⟨hZ, hX, hY⟩ := h
  dsimp only at hZ hX hY
  set x := Q.1.1
  set y := Q.1.2
  have hQ : x ^ 2 + y ^ 2 = 1 + d448F * x ^ 2 * y ^ 2 := Q.2
  have hadd := untw_one_add_ne_zero Q.2 Q.2
  have hsub := untw_one_sub_ne_zero Q.2 Q.2
  have hp_pos : 0 < p448 := by unfold p448; decide
  have hE_eq : (((X ^ 2 % p448 + Y ^ 2 % p448) % p448 : Nat) : ZMod p448) =
      (1 + d448F * x * x * y * y) * (Z : ZMod p448) ^ 2 := by
    push_cast [ZMod.natCast_mod]; rw [hX, hY]; linear_combination (Z : ZMod p448) ^ 2 * hQ
  have hJ_le : 2 * (Z ^ 2 % p448) % p448 ≤ (X ^ 2 % p448 + Y ^ 2 % p448) % p448 + 2 * p448 := by
    have := Nat.mod_lt (2 * (Z ^ 2 % p448)) hp_pos; omega
  have hJ_eq : ((((X ^ 2 % p448 + Y ^ 2 % p448) % p448 + 2 * p448 - 2 * (Z ^ 2 % p448) % p448) % p448 : Nat) : ZMod p448) =
      -(1 - d448F * x * x * y * y) * (Z : ZMod p448) ^ 2 := by
    rw [nat_sub_mod_cast _ _ hJ_le]
    push_cast [ZMod.natCast_mod, ZMod.natCast_self]
    rw [hX, hY]; linear_combination (Z : ZMod p448) ^ 2 * hQ
  have hZ3_eq : ((((X ^ 2 % p448 + Y ^ 2 % p448) % p448 *
      (((X ^ 2 % p448 + Y ^ 2 % p448) % p448 + 2 * p448 - 2 * (Z ^ 2 % p448) % p448) % p448) % p448) : Nat) : ZMod p448) =
      (1 + d448F * x * x * y * y) * (Z : ZMod p448) ^ 2 * (-(1 - d448F * x * x * y * y) * (Z : ZMod p448) ^ 2) := by
    rw [ZMod.natCast_mod, Nat.cast_mul, hE_eq, hJ_eq]
  have hZ3_ne : ((((X ^ 2 % p448 + Y ^ 2 % p448) % p448 *
      (((X ^ 2 % p448 + Y ^ 2 % p448) % p448 + 2 * p448 - 2 * (Z ^ 2 % p448) % p448) % p448) % p448) : Nat) : ZMod p448) ≠ 0 := by
    rw [hZ3_eq]
    exact mul_ne_zero (mul_ne_zero hadd (pow_ne_zero 2 hZ))
      (mul_ne_zero (neg_ne_zero.mpr hsub) (pow_ne_zero 2 hZ))
  have hBE_le : (X ^ 2 % p448 + Y ^ 2 % p448) % p448 ≤ (X + Y) ^ 2 % p448 + p448 := by
    have := Nat.mod_lt (X ^ 2 % p448 + Y ^ 2 % p448) hp_pos; omega
  have hCD_le : Y ^ 2 % p448 ≤ X ^ 2 % p448 + p448 := by
    have := Nat.mod_lt (Y ^ 2) hp_pos; omega
  refine ⟨hZ3_ne, ?_, ?_⟩
  · dsimp only [projDoubleNat, UntwPoint.val_add, untwAdd]
    rw [hZ3_eq, ZMod.natCast_mod, Nat.cast_mul, nat_sub_mod_cast _ _ hBE_le, hJ_eq]
    push_cast [ZMod.natCast_mod, ZMod.natCast_self]
    rw [hX, hY]
    have ha' : (1 + d448F * x * x * y * y) ≠ 0 := hadd
    rw [div_mul_eq_mul_div, eq_div_iff ha']
    ring
  · dsimp only [projDoubleNat, UntwPoint.val_add, untwAdd]
    rw [hZ3_eq, ZMod.natCast_mod, Nat.cast_mul, hE_eq, nat_sub_mod_cast _ _ hCD_le]
    push_cast [ZMod.natCast_mod, ZMod.natCast_self]
    rw [hX, hY]
    have hs' : (1 - d448F * x * x * y * y) ≠ 0 := hsub
    rw [div_mul_eq_mul_div, eq_div_iff hs']
    ring

theorem projAddNat_spec {P Q : Nat × Nat × Nat} {A B : UntwPoint d448F}
    (hA : ProjRep P A) (hB : ProjRep Q B) : ProjRep (projAddNat P Q) (A + B) := by
  obtain ⟨X1, Y1, Z1⟩ := P
  obtain ⟨X2, Y2, Z2⟩ := Q
  obtain ⟨hZ1, hX1, hY1⟩ := hA
  obtain ⟨hZ2, hX2, hY2⟩ := hB
  dsimp only at hZ1 hX1 hY1 hZ2 hX2 hY2
  set x1 := A.1.1; set y1 := A.1.2
  set x2 := B.1.1; set y2 := B.1.2
  have hadd := untw_one_add_ne_zero A.2 B.2
  have hsub := untw_one_sub_ne_zero A.2 B.2
  have hp_pos : 0 < p448 := by unfold p448; decide
  have h39081 : (39081 : ZMod p448) = -d448F := by rw [d448F_eq]; norm_num
  have hF_eq : ((((Z1 * Z2 % p448) ^ 2 % p448 + 39081 * (X1 * X2 % p448) % p448 * (Y1 * Y2 % p448) % p448) % p448 : Nat) : ZMod p448) =
      (1 - d448F * x1 * x2 * y1 * y2) * ((Z1 : ZMod p448) * (Z2 : ZMod p448)) ^ 2 := by
    push_cast [ZMod.natCast_mod]; rw [h39081, hX1, hY1, hX2, hY2]; ring
  have hG_le : 39081 * (X1 * X2 % p448) % p448 * (Y1 * Y2 % p448) % p448 ≤
      (Z1 * Z2 % p448) ^ 2 % p448 + p448 := by
    have := Nat.mod_lt (39081 * (X1 * X2 % p448) % p448 * (Y1 * Y2 % p448)) hp_pos; omega
  have hG_eq : ((((Z1 * Z2 % p448) ^ 2 % p448 + p448 - 39081 * (X1 * X2 % p448) % p448 * (Y1 * Y2 % p448) % p448) % p448 : Nat) : ZMod p448) =
      (1 + d448F * x1 * x2 * y1 * y2) * ((Z1 : ZMod p448) * (Z2 : ZMod p448)) ^ 2 := by
    rw [nat_sub_mod_cast _ _ hG_le]
    push_cast [ZMod.natCast_mod, ZMod.natCast_self]
    rw [h39081, hX1, hY1, hX2, hY2]; ring
  have hZ12 : (Z1 : ZMod p448) * (Z2 : ZMod p448) ≠ 0 := mul_ne_zero hZ1 hZ2
  have hZ3_eq : ((((Z1 * Z2 % p448) ^ 2 % p448 + 39081 * (X1 * X2 % p448) % p448 * (Y1 * Y2 % p448) % p448) % p448 *
      (((Z1 * Z2 % p448) ^ 2 % p448 + p448 - 39081 * (X1 * X2 % p448) % p448 * (Y1 * Y2 % p448) % p448) % p448) % p448 : Nat) : ZMod p448) =
      (1 - d448F * x1 * x2 * y1 * y2) * ((Z1 : ZMod p448) * (Z2 : ZMod p448)) ^ 2 *
      ((1 + d448F * x1 * x2 * y1 * y2) * ((Z1 : ZMod p448) * (Z2 : ZMod p448)) ^ 2) := by
    rw [ZMod.natCast_mod, Nat.cast_mul, hF_eq, hG_eq]
  have hZ3_ne : ((((Z1 * Z2 % p448) ^ 2 % p448 + 39081 * (X1 * X2 % p448) % p448 * (Y1 * Y2 % p448) % p448) % p448 *
      (((Z1 * Z2 % p448) ^ 2 % p448 + p448 - 39081 * (X1 * X2 % p448) % p448 * (Y1 * Y2 % p448) % p448) % p448) % p448 : Nat) : ZMod p448) ≠ 0 := by
    rw [hZ3_eq]
    exact mul_ne_zero (mul_ne_zero hsub (pow_ne_zero 2 hZ12)) (mul_ne_zero hadd (pow_ne_zero 2 hZ12))
  have hH_le1 : X1 * X2 % p448 ≤ (X1 + Y1) * (X2 + Y2) % p448 + 2 * p448 := by
    have := Nat.mod_lt (X1 * X2) hp_pos; omega
  have hH_le2 : Y1 * Y2 % p448 ≤ (X1 + Y1) * (X2 + Y2) % p448 + 2 * p448 - X1 * X2 % p448 := by
    have h1 := Nat.mod_lt (X1 * X2) hp_pos
    have h2 := Nat.mod_lt (Y1 * Y2) hp_pos; omega
  have hDC_le : X1 * X2 % p448 ≤ Y1 * Y2 % p448 + p448 := by
    have := Nat.mod_lt (X1 * X2) hp_pos; omega
  have hH_eq : ((((X1 + Y1) * (X2 + Y2) % p448 + 2 * p448 - X1 * X2 % p448 - Y1 * Y2 % p448) % p448 : Nat) : ZMod p448) =
      (x1 * y2 + y1 * x2) * ((Z1 : ZMod p448) * (Z2 : ZMod p448)) := by
    rw [nat_sub_mod_cast _ _ hH_le2, Nat.cast_sub hH_le1]
    push_cast [ZMod.natCast_mod, ZMod.natCast_self]
    rw [hX1, hY1, hX2, hY2]; ring
  have hDC_eq : (((Y1 * Y2 % p448 + p448 - X1 * X2 % p448) % p448 : Nat) : ZMod p448) =
      (y1 * y2 - x1 * x2) * ((Z1 : ZMod p448) * (Z2 : ZMod p448)) := by
    rw [nat_sub_mod_cast _ _ hDC_le]
    push_cast [ZMod.natCast_mod, ZMod.natCast_self]
    rw [hX1, hY1, hX2, hY2]; ring
  refine ⟨hZ3_ne, ?_, ?_⟩
  · dsimp only [projAddNat, UntwPoint.val_add, untwAdd]
    rw [hZ3_eq, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, hF_eq, hH_eq]
    push_cast [ZMod.natCast_mod]
    have ha' : (1 + d448F * x1 * x2 * y1 * y2) ≠ 0 := hadd
    rw [div_mul_eq_mul_div, eq_div_iff ha']
    ring
  · dsimp only [projAddNat, UntwPoint.val_add, untwAdd]
    rw [hZ3_eq, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul, hG_eq, hDC_eq]
    push_cast [ZMod.natCast_mod]
    have hs' : (1 - d448F * x1 * x2 * y1 * y2) ≠ 0 := hsub
    rw [div_mul_eq_mul_div, eq_div_iff hs']
    ring

/-- Evaluate `x` before calling `f x`, preventing exponential call-by-name re-evaluation in the kernel. -/
def force448 {α : Type} (x : Nat) (f : Nat → α) : α :=
  match x with
  | 0 => f 0
  | n + 1 => f (n + 1)

theorem force448_eq {α : Type} (x : Nat) (f : Nat → α) : force448 x f = f x := by
  cases x <;> rfl

/-- Projective binary scalar multiplication in `Nat` mod `p448`, strict at each step. -/
def projMulNat (P : Nat × Nat × Nat) : Nat → Nat → Nat × Nat × Nat
  | 0, _ => (0, 1, 1)
  | fuel + 1, k =>
    if k = 0 then (0, 1, 1)
    else
      let Q := projMulNat P fuel (k / 2)
      force448 Q.1 fun qx => force448 Q.2.1 fun qy => force448 Q.2.2 fun qz =>
        let D := projDoubleNat (qx, qy, qz)
        force448 D.1 fun dx => force448 D.2.1 fun dy => force448 D.2.2 fun dz =>
          if k % 2 = 0 then (dx, dy, dz)
          else
            let S := projAddNat (dx, dy, dz) P
            force448 S.1 fun sx => force448 S.2.1 fun sy => force448 S.2.2 fun sz =>
              (sx, sy, sz)

private theorem triple_eta (t : Nat × Nat × Nat) : (t.1, t.2.1, t.2.2) = t := rfl

theorem projMulNat_spec {P : Nat × Nat × Nat} {Q : UntwPoint d448F} (hP : ProjRep P Q) :
    ∀ fuel k, k < 2 ^ fuel → ProjRep (projMulNat P fuel k) (k • Q)
  | 0, k, hk => by
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [projMulNat, zero_smul, ProjRep, UntwPoint.val_zero]
    exact ⟨one_ne_zero, by simp, by simp⟩
  | fuel + 1, k, hk => by
    unfold projMulNat
    simp only [force448_eq, triple_eta]
    split_ifs with h0 h2
    · subst h0
      simp only [zero_smul, ProjRep, UntwPoint.val_zero]
      exact ⟨one_ne_zero, by simp, by simp⟩
    · have ih := projMulNat_spec hP fuel (k / 2) (by rw [pow_succ'] at hk; omega)
      have hD := projDoubleNat_spec ih
      have hk_eq : k • Q = (k / 2) • Q + (k / 2) • Q := by rw [← add_nsmul]; congr 1; omega
      rw [hk_eq]
      exact hD
    · have ih := projMulNat_spec hP fuel (k / 2) (by rw [pow_succ'] at hk; omega)
      have hD := projDoubleNat_spec ih
      have hA := projAddNat_spec hD hP
      have hk_eq : k • Q = (k / 2) • Q + (k / 2) • Q + Q := by
        rw [← add_nsmul, ← succ_nsmul]; congr 1; omega
      rw [hk_eq]
      exact hA

private def B448Proj : Nat × Nat × Nat :=
  (ed448B.1.toNat, ed448B.2.toNat, 1)

private theorem B448Proj_rep : ProjRep B448Proj B448 := by
  refine ⟨one_ne_zero, ?_, ?_⟩ <;>
  · simp [B448Proj, B448, toUntwPoint, ed448B]

/-- Kernel-checked proof that `[n448]B = 0`. -/
theorem n448_smul_B448 : n448 • B448 = 0 := by
  have hlt : n448 < 2 ^ 446 := by unfold n448; decide
  have hrep := projMulNat_spec B448Proj_rep 446 n448 hlt
  have hcheck :
      let R := projMulNat B448Proj 446 n448
      R.1 = 0 ∧ R.2.1 = R.2.2 := by
    decide +kernel
  obtain ⟨hZ, hX, hY⟩ := hrep
  apply UntwPoint.ext
  rw [UntwPoint.val_zero, Prod.ext_iff]
  constructor
  · rw [hcheck.1, Nat.cast_zero] at hX
    exact (mul_eq_zero.mp hX.symm).resolve_right hZ
  · rw [hcheck.2] at hY
    exact mul_right_cancel₀ hZ (by simpa using hY.symm)

theorem B448_ne_zero : B448 ≠ 0 := by
  intro h
  have hx := congrArg (fun P : UntwPoint d448F => P.1.1.val) h
  have hval : ((ed448B.1.toNat : ZMod p448).val) = 0 := by
    simpa [B448, toUntwPoint, ed448B] using hx
  rw [ZMod.val_natCast] at hval
  revert hval
  unfold ed448B p448; decide

theorem orderOf_B448 : addOrderOf B448 = n448 :=
  addOrderOf_eq_prime n448_smul_B448 B448_ne_zero

/-! ## Exact 4-torsion and group order `4 * n448` -/

/-- The point `(1, 0)` of order 4 on untwisted Edwards448. -/
def T4 : UntwPoint d448F := ⟨(1, 0), by simp [UntwOnCurve]⟩

theorem two_smul_T4 : 2 • T4 = ⟨(0, -1), by simp [UntwOnCurve]⟩ := by
  apply UntwPoint.ext
  rw [two_nsmul, UntwPoint.val_add]
  simp [T4, untwAdd]

theorem four_smul_T4 : 4 • T4 = 0 := by
  apply UntwPoint.ext
  rw [show (4 : Nat) = 2 + 2 by rfl, add_nsmul, two_smul_T4, UntwPoint.val_add]
  simp [untwAdd]

theorem orderOf_T4 : addOrderOf T4 = 4 := by
  have hdvd : addOrderOf T4 ∣ 4 := addOrderOf_dvd_of_nsmul_eq_zero four_smul_T4
  have h1 : addOrderOf T4 ≠ 1 := by
    intro h
    have h0 : (1 : Nat) • T4 = 0 := by rw [← h]; exact addOrderOf_nsmul_eq_zero T4
    rw [one_nsmul] at h0
    have := congrArg (fun P : UntwPoint d448F => P.1.1) h0
    simp [T4] at this
  have h2 : addOrderOf T4 ≠ 2 := by
    intro h
    have h0 : 2 • T4 = 0 := by rw [← h]; exact addOrderOf_nsmul_eq_zero T4
    rw [two_smul_T4] at h0
    have hy := congrArg (fun P : UntwPoint d448F => P.1.2) h0
    simp only [UntwPoint.val_zero] at hy
    exact two_ne_zero_448 (by linear_combination -hy)
  have hle : addOrderOf T4 ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  have hne0 : addOrderOf T4 ≠ 0 := by
    intro h0; rw [h0] at hdvd; exact absurd (zero_dvd_iff.mp hdvd) (by decide)
  interval_cases h : addOrderOf T4 <;> simp_all

/-- For every point `(x, y)` on untwisted Ed448, `y² - x² ≠ 0` (since `1 - d = 39082` is non-square). -/
theorem untw_ysq_sub_xsq_ne_zero (P : UntwPoint d448F) : P.1.2 ^ 2 - P.1.1 ^ 2 ≠ 0 := by
  intro h
  have hP := P.2
  simp only [UntwOnCurve] at hP
  have hsq : (d448F * P.1.1 ^ 2 - 1) ^ 2 = 1 - d448F := by
    linear_combination -d448F * hP + (d448F - d448F ^ 2 * P.1.1 ^ 2) * h
  exact one_sub_d448F_not_square ⟨d448F * P.1.1 ^ 2 - 1, by linear_combination -hsq⟩

/-- For every point `(x, y)` on untwisted Ed448, `2 - (x² + y²) ≠ 0` (since `d` is non-square). -/
theorem untw_two_sub_sum_sq_ne_zero (P : UntwPoint d448F) :
    2 - (P.1.1 ^ 2 + P.1.2 ^ 2) ≠ 0 := by
  intro h
  have hP := P.2
  simp only [UntwOnCurve] at hP
  have hd : d448F * (P.1.1 * P.1.2) ^ 2 = 1 := by linear_combination -hP - h
  exact d448F_not_square ⟨(P.1.1 * P.1.2)⁻¹, by
    rw [← sq, inv_pow]
    exact eq_inv_of_mul_eq_one_left hd⟩

private lemma mul_two_eq_zero {a b : ZMod p448} (h : 2 * a * b = 0) : a = 0 ∨ b = 0 := by
  rcases mul_eq_zero.mp h with h2a | hb
  · exact Or.inl ((mul_eq_zero.mp h2a).resolve_left two_ne_zero_448)
  · exact Or.inr hb

/-- Exact characterization of doubling to `0`: `2 • P = 0 ↔ P.1.1 = 0`. -/
theorem two_smul_eq_zero_iff (P : UntwPoint d448F) : 2 • P = 0 ↔ P.1.1 = 0 := by
  constructor
  · intro h
    have hx := congrArg (fun Q : UntwPoint d448F => Q.1.1) h
    have hy := congrArg (fun Q : UntwPoint d448F => Q.1.2) h
    rw [two_nsmul, UntwPoint.val_add, UntwPoint.val_zero] at hx hy
    simp only [untwAdd] at hx hy
    have hden := untw_one_add_ne_zero P.2 P.2
    have hden2 := untw_one_sub_ne_zero P.2 P.2
    have h2xy : 2 * P.1.1 * P.1.2 = 0 := by
      have := (div_eq_zero_iff.mp hx).resolve_right hden
      linear_combination this
    rcases mul_two_eq_zero h2xy with hx0 | hy0
    · exact hx0
    · have hP := P.2; simp only [UntwOnCurve, hy0] at hP
      have h1 : P.1.2 * P.1.2 - P.1.1 * P.1.1 = 1 - d448F * P.1.1 * P.1.1 * P.1.2 * P.1.2 :=
        (div_eq_one_iff_eq hden2).mp hy
      simp only [hy0, mul_zero, zero_sub, sub_zero] at h1
      exact absurd (by linear_combination -hP - h1 : (2 : ZMod p448) = 0) two_ne_zero_448
  · intro hx0
    apply UntwPoint.ext
    rw [two_nsmul, UntwPoint.val_add, UntwPoint.val_zero]
    have hP := P.2; simp only [UntwOnCurve, hx0] at hP
    simp only [untwAdd, hx0, mul_zero, zero_mul, add_zero, sub_zero, div_one,
      Prod.mk.injEq, true_and]
    linear_combination hP

/-- Exact characterization of `2 • P = (0, -1)`: holds iff `P.1.2 = 0`. -/
theorem two_smul_eq_neg_one_iff (P : UntwPoint d448F) :
    (2 • P).1 = (0, -1) ↔ P.1.2 = 0 := by
  constructor
  · intro h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    rw [two_nsmul, UntwPoint.val_add] at hx hy
    simp only [untwAdd] at hx hy
    have hden := untw_one_add_ne_zero P.2 P.2
    have hden2 := untw_one_sub_ne_zero P.2 P.2
    have h2xy : 2 * P.1.1 * P.1.2 = 0 := by
      have := (div_eq_zero_iff.mp hx).resolve_right hden
      linear_combination this
    rcases mul_two_eq_zero h2xy with hx0 | hy0
    · have hP := P.2; simp only [UntwOnCurve, hx0] at hP
      have h1 : P.1.2 * P.1.2 - P.1.1 * P.1.1 = -1 * (1 - d448F * P.1.1 * P.1.1 * P.1.2 * P.1.2) :=
        (div_eq_iff hden2).mp hy
      simp only [hx0, mul_zero, zero_mul, sub_zero] at h1
      exact absurd (by linear_combination h1 - hP : (2 : ZMod p448) = 0) two_ne_zero_448
    · exact hy0
  · intro hy0
    rw [two_nsmul, UntwPoint.val_add]
    have hP := P.2; simp only [UntwOnCurve, hy0] at hP
    simp only [untwAdd, hy0, mul_zero, zero_mul, add_zero, sub_zero, div_one,
      Prod.mk.injEq, true_and]
    linear_combination -hP

/-- Exact characterization of 4-torsion: `4 • P = 0 ↔ P.1.1 = 0 ∨ P.1.2 = 0`. -/
theorem four_smul_eq_zero_iff (P : UntwPoint d448F) :
    4 • P = 0 ↔ P.1.1 = 0 ∨ P.1.2 = 0 := by
  rw [show (4 : Nat) = 2 * 2 by rfl, mul_nsmul, two_smul_eq_zero_iff]
  have hden := untw_one_add_ne_zero P.2 P.2
  rw [two_nsmul, UntwPoint.val_add]
  simp only [untwAdd]
  rw [div_eq_zero_iff]
  constructor
  · intro h
    have h2xy : 2 * P.1.1 * P.1.2 = 0 := by
      linear_combination h.resolve_right hden
    exact mul_two_eq_zero h2xy
  · rintro (hx | hy)
    · left; simp [hx]
    · left; simp [hy]

/-- No point on untwisted Ed448 has exact order 8: `8 • P = 0 → 4 • P = 0`. -/
theorem four_smul_eq_zero_of_eight_smul (P : UntwPoint d448F) (h : 8 • P = 0) :
    4 • P = 0 := by
  have h42 : 4 • (2 • P) = 0 := by
    rw [← mul_nsmul]; exact h
  rw [four_smul_eq_zero_iff] at h42
  rcases h42 with hx | hy
  · have : 4 • P = 2 • (2 • P) := by rw [← mul_nsmul]
    rw [this]
    exact (two_smul_eq_zero_iff (2 • P)).mpr hx
  · exfalso
    rw [two_nsmul, UntwPoint.val_add] at hy
    simp only [untwAdd] at hy
    have hden := untw_one_sub_ne_zero P.2 P.2
    have h0 := (div_eq_zero_iff.mp hy).resolve_right hden
    exact untw_ysq_sub_xsq_ne_zero P (by linear_combination h0)

noncomputable instance : Fintype (UntwPoint d448F) := Fintype.ofFinite _

/-- The group `UntwPoint d448F` has cardinality at most `2 * p448`. -/
theorem card_untwPoint_le : Fintype.card (UntwPoint d448F) ≤ 2 * p448 := by
  let f : UntwPoint d448F → ZMod p448 × Bool := fun P =>
    (P.1.2, decide (P.1.1.val ≤ (p448 - 1) / 2))
  have hf : Function.Injective f := by
    intro P Q h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨hy, hb⟩ := h
    have hP := P.2; have hQ := Q.2
    simp only [UntwOnCurve] at hP hQ
    have hden : 1 - d448F * P.1.2 ^ 2 ≠ 0 := by
      intro hd
      have h1 : P.1.2 ^ 2 = 1 := by linear_combination hP - P.1.1 ^ 2 * hd
      have : d448F = 1 := by linear_combination -hd - d448F * h1
      exact d448F_not_square ⟨1, by simpa using this⟩
    have hxsq : P.1.1 ^ 2 = Q.1.1 ^ 2 := by
      have hy2 : P.1.2 ^ 2 = Q.1.2 ^ 2 := by rw [hy]
      apply mul_right_cancel₀ hden
      linear_combination hP - hQ - (1 - d448F * Q.1.1 ^ 2) * hy2
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxsq with hx | hx
    · exact UntwPoint.ext (Prod.ext hx hy)
    · apply UntwPoint.ext (Prod.ext ?_ hy)
      by_cases h0 : Q.1.1 = 0
      · rw [h0, neg_zero] at hx; rw [hx, h0]
      · exfalso
        have hQv : 0 < Q.1.1.val := Nat.pos_of_ne_zero (fun hv => h0 ((ZMod.val_eq_zero _).mp hv))
        have hQlt : Q.1.1.val < p448 := ZMod.val_lt Q.1.1
        have hPv : P.1.1.val = p448 - Q.1.1.val := by
          rw [hx, ZMod.neg_val, ite_eq_right (fun h => absurd h h0)]
        have hp_odd : p448 % 2 = 1 := by decide +kernel
        rw [hPv] at hb
        have hflip : ∀ m q : Nat, m % 2 = 1 → 0 < q → q < m →
            decide (m - q ≤ (m - 1) / 2) = !decide (q ≤ (m - 1) / 2) := by
          intro m q hm hq0 hqm
          by_cases hc : q ≤ (m - 1) / 2 <;> simp [hc] <;> omega
        rw [hflip p448 Q.1.1.val hp_odd hQv hQlt] at hb
        generalize decide (Q.1.1.val ≤ (p448 - 1) / 2) = b at hb
        cases b <;> exact Bool.noConfusion hb
  calc Fintype.card (UntwPoint d448F)
      ≤ Fintype.card (ZMod p448 × Bool) := Fintype.card_le_of_injective f hf
    _ = 2 * p448 := by rw [Fintype.card_prod, ZMod.card, Fintype.card_bool, Nat.mul_comm]

/-- Every point on untwisted Edwards448 satisfies `(4 * n448) • P = 0`. -/
theorem four_n448_smul (P : UntwPoint d448F) : (4 * n448) • P = 0 := by
  have hB : n448 ∣ Fintype.card (UntwPoint d448F) := by
    rw [← orderOf_B448]; exact addOrderOf_dvd_card
  have hT : 4 ∣ Fintype.card (UntwPoint d448F) := by
    rw [← orderOf_T4]; exact addOrderOf_dvd_card
  have hcop : Nat.Coprime 4 n448 := by decide +kernel
  have h4n : 4 * n448 ∣ Fintype.card (UntwPoint d448F) := hcop.mul_dvd_of_dvd_of_dvd hT hB
  obtain ⟨k, hk⟩ := h4n
  have hpos : 0 < Fintype.card (UntwPoint d448F) := Fintype.card_pos_iff.mpr ⟨0⟩
  have hle : Fintype.card (UntwPoint d448F) ≤ 2 * p448 := card_untwPoint_le
  have hk_lt : k < 3 := by
    by_contra hc
    have h3 : 3 * (4 * n448) ≤ Fintype.card (UntwPoint d448F) := by
      rw [hk, Nat.mul_comm (4 * n448) k]
      exact Nat.mul_le_mul_right (4 * n448) (Nat.le_of_not_lt hc)
    have hgt : 2 * p448 < 3 * (4 * n448) := by decide +kernel
    exact absurd (lt_of_lt_of_le hgt h3) (not_lt_of_ge hle)
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp at hk
    · exact h
  have hcard : Fintype.card (UntwPoint d448F) • P = 0 := card_nsmul_eq_zero
  rw [hk] at hcard
  interval_cases k
  · simpa using hcard
  · have h8 : 8 • (n448 • P) = 0 := by
      rw [← mul_nsmul, show n448 * 8 = 4 * n448 * 2 by ring]; exact hcard
    have h4 := four_smul_eq_zero_of_eight_smul (n448 • P) h8
    rwa [← mul_nsmul, Nat.mul_comm] at h4

theorem n448_smul_four (P : UntwPoint d448F) : n448 • (4 • P) = 0 := by
  rw [← mul_nsmul, Nat.mul_comm]; exact four_n448_smul P

/-! ## The 4-isogeny `ψ : E_untw → E_tw` and its dual `φ : E_tw → E_untw` -/

/-- The 4-isogenous twisted Edwards curve `-x² + y² = 1 + d' x² y²` (`d' = -39082`). -/
def TwOnCurve (P : ZMod p448 × ZMod p448) : Prop :=
  -P.1 ^ 2 + P.2 ^ 2 = 1 + dTw448F * P.1 ^ 2 * P.2 ^ 2

/-- Twisted Edwards addition (`a' = -1, d' = -39082`). -/
def twAdd (P Q : ZMod p448 × ZMod p448) : ZMod p448 × ZMod p448 :=
  ((P.1 * Q.2 + P.2 * Q.1) / (1 + dTw448F * P.1 * Q.1 * P.2 * Q.2),
   (P.2 * Q.2 + P.1 * Q.1) / (1 - dTw448F * P.1 * Q.1 * P.2 * Q.2))

/-- The 4-isogeny `ψ : E_untw → E_tw`:
`ψ(x, y) = (2xy / (y² - x²), (x² + y²) / (2 - (x² + y²)))`. -/
def psi448 (P : UntwPoint d448F) : ZMod p448 × ZMod p448 :=
  (2 * P.1.1 * P.1.2 / (P.1.2 ^ 2 - P.1.1 ^ 2),
   (P.1.1 ^ 2 + P.1.2 ^ 2) / (2 - (P.1.1 ^ 2 + P.1.2 ^ 2)))

/-- The dual 4-isogeny `φ : E_tw → E_untw`:
`φ(x, y) = (2xy / (y² + x²), (y² - x²) / (2 - (y² - x²)))`. -/
def phi448 (P : ZMod p448 × ZMod p448) : ZMod p448 × ZMod p448 :=
  (2 * P.1 * P.2 / (P.2 ^ 2 + P.1 ^ 2),
   (P.2 ^ 2 - P.1 ^ 2) / (2 - (P.2 ^ 2 - P.1 ^ 2)))

private theorem tw_onCurve_div {a b c e : ZMod p448} (hb : b ≠ 0) (he : e ≠ 0)
    (h : -a ^ 2 * e ^ 2 + c ^ 2 * b ^ 2 = b ^ 2 * e ^ 2 + dTw448F * a ^ 2 * c ^ 2) :
    TwOnCurve (a / b, c / e) := by
  simp only [TwOnCurve]
  field_simp
  linear_combination h

theorem psi448_on_twisted (P : UntwPoint d448F) : TwOnCurve (psi448 P) := by
  have hP := P.2
  simp only [UntwOnCurve] at hP
  refine tw_onCurve_div (untw_ysq_sub_xsq_ne_zero P) (untw_two_sub_sum_sq_ne_zero P) ?_
  rw [dTw448F_eq_sub_one]
  linear_combination 4 * (P.1.1 ^ 2 + P.1.2 ^ 2) ^ 2 * hP

theorem psi448_zero : psi448 0 = (0, 1) := by
  simp [psi448]; norm_num

theorem psi448_neg (P : UntwPoint d448F) : psi448 (-P) = (-(psi448 P).1, (psi448 P).2) := by
  simp only [psi448, UntwPoint.val_neg]
  ext <;> ring

theorem psi448_eq_zero_iff (P : UntwPoint d448F) : psi448 P = (0, 1) ↔ 4 • P = 0 := by
  rw [four_smul_eq_zero_iff]
  have hf := untw_ysq_sub_xsq_ne_zero P
  have hg := untw_two_sub_sum_sq_ne_zero P
  have hP := P.2; simp only [UntwOnCurve] at hP
  simp only [psi448, Prod.mk.injEq]
  constructor
  · rintro ⟨hx, -⟩
    have h2xy : 2 * P.1.1 * P.1.2 = 0 := (div_eq_zero_iff.mp hx).resolve_right hf
    exact mul_two_eq_zero h2xy
  · rintro (hx | hy)
    · have hy2 : P.1.2 ^ 2 = 1 := by simp only [hx] at hP; linear_combination hP
      constructor
      · simp [hx]
      · rw [div_eq_one_iff_eq hg]; simp [hx, hy2]; ring
    · have hx2 : P.1.1 ^ 2 = 1 := by simp only [hy] at hP; linear_combination hP
      constructor
      · simp [hy]
      · rw [div_eq_one_iff_eq hg]; simp [hy, hx2]; ring

/-- For every `P` on untwisted Ed448, `1 + (psi448 P).1^2` is a square. -/
theorem psi448_one_add_xsq_isSquare (P : UntwPoint d448F) :
    IsSquare (1 + (psi448 P).1 ^ 2) := by
  have hf := untw_ysq_sub_xsq_ne_zero P
  refine ⟨(P.1.1 ^ 2 + P.1.2 ^ 2) / (P.1.2 ^ 2 - P.1.1 ^ 2), ?_⟩
  simp only [psi448]
  field_simp
  ring

/-- For every `P` on untwisted Ed448, `(psi448 P).2^2 - 1 = d * (2xy / g)^2`. -/
theorem psi448_ysq_sub_one_eq (P : UntwPoint d448F) :
    (psi448 P).2 ^ 2 - 1 = d448F * (2 * P.1.1 * P.1.2 / (2 - (P.1.1 ^ 2 + P.1.2 ^ 2))) ^ 2 := by
  have hg := untw_two_sub_sum_sq_ne_zero P
  have hP := P.2; simp only [UntwOnCurve] at hP
  simp only [psi448]
  field_simp
  linear_combination 4 * hP

/-- Twisted Edwards addition is complete on `Im(psi448)`: `(d' x₁ x₂ y₁ y₂)² ≠ 1`. -/
theorem psi448_twAdd_sq_ne_one (P Q : UntwPoint d448F) :
    (dTw448F * (psi448 P).1 * (psi448 Q).1 * (psi448 P).2 * (psi448 Q).2) ^ 2 ≠ 1 := by
  intro ht
  set x1 := (psi448 P).1; set y1 := (psi448 P).2
  set x2 := (psi448 Q).1; set y2 := (psi448 Q).2
  have h1 : -x1 ^ 2 + y1 ^ 2 = 1 + dTw448F * x1 ^ 2 * y1 ^ 2 := psi448_on_twisted P
  have h2 : -x2 ^ 2 + y2 ^ 2 = 1 + dTw448F * x2 ^ 2 * y2 ^ 2 := psi448_on_twisted Q
  have hne : dTw448F * x1 * x2 * y1 * y2 ≠ 0 := by intro h0; rw [h0] at ht; simp at ht
  have hx1 : x1 ≠ 0 := by rintro h0; simp [h0] at hne
  have hx2 : x2 ≠ 0 := by rintro h0; simp [h0] at hne
  have hy1 : y1 ≠ 0 := by rintro h0; simp [h0] at hne
  have hy2 : y2 ≠ 0 := by rintro h0; simp [h0] at hne
  have hdtw : dTw448F ≠ 0 := by rintro h0; simp [h0] at hne
  have hfac : (dTw448F * x1 ^ 2 * y2 ^ 2 - 1) * (dTw448F * y1 ^ 2 * y2 ^ 2 + 1) = 0 := by
    linear_combination -dTw448F * y2 ^ 2 * h1 + dTw448F ^ 2 * x1 ^ 2 * y1 ^ 2 * y2 ^ 2 * h2 +
      (1 + dTw448F * y2 ^ 2) * ht
  rcases mul_eq_zero.mp hfac with hc1 | hc2
  · have hsq1 : IsSquare (y2 ^ 2 - 1) := by
      obtain ⟨r, hr⟩ := psi448_one_add_xsq_isSquare P
      obtain ⟨s, hs⟩ := dTw448F_is_square
      have hs0 : s ≠ 0 := by rintro rfl; simp at hs; exact hdtw hs
      refine ⟨r / (s * x1 * y1), ?_⟩
      have heq : y2 ^ 2 - 1 = (1 + x1 ^ 2) / (dTw448F * x1 ^ 2 * y1 ^ 2) := by
        rw [eq_div_iff (mul_ne_zero (mul_ne_zero hdtw (pow_ne_zero 2 hx1)) (pow_ne_zero 2 hy1))]
        linear_combination y1 ^ 2 * hc1 + h1
      rw [heq, hr, hs]
      field_simp
    have hy2_eq : y2 ^ 2 - 1 =
        d448F * (2 * Q.1.1 * Q.1.2 / (2 - (Q.1.1 ^ 2 + Q.1.2 ^ 2))) ^ 2 :=
      psi448_ysq_sub_one_eq Q
    have hq_ab : 2 * Q.1.1 * Q.1.2 ≠ 0 := by
      intro h0
      apply hx2
      simp only [x2, psi448, h0, zero_div]
    have hg := untw_two_sub_sum_sq_ne_zero Q
    set v := 2 * Q.1.1 * Q.1.2 / (2 - (Q.1.1 ^ 2 + Q.1.2 ^ 2))
    have hv_ne : v ≠ 0 := div_ne_zero hq_ab hg
    obtain ⟨w, hw⟩ := hsq1
    exact d448F_not_square ⟨w / v, by
      rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 hv_ne)]
      linear_combination -hy2_eq + hw⟩
  · obtain ⟨s, hs⟩ := dTw448F_is_square
    exact neg_one_not_square_448 ⟨s * y1 * y2, by
      linear_combination -hc2 + y1 ^ 2 * y2 ^ 2 * hs⟩

theorem psi448_twAdd_one_add_ne_zero (P Q : UntwPoint d448F) :
    1 + dTw448F * (psi448 P).1 * (psi448 Q).1 * (psi448 P).2 * (psi448 Q).2 ≠ 0 := fun h =>
  psi448_twAdd_sq_ne_one P Q (by
    linear_combination (dTw448F * (psi448 P).1 * (psi448 Q).1 * (psi448 P).2 * (psi448 Q).2 - 1) * h)

theorem psi448_twAdd_one_sub_ne_zero (P Q : UntwPoint d448F) :
    1 - dTw448F * (psi448 P).1 * (psi448 Q).1 * (psi448 P).2 * (psi448 Q).2 ≠ 0 := fun h =>
  psi448_twAdd_sq_ne_one P Q (by
    linear_combination (-1 - dTw448F * (psi448 P).1 * (psi448 Q).1 * (psi448 P).2 * (psi448 Q).2) * h)

private theorem psi448_add_x_clear {F : Type*} [Field F]
    {X Y A B u1 f1 e1 g1 u2 f2 e2 g2 k : F}
    (hA : A ≠ 0) (hB : B ≠ 0) (hf1 : f1 ≠ 0) (hg1 : g1 ≠ 0) (hf2 : f2 ≠ 0) (hg2 : g2 ≠ 0)
    (hL : (Y / B) ^ 2 - (X / A) ^ 2 ≠ 0)
    (hR : 1 + k * (u1 / f1) * (u2 / f2) * (e1 / g1) * (e2 / g2) ≠ 0)
    (h : 2 * X * Y * A * B * (f1 * f2 * g1 * g2 + k * u1 * u2 * e1 * e2) =
         (u1 * e2 * f2 * g1 + u2 * e1 * f1 * g2) * (Y ^ 2 * A ^ 2 - X ^ 2 * B ^ 2)) :
    2 * (X / A) * (Y / B) / ((Y / B) ^ 2 - (X / A) ^ 2) =
    (u1 / f1 * (e2 / g2) + e1 / g1 * (u2 / f2)) /
      (1 + k * (u1 / f1) * (u2 / f2) * (e1 / g1) * (e2 / g2)) := by
  rw [div_eq_div_iff hL hR]
  field_simp
  linear_combination h

private theorem psi448_add_y_clear {F : Type*} [Field F]
    {X Y A B u1 f1 e1 g1 u2 f2 e2 g2 k : F}
    (hA : A ≠ 0) (hB : B ≠ 0) (hf1 : f1 ≠ 0) (hg1 : g1 ≠ 0) (hf2 : f2 ≠ 0) (hg2 : g2 ≠ 0)
    (hL : 2 - ((X / A) ^ 2 + (Y / B) ^ 2) ≠ 0)
    (hR : 1 - k * (u1 / f1) * (u2 / f2) * (e1 / g1) * (e2 / g2) ≠ 0)
    (h : (X ^ 2 * B ^ 2 + Y ^ 2 * A ^ 2) * (f1 * f2 * g1 * g2 - k * u1 * u2 * e1 * e2) =
         (e1 * e2 * f1 * f2 + u1 * u2 * g1 * g2) *
           (2 * A ^ 2 * B ^ 2 - (X ^ 2 * B ^ 2 + Y ^ 2 * A ^ 2))) :
    ((X / A) ^ 2 + (Y / B) ^ 2) / (2 - ((X / A) ^ 2 + (Y / B) ^ 2)) =
    (e1 / g1 * (e2 / g2) + u1 / f1 * (u2 / f2)) /
      (1 - k * (u1 / f1) * (u2 / f2) * (e1 / g1) * (e2 / g2)) := by
  rw [div_eq_div_iff hL hR]
  field_simp
  linear_combination h

private theorem phi448_psi448_clear {F : Type*} [Field F]
    {u e f g : F} (he : e ≠ 0) (hf : f ≠ 0) (hg : g ≠ 0)
    (hpy : f ^ 2 + u ^ 2 = e ^ 2)
    (hL1 : (e / g) ^ 2 + (u / f) ^ 2 ≠ 0)
    (hR1 : (u / e) ^ 2 + (f / g) ^ 2 ≠ 0)
    (hL2 : 2 - ((e / g) ^ 2 - (u / f) ^ 2) ≠ 0)
    (hR2 : 2 - ((u / e) ^ 2 + (f / g) ^ 2) ≠ 0) :
    (2 * (u / f) * (e / g) / ((e / g) ^ 2 + (u / f) ^ 2) =
      2 * (u / e) * (f / g) / ((u / e) ^ 2 + (f / g) ^ 2)) ∧
    (((e / g) ^ 2 - (u / f) ^ 2) / (2 - ((e / g) ^ 2 - (u / f) ^ 2)) =
      ((f / g) ^ 2 - (u / e) ^ 2) / (2 - ((u / e) ^ 2 + (f / g) ^ 2))) := by
  constructor
  · rw [div_eq_div_iff hL1 hR1]; field_simp; ring
  · rw [div_eq_div_iff hL2 hR2]; field_simp
    linear_combination -(2 * g ^ 2 * (e ^ 2 * f ^ 2 - u ^ 2 * g ^ 2)) * hpy
private theorem psi448_add_x_core {R : Type*} [CommRing R]
    (e1 f1 u1 e2 f2 u2 t : R)
    (rt : t ^ 2 = (e1 - 1) * (e2 - 1))
    (ru1 : t * u1 = (e1 - 1) * u2)
    (ru2 : t * u2 = (e2 - 1) * u1)
    (rf1 : f1 ^ 2 = e1 ^ 2 - u1 ^ 2)
    (rf2 : f2 ^ 2 = e2 ^ 2 - u2 ^ 2) :
    ((u1 * f2 + f1 * u2) * (1 - t ^ 2)) *
      (f1 * f2 * (2 - e1) * (2 - e2) + (4 * t - u1 * u2) * e1 * e2) =
    (u1 * e2 * f2 * (2 - e1) + u2 * e1 * f1 * (2 - e2)) *
      ((f1 * f2 - u1 * u2) * (1 + t ^ 2) + 2 * t * e1 * e2) := by
  linear_combination
    (2*u1^2*e2*f2*u2 - 4*f1*u1*f2^2 - 4*f1^2*f2*u2 + 2*f1^2*e2*f2*u2 - 4*e1*u1*e2*f2*t -
      4*e1*f1*e2*u2*t + 2*e1*f1*u1*u2^2 + 2*e1*f1*u1*f2^2) * rt +
    (4*e1^2*e2*f2 - 2*e1^2*e2^2*f2) * ru1 +
    (4*e1*f1*e2^2 - 2*e1^2*f1*e2^2) * ru2 +
    (4*e2*f2*u2 - 2*e2^2*f2*u2 - 4*e1*e2*f2*u2 + 2*e1*e2^2*f2*u2) * rf1 +
    (4*e1*f1*u1 - 4*e1*f1*u1*e2 - 2*e1^2*f1*u1 + 2*e1^2*f1*u1*e2) * rf2

private theorem psi448_add_y_core {R : Type*} [CommRing R]
    (e1 f1 u1 e2 f2 u2 t : R)
    (rt : t ^ 2 = (e1 - 1) * (e2 - 1))
    (ru1 : t * u1 = (e1 - 1) * u2)
    (ru2 : t * u2 = (e2 - 1) * u1)
    (rf1 : f1 ^ 2 = e1 ^ 2 - u1 ^ 2)
    (rf2 : f2 ^ 2 = e2 ^ 2 - u2 ^ 2) :
    (e1 * e2 * (1 + t ^ 2) + 2 * t * (f1 * f2 - u1 * u2)) *
      (f1 * f2 * (2 - e1) * (2 - e2) - (4 * t - u1 * u2) * e1 * e2) =
    (e1 * e2 * f1 * f2 + u1 * u2 * (2 - e1) * (2 - e2)) *
      (2 * (1 - t ^ 2) ^ 2 - (e1 * e2 * (1 + t ^ 2) + 2 * t * (f1 * f2 - u1 * u2))) := by
  linear_combination
    (16*u1*u2 - 8*u1*u2*t^2 - 8*u1*e2*u2 + 4*u1*e2*u2*t^2 - 8*e1*u1*u2 + 4*e1*u1*u2*t^2 +
      16*e1*u1*e2*u2 - 2*e1*u1*e2*u2*t^2 - 2*e1*u1*e2^2*u2 - 2*e1*f1*e2*f2 -
      2*e1*f1*e2*f2*t^2 - 4*e1^2*e2^2*t - 2*e1^2*u1*e2*u2 + 2*e1^2*u1*e2^2*u2) * rt +
    (-8*u2*t + 12*e2*u2*t - 4*e2^2*u2*t - 8*u1*e2^2 + 4*u1*e2^3 + 12*e1*u2*t - 18*e1*e2*u2*t +
      6*e1*e2^2*u2*t + 4*e1*u1*e2^2 - 4*e1*u1*e2^3 - 4*e1^2*u2*t + 6*e1^2*e2*u2*t -
      2*e1^2*e2^2*u2*t) * ru1 +
    (8*u2 - 12*e2*u2 + 4*e2^2*u2 - 20*e1*u2 + 30*e1*e2*u2 - 10*e1*e2^2*u2 + 8*e1^2*u2 -
      20*e1^2*e2*u2 + 8*e1^2*e2^2*u2 + 2*e1^3*e2*u2 - 2*e1^3*e2^2*u2) * ru2 +
    (8*f2^2*t - 4*e2*f2^2*t - 4*e1*f2^2*t + 4*e1*e2*f2^2*t) * rf1 +
    (-8*u1^2*t + 4*u1^2*e2*t + 4*e1*u1^2*t - 4*e1*u1^2*e2*t + 8*e1^2*t - 4*e1^2*e2*t -
      4*e1^3*t + 4*e1^3*e2*t) * rf2

/-- `ψ` is a group homomorphism from untwisted Ed448 to twisted Ed448: `ψ(P + Q) = ψ(P) +_tw ψ(Q)`. -/
theorem psi448_add (P Q : UntwPoint d448F) :
    psi448 (P + Q) = twAdd (psi448 P) (psi448 Q) := by
  obtain ⟨⟨x1, y1⟩, h1⟩ := P
  obtain ⟨⟨x2, y2⟩, h2⟩ := Q
  have ha := untw_one_add_ne_zero h1 h2
  have hs := untw_one_sub_ne_zero h1 h2
  have hf1 := untw_ysq_sub_xsq_ne_zero ⟨(x1, y1), h1⟩
  have hg1 := untw_two_sub_sum_sq_ne_zero ⟨(x1, y1), h1⟩
  have hf2 := untw_ysq_sub_xsq_ne_zero ⟨(x2, y2), h2⟩
  have hg2 := untw_two_sub_sum_sq_ne_zero ⟨(x2, y2), h2⟩
  have hf3 := untw_ysq_sub_xsq_ne_zero (⟨(x1, y1), h1⟩ + ⟨(x2, y2), h2⟩)
  have hg3 := untw_two_sub_sum_sq_ne_zero (⟨(x1, y1), h1⟩ + ⟨(x2, y2), h2⟩)
  have htp := psi448_twAdd_one_add_ne_zero ⟨(x1, y1), h1⟩ ⟨(x2, y2), h2⟩
  have htm := psi448_twAdd_one_sub_ne_zero ⟨(x1, y1), h1⟩ ⟨(x2, y2), h2⟩
  simp only [UntwOnCurve] at h1 h2
  set e1 := x1 ^ 2 + y1 ^ 2
  set f1 := y1 ^ 2 - x1 ^ 2
  set u1 := 2 * x1 * y1
  set e2 := x2 ^ 2 + y2 ^ 2
  set f2 := y2 ^ 2 - x2 ^ 2
  set u2 := 2 * x2 * y2
  set t := d448F * x1 * x2 * y1 * y2
  have rt : t ^ 2 = (e1 - 1) * (e2 - 1) := by
    linear_combination -d448F * x2 ^ 2 * y2 ^ 2 * h1 - (e1 - 1) * h2
  have ru1 : t * u1 = (e1 - 1) * u2 := by
    linear_combination -2 * x2 * y2 * h1
  have ru2 : t * u2 = (e2 - 1) * u1 := by
    linear_combination -2 * x1 * y1 * h2
  have rf1 : f1 ^ 2 = e1 ^ 2 - u1 ^ 2 := by simp only [e1, f1, u1]; ring
  have rf2 : f2 ^ 2 = e2 ^ 2 - u2 ^ 2 := by simp only [e2, f2, u2]; ring
  have h4t : 4 * t = d448F * u1 * u2 := by simp only [u1, u2, t]; ring
  have hXY2 : 2 * (x1 * y2 + y1 * x2) * (y1 * y2 - x1 * x2) = u1 * f2 + f1 * u2 := by
    simp only [f1, u1, f2, u2]; ring
  have hSum : (x1 * y2 + y1 * x2) ^ 2 + (y1 * y2 - x1 * x2) ^ 2 = e1 * e2 := by
    simp only [e1, e2]; ring
  have hDiff : (y1 * y2 - x1 * x2) ^ 2 - (x1 * y2 + y1 * x2) ^ 2 = f1 * f2 - u1 * u2 := by
    simp only [f1, u1, f2, u2]; ring
  have hDenX : (y1 * y2 - x1 * x2) ^ 2 * (1 + t) ^ 2 - (x1 * y2 + y1 * x2) ^ 2 * (1 - t) ^ 2 =
      (f1 * f2 - u1 * u2) * (1 + t ^ 2) + 2 * t * e1 * e2 := by
    linear_combination (1 + t ^ 2) * hDiff + 2 * t * hSum
  have hNumY : (x1 * y2 + y1 * x2) ^ 2 * (1 - t) ^ 2 + (y1 * y2 - x1 * x2) ^ 2 * (1 + t) ^ 2 =
      e1 * e2 * (1 + t ^ 2) + 2 * t * (f1 * f2 - u1 * u2) := by
    linear_combination (1 + t ^ 2) * hSum + 2 * t * hDiff
  have hx_core := psi448_add_x_core e1 f1 u1 e2 f2 u2 t rt ru1 ru2 rf1 rf2
  have hy_core := psi448_add_y_core e1 f1 u1 e2 f2 u2 t rt ru1 ru2 rf1 rf2
  simp only [psi448, twAdd, UntwPoint.val_add, untwAdd, Prod.mk.injEq] at hf3 hg3 htp htm ⊢
  rw [dTw448F_eq_sub_one] at htp htm ⊢
  change (2 * ((x1 * y2 + y1 * x2) / (1 + t)) * ((y1 * y2 - x1 * x2) / (1 - t)) /
      (((y1 * y2 - x1 * x2) / (1 - t)) ^ 2 - ((x1 * y2 + y1 * x2) / (1 + t)) ^ 2) =
      (u1 / f1 * (e2 / (2 - e2)) + e1 / (2 - e1) * (u2 / f2)) /
      (1 + (d448F - 1) * (u1 / f1) * (u2 / f2) * (e1 / (2 - e1)) * (e2 / (2 - e2)))) ∧
    ((((x1 * y2 + y1 * x2) / (1 + t)) ^ 2 + ((y1 * y2 - x1 * x2) / (1 - t)) ^ 2) /
      (2 - (((x1 * y2 + y1 * x2) / (1 + t)) ^ 2 + ((y1 * y2 - x1 * x2) / (1 - t)) ^ 2)) =
      (e1 / (2 - e1) * (e2 / (2 - e2)) + u1 / f1 * (u2 / f2)) /
      (1 - (d448F - 1) * (u1 / f1) * (u2 / f2) * (e1 / (2 - e1)) * (e2 / (2 - e2))))
  constructor
  · refine psi448_add_x_clear ha hs hf1 hg1 hf2 hg2 hf3 htp ?_
    have hL : 2 * (x1 * y2 + y1 * x2) * (y1 * y2 - x1 * x2) * (1 + t) * (1 - t) =
        (u1 * f2 + f1 * u2) * (1 - t ^ 2) := by
      rw [hXY2]; ring
    have hRden : f1 * f2 * (2 - e1) * (2 - e2) + (d448F - 1) * u1 * u2 * e1 * e2 =
        f1 * f2 * (2 - e1) * (2 - e2) + (4 * t - u1 * u2) * e1 * e2 := by
      linear_combination -(e1 * e2) * h4t
    rw [hL, hRden, hDenX]
    exact hx_core
  · refine psi448_add_y_clear ha hs hf1 hg1 hf2 hg2 hg3 htm ?_
    have hRden : f1 * f2 * (2 - e1) * (2 - e2) - (d448F - 1) * u1 * u2 * e1 * e2 =
        f1 * f2 * (2 - e1) * (2 - e2) - (4 * t - u1 * u2) * e1 * e2 := by
      linear_combination (e1 * e2) * h4t
    have hAB : 2 * (1 + t) ^ 2 * (1 - t) ^ 2 = 2 * (1 - t ^ 2) ^ 2 := by ring
    rw [hNumY, hRden, hAB]
    exact hy_core

/-- Dual 4-isogeny denominators never vanish on `TwOnCurve`. -/
theorem tw_ysq_add_xsq_ne_zero {P : ZMod p448 × ZMod p448} (hP : TwOnCurve P) :
    P.2 ^ 2 + P.1 ^ 2 ≠ 0 := by
  intro h
  by_cases hx : P.1 = 0
  · simp only [TwOnCurve, hx] at hP h
    exact one_ne_zero (by linear_combination -hP + h)
  · exact neg_one_not_square_448 ⟨P.2 / P.1, by field_simp; linear_combination -h⟩

theorem tw_two_sub_diff_sq_ne_zero {P : ZMod p448 × ZMod p448} (hP : TwOnCurve P) :
    2 - (P.2 ^ 2 - P.1 ^ 2) ≠ 0 := by
  intro h
  simp only [TwOnCurve] at hP
  have hdtw : dTw448F * (P.1 * P.2) ^ 2 = 1 := by linear_combination -hP - h
  have hsq : (P.2 ^ 2 + P.1 ^ 2) ^ 2 = 4 + 4 * (P.1 * P.2) ^ 2 := by
    linear_combination (P.2 ^ 2 - P.1 ^ 2 + 2) * (-h)
  obtain ⟨s, hs⟩ := dTw448F_is_square
  have hd_sq : (s * (P.2 ^ 2 + P.1 ^ 2)) ^ 2 = 4 * d448F := by
    linear_combination dTw448F * hsq - (P.2 ^ 2 + P.1 ^ 2) ^ 2 * hs + 4 * hdtw +
      4 * dTw448F_eq_sub_one
  exact d448F_not_square ⟨s * (P.2 ^ 2 + P.1 ^ 2) / 2, by
    have := two_ne_zero_448
    field_simp
    linear_combination -hd_sq⟩

/-- Doubling formula on untwisted Ed448 in terms of `e = x² + y²`, `f = y² - x²`, `g = 2 - e`. -/
private theorem untw_double_eq (P : UntwPoint d448F) :
    (2 • P).1 = (2 * P.1.1 * P.1.2 / (P.1.1 ^ 2 + P.1.2 ^ 2),
      (P.1.2 ^ 2 - P.1.1 ^ 2) / (2 - (P.1.1 ^ 2 + P.1.2 ^ 2))) := by
  have hP := P.2; simp only [UntwOnCurve] at hP
  rw [two_nsmul, UntwPoint.val_add]
  simp only [untwAdd, Prod.mk.injEq]
  have h1 : 1 + d448F * P.1.1 * P.1.1 * P.1.2 * P.1.2 = P.1.1 ^ 2 + P.1.2 ^ 2 := by
    linear_combination -hP
  have h2 : 1 - d448F * P.1.1 * P.1.1 * P.1.2 * P.1.2 = 2 - (P.1.1 ^ 2 + P.1.2 ^ 2) := by
    linear_combination hP
  rw [h1, h2]
  constructor <;> congr 1 <;> ring

/-- `φ(ψ(P)) = 4 • P` for every point `P` on untwisted Edwards448. -/
theorem phi448_psi448 (P : UntwPoint d448F) :
    phi448 (psi448 P) = (4 • P).1 := by
  rw [show (4 : Nat) = 2 * 2 by rfl, mul_nsmul, untw_double_eq (2 • P), untw_double_eq P]
  have hf := untw_ysq_sub_xsq_ne_zero P
  have hg := untw_two_sub_sum_sq_ne_zero P
  have he : P.1.1 ^ 2 + P.1.2 ^ 2 ≠ 0 := by
    have := untw_one_add_ne_zero P.2 P.2
    have hP := P.2; simp only [UntwOnCurve] at hP
    intro h0; exact this (by linear_combination -hP + h0)
  have htw := psi448_on_twisted P
  have hphi1 := tw_ysq_add_xsq_ne_zero htw
  have hphi2 := tw_two_sub_diff_sq_ne_zero htw
  have he2 : (2 • P).1.1 ^ 2 + (2 • P).1.2 ^ 2 ≠ 0 := by
    have := untw_one_add_ne_zero (2 • P).2 (2 • P).2
    have h2 := (2 • P).2; simp only [UntwOnCurve] at h2
    intro h0; exact this (by linear_combination -h2 + h0)
  have hg2 := untw_two_sub_sum_sq_ne_zero (2 • P)
  rw [untw_double_eq P] at he2 hg2
  simp only [phi448, psi448] at hphi1 hphi2 ⊢
  rw [Prod.mk.injEq]
  have hpy : (P.1.2 ^ 2 - P.1.1 ^ 2) ^ 2 + (2 * P.1.1 * P.1.2) ^ 2 = (P.1.1 ^ 2 + P.1.2 ^ 2) ^ 2 := by
    ring
  exact phi448_psi448_clear he hf hg hpy hphi1 he2 hphi2 hg2

/-! ## Half-GCD verification equivalence -/

/-- Exact equivalence between RFC 8032's cofactored Ed448 verification equation
`[4]([S]B) = [4](R + [k]A)` and the half-GCD twisted-curve check
`psi448(([±c1 * S mod n448]B) - [c0]A - [±c1]R) = (0, 1)`. -/
theorem half_gcd_verify_iff (A R : UntwPoint d448F) (S k c0 c1 : Nat) (c1_neg : Bool)
    (hc1_pos : 0 < c1) (hc1_lt : c1 < n448)
    (hrel : (c0 : Int) ≡ (if c1_neg then -(c1 : Int) else (c1 : Int)) * (k : Int) [ZMOD (n448 : Int)]) :
    4 • (S • B448) = 4 • (R + k • A) ↔
    let sc : Int := if c1_neg then -(c1 : Int) else (c1 : Int)
    let sb : Nat := (if c1_neg then (n448 - (c1 * S) % n448) % n448 else (c1 * S) % n448)
    psi448 (sb • B448 - c0 • A - sc • R) = (0, 1) := by
  dsimp only
  set sc : Int := if c1_neg then -(c1 : Int) else (c1 : Int)
  set sb : Nat := if c1_neg then (n448 - (c1 * S) % n448) % n448 else (c1 * S) % n448
  rw [psi448_eq_zero_iff]
  have hmod_four : ∀ (P : UntwPoint d448F) (a b : Int),
      a ≡ b [ZMOD (n448 : Int)] → a • (4 • P) = b • (4 • P) := by
    intro P a b hab
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hab.symm
    have hba : a = b + q * (n448 : Int) := by linarith
    rw [hba, add_zsmul, mul_zsmul, natCast_zsmul, n448_smul_four, zsmul_zero, add_zero]
  have hsb_congr : (sb : Int) ≡ sc * (S : Int) [ZMOD (n448 : Int)] := by
    cases c1_neg
    · simp only [sb, sc, Bool.false_eq_true, ↓reduceIte, Int.natCast_emod, Nat.cast_mul]
      exact Int.mod_modEq _ _
    · simp only [sb, sc, ↓reduceIte]
      have hlt : (c1 * S) % n448 < n448 := Nat.mod_lt _ (by decide +kernel)
      rw [Int.modEq_iff_dvd]
      by_cases hz : (c1 * S) % n448 = 0
      · simp only [hz, Nat.sub_zero, Nat.mod_self, Nat.cast_zero, sub_zero]
        have hd : n448 ∣ c1 * S := Nat.dvd_of_mod_eq_zero hz
        obtain ⟨q, hq⟩ := hd
        refine ⟨-(q : Int), ?_⟩
        have hq' : (c1 : Int) * (S : Int) = (n448 : Int) * (q : Int) := by exact_mod_cast hq
        linarith
      · rw [Nat.mod_eq_of_lt (by omega), Nat.cast_sub (by omega)]
        have hdiv : ((c1 * S % n448 : Nat) : Int) =
            (c1 : Int) * (S : Int) - (n448 : Int) * ((c1 * S / n448 : Nat) : Int) := by
          have hdm := Nat.div_add_mod (c1 * S) n448
          have hdm' : (n448 : Int) * ((c1 * S / n448 : Nat) : Int) + ((c1 * S % n448 : Nat) : Int) =
              (c1 : Int) * (S : Int) := by exact_mod_cast hdm
          linarith
        refine ⟨-(1 + ((c1 * S / n448 : Nat) : Int)), ?_⟩
        linarith
  have h4_eq : 4 • (sb • B448 - c0 • A - sc • R) =
      sc • (4 • (S • B448) - 4 • (R + k • A)) := by
    have hsmul_comm : ∀ (m : Int) (Q : UntwPoint d448F), 4 • (m • Q) = m • (4 • Q) := by
      intro m Q
      rw [← natCast_zsmul, ← mul_zsmul, mul_comm, mul_zsmul, natCast_zsmul]
    rw [smul_sub, smul_sub, ← natCast_zsmul B448 sb, ← natCast_zsmul A c0,
      hsmul_comm, hsmul_comm, hsmul_comm]
    rw [hmod_four B448 sb (sc * S) hsb_congr, hmod_four A c0 (sc * k) hrel]
    rw [smul_add, smul_sub, smul_add, mul_zsmul, mul_zsmul, natCast_zsmul, natCast_zsmul]
    rw [← smul_comm 4 S B448, ← smul_comm 4 k A]
    abel
  rw [h4_eq]
  set D := 4 • (S • B448) - 4 • (R + k • A)
  have hD_ord : n448 • D = 0 := by
    simp only [D, smul_sub, n448_smul_four, sub_self]
  constructor
  · intro h
    have : D = 0 := sub_eq_zero.mpr h
    rw [this, smul_zero]
  · intro h
    have hcop : Nat.Coprime c1 n448 :=
      (n448_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hc1_pos hc1_lt)).symm
    have hbez : Int.gcd sc (n448 : Int) = 1 := by
      rw [Int.gcd]
      have habs : sc.natAbs = c1 := by cases c1_neg <;> simp [sc]
      rw [habs, Int.natAbs_natCast]
      exact hcop
    have hgcd : IsCoprime sc (n448 : Int) := Int.isCoprime_iff_gcd_eq_one.mpr hbez
    obtain ⟨u, v, huv⟩ := hgcd
    have hD0 : D = 0 := by
      calc D = (1 : Int) • D := (one_zsmul D).symm
        _ = (u * sc + v * (n448 : Int)) • D := by rw [huv]
        _ = u • (sc • D) + v • (n448 • D) := by rw [add_zsmul, mul_zsmul, mul_zsmul, natCast_zsmul]
        _ = 0 := by rw [h, hD_ord, smul_zero, smul_zero, add_zero]
    exact sub_eq_zero.mp hD0

/-! ## Birational map from untwisted Ed448 to Montgomery Curve448 (`u = (y/x)²`) -/

/-- `untwisted_to_montgomery`: for a point `(x, y)` on untwisted Ed448 with `x ≠ 0`,
`u = (y / x)²` and `v = y * (1 - d * x² * y²) / x³` lie on Curve448's Montgomery curve
`v² = u³ + 156326 u² + u` (RFC 7748 §4.2, `A = 2 - 4d = 156326`). -/
theorem untwisted_to_montgomery_curve {x y : ZMod p448}
    (h : UntwOnCurve d448F (x, y)) (hx : x ≠ 0) :
    let u := (y / x) ^ 2
    let v := y * (1 - d448F * x ^ 2 * y ^ 2) / x ^ 3
    v ^ 2 = u ^ 3 + 156326 * u ^ 2 + u := by
  intro u v
  simp only [UntwOnCurve] at h
  have hA : (156326 : ZMod p448) = 2 - 4 * d448F := by rw [d448F_eq]; norm_num
  simp only [u, v, hA]
  field_simp
  linear_combination -(y ^ 2 * (x ^ 2 + y ^ 2 + 1 + d448F * x ^ 2 * y ^ 2)) * h

end rind.curve448_group
