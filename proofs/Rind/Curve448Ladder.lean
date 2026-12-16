module
public import Rind.Curve448Group
@[expose] public section
open Aeneas Aeneas.Std rind.spec
set_option exponentiation.threshold 512
set_option maxRecDepth 4096

/-!
# RFC 7748's X448 ladder computes `(y/x)²` of `[k]P` on untwisted Ed448

RFC 7748 §4.2's 4-isogeny sends an untwisted Edwards448 point `(x, y)` to the
Montgomery u-coordinate `y² / x²`. The ladder's projective pair `(X : Z)` is
tracked as a nonzero multiple of `(y² : x²)`, so doubling and differential
addition are polynomial identities on the Edwards curve, and no case is
exceptional: the identity and `(0, -1)` are `(1 : 0)`, and a final `Z = 0`
inverts to zero in `ZMod p448` as RFC 7748 specifies. The differential
addition needs only that the difference `D` of its inputs has `x ≠ 0` and
`y ≠ 0`, which `±B` does.

`rfcx448_base` states RFC 7748's X448 of base point 5 as the u-coordinate of
`[clamp(a) mod L]B`, and `rfcx448_base_four_n448` covers the scalar `4L`,
where `x = 0` and the ladder returns zero.
-/

namespace rind.curve448_group

/-- RFC 7748's u-coordinate `(y / x)²` of `P`, zero at `x = 0` as the ladder's
final inversion gives. -/
def uOf (P : UntwPoint d448F) : ZMod p448 := (P.1.2 / P.1.1) ^ 2

/-- `(X : Z)` is the projective u-coordinate `(y² : x²)` of `P`. -/
def URep (X Z : ZMod p448) (P : UntwPoint d448F) : Prop :=
  ∃ c : ZMod p448, c ≠ 0 ∧ X = c * P.1.2 ^ 2 ∧ Z = c * P.1.1 ^ 2

/-- RFC 7748 §5's doubled `x_2`. -/
def dblX (X Z : ZMod p448) : ZMod p448 := (X + Z) ^ 2 * (X - Z) ^ 2

/-- RFC 7748 §5's doubled `z_2`. -/
def dblZ (X Z : ZMod p448) : ZMod p448 :=
  ((X + Z) ^ 2 - (X - Z) ^ 2) * ((X + Z) ^ 2 + (a24_448 : ZMod p448) * ((X + Z) ^ 2 - (X - Z) ^ 2))

/-- RFC 7748 §5's differential sum `x_3`. -/
def addX (X2 Z2 X3 Z3 : ZMod p448) : ZMod p448 :=
  ((X3 - Z3) * (X2 + Z2) + (X3 + Z3) * (X2 - Z2)) ^ 2

/-- RFC 7748 §5's differential sum `z_3` for difference `u`. -/
def addZ (u X2 Z2 X3 Z3 : ZMod p448) : ZMod p448 :=
  u * ((X3 - Z3) * (X2 + Z2) - (X3 + Z3) * (X2 - Z2)) ^ 2

theorem uOf_neg (P : UntwPoint d448F) : uOf (-P) = uOf P := by
  show (P.1.2 / -P.1.1) ^ 2 = (P.1.2 / P.1.1) ^ 2
  rw [div_neg, neg_sq]

theorem uRep_div {X Z : ZMod p448} {P : UntwPoint d448F} (h : URep X Z P) :
    X * Z⁻¹ = uOf P := by
  obtain ⟨c, hc, rfl, rfl⟩ := h
  rw [uOf, div_pow, mul_inv, mul_mul_mul_comm, mul_inv_cancel₀ hc, one_mul, div_eq_mul_inv]

theorem uRep_zero : URep 1 0 (0 : UntwPoint d448F) :=
  ⟨1, one_ne_zero, by show (1 : ZMod p448) = 1 * 1 ^ 2; ring,
    by show (0 : ZMod p448) = 1 * 0 ^ 2; ring⟩

theorem uRep_base {P : UntwPoint d448F} (hx : P.1.1 ≠ 0) : URep (uOf P) 1 P :=
  ⟨(P.1.1 ^ 2)⁻¹, inv_ne_zero (pow_ne_zero 2 hx),
    by rw [uOf, div_pow, div_eq_mul_inv, mul_comm],
    (inv_mul_cancel₀ (pow_ne_zero 2 hx)).symm⟩

private theorem a24_448_eq : (a24_448 : ZMod p448) = -d448F := by
  rw [d448F_eq, neg_neg]
  unfold a24_448
  norm_num

/-- Doubling: with `t = d x² y²`, the doubled pair is `c⁴ (1 + t)² (1 - t)²`
times `(y'² : x'²)` for `2P = (x', y')`, using `x² + y² = 1 + t`. -/
theorem uRep_double {X Z : ZMod p448} {P : UntwPoint d448F} (h : URep X Z P) :
    URep (dblX X Z) (dblZ X Z) (2 • P) := by
  obtain ⟨c, hc, rfl, rfl⟩ := h
  have hP : P.1.1 ^ 2 + P.1.2 ^ 2 = 1 + d448F * P.1.1 ^ 2 * P.1.2 ^ 2 := P.2
  have hp : 1 + d448F * P.1.1 * P.1.1 * P.1.2 * P.1.2 ≠ 0 := untw_one_add_ne_zero P.2 P.2
  have hm : 1 - d448F * P.1.1 * P.1.1 * P.1.2 * P.1.2 ≠ 0 := untw_one_sub_ne_zero P.2 P.2
  have hx : (2 • P).1.1 = (P.1.1 * P.1.2 + P.1.2 * P.1.1) /
      (1 + d448F * P.1.1 * P.1.1 * P.1.2 * P.1.2) :=
    (congrArg (fun Q : UntwPoint d448F => Q.1.1) (two_nsmul P)).trans rfl
  have hy : (2 • P).1.2 = (P.1.2 * P.1.2 - P.1.1 * P.1.1) /
      (1 - d448F * P.1.1 * P.1.1 * P.1.2 * P.1.2) :=
    (congrArg (fun Q : UntwPoint d448F => Q.1.2) (two_nsmul P)).trans rfl
  refine ⟨c ^ 4 * (1 + d448F * P.1.1 * P.1.1 * P.1.2 * P.1.2) ^ 2 *
      (1 - d448F * P.1.1 * P.1.1 * P.1.2 * P.1.2) ^ 2,
    mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hc) (pow_ne_zero 2 hp)) (pow_ne_zero 2 hm), ?_, ?_⟩
  · rw [hy, div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero 2 hm)]
    unfold dblX
    linear_combination (c ^ 4 * (1 - d448F * P.1.1 * P.1.1 * P.1.2 * P.1.2) ^ 2 *
      (P.1.2 ^ 2 - P.1.1 ^ 2) ^ 2 *
      (P.1.1 ^ 2 + P.1.2 ^ 2 + 1 + d448F * P.1.1 ^ 2 * P.1.2 ^ 2)) * hP
  · rw [hx, div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero 2 hp)]
    unfold dblZ
    rw [a24_448_eq]
    linear_combination (4 * c ^ 4 * P.1.1 ^ 2 * P.1.2 ^ 2 *
      (1 + d448F * P.1.1 * P.1.1 * P.1.2 * P.1.2) ^ 2 *
      (P.1.1 ^ 2 + P.1.2 ^ 2 + 1 + d448F * P.1.1 ^ 2 * P.1.2 ^ 2)) * hP

private theorem four_ne_zero_448 : (4 : ZMod p448) ≠ 0 := by
  rw [show (4 : ZMod p448) = 2 * 2 by norm_num]
  exact mul_ne_zero two_ne_zero_448 two_ne_zero_448

/-- Differential addition: for `Q = (x₂, y₂)`, `R = (x₃, y₃)`, `S = Q + R` and
`D = R - Q`, `X₂X₃ - Z₂Z₃` and `X₃Z₂ - X₂Z₃` are `c₂c₃` times the products of
the numerators of `y_S y_D` and `x_S x_D`. `S` and `D` have the same two
denominators, swapped between `x` and `y`, so the sum is
`4 c₂² c₃² N_D² (1 - t)²` times `(y_S² : x_S²)` once `z_3` carries `u(D)`,
where `N_D` is the numerator of `y_D`. No curve equation is needed. -/
theorem uRep_add {X2 Z2 X3 Z3 : ZMod p448} {Q R : UntwPoint d448F}
    (hQ : URep X2 Z2 Q) (hR : URep X3 Z3 R) (hDx : (R - Q).1.1 ≠ 0) (hDy : (R - Q).1.2 ≠ 0) :
    URep (addX X2 Z2 X3 Z3) (addZ (uOf (R - Q)) X2 Z2 X3 Z3) (Q + R) := by
  obtain ⟨c2, hc2, rfl, rfl⟩ := hQ
  obtain ⟨c3, hc3, rfl, rfl⟩ := hR
  have hn : UntwOnCurve d448F (-Q.1.1, Q.1.2) := (-Q).2
  have he : 1 + d448F * Q.1.1 * R.1.1 * Q.1.2 * R.1.2 ≠ 0 := untw_one_add_ne_zero Q.2 R.2
  have hf : 1 - d448F * Q.1.1 * R.1.1 * Q.1.2 * R.1.2 ≠ 0 := untw_one_sub_ne_zero Q.2 R.2
  have hb : 1 - d448F * R.1.1 * -Q.1.1 * R.1.2 * Q.1.2 ≠ 0 := untw_one_sub_ne_zero R.2 hn
  have hSx : (Q + R).1.1 = (Q.1.1 * R.1.2 + Q.1.2 * R.1.1) /
      (1 + d448F * Q.1.1 * R.1.1 * Q.1.2 * R.1.2) := rfl
  have hSy : (Q + R).1.2 = (Q.1.2 * R.1.2 - Q.1.1 * R.1.1) /
      (1 - d448F * Q.1.1 * R.1.1 * Q.1.2 * R.1.2) := rfl
  have hx : (R - Q).1.1 = (R.1.1 * Q.1.2 + R.1.2 * -Q.1.1) /
      (1 + d448F * R.1.1 * -Q.1.1 * R.1.2 * Q.1.2) := rfl
  have hy : (R - Q).1.2 = (R.1.2 * Q.1.2 - R.1.1 * -Q.1.1) /
      (1 - d448F * R.1.1 * -Q.1.1 * R.1.2 * Q.1.2) := rfl
  have hM : R.1.1 * Q.1.2 + R.1.2 * -Q.1.1 ≠ 0 := by
    intro h0; apply hDx; rw [hx, h0, zero_div]
  have hN : R.1.2 * Q.1.2 - R.1.1 * -Q.1.1 ≠ 0 := by
    intro h0; apply hDy; rw [hy, h0, zero_div]
  refine ⟨4 * c2 ^ 2 * c3 ^ 2 * (R.1.2 * Q.1.2 - R.1.1 * -Q.1.1) ^ 2 *
      (1 - d448F * Q.1.1 * R.1.1 * Q.1.2 * R.1.2) ^ 2,
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero four_ne_zero_448 (pow_ne_zero 2 hc2))
      (pow_ne_zero 2 hc3)) (pow_ne_zero 2 hN)) (pow_ne_zero 2 hf), ?_, ?_⟩
  · rw [hSy, div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero 2 hf)]
    unfold addX
    ring
  · unfold addZ uOf
    rw [hSx, hx, hy, div_div_div_eq, div_pow, div_pow, div_mul_eq_mul_div, mul_div_assoc',
      div_eq_div_iff (pow_ne_zero 2 (mul_ne_zero hb hM)) (pow_ne_zero 2 he)]
    ring

/-- The ladder state after reading the scalar's bits above `m`: `(x₂ : z₂)` and
`(x₃ : z₃)` represent `[m]P` and `[m + 1]P`, swapped when `swap` is set. -/
def LadderInv (P : UntwPoint d448F) (m : Nat) (x2 z2 x3 z3 : ZMod p448) : Bool → Prop
  | false => URep x2 z2 (m • P) ∧ URep x3 z3 ((m + 1) • P)
  | true => URep x2 z2 ((m + 1) • P) ∧ URep x3 z3 (m • P)

private theorem step_zero {P : UntwPoint d448F} (hx : P.1.1 ≠ 0) (hy : P.1.2 ≠ 0) {m : Nat}
    {X2 Z2 X3 Z3 : ZMod p448} (hQ : URep X2 Z2 (m • P)) (hR : URep X3 Z3 ((m + 1) • P)) :
    LadderInv P (2 * m) (dblX X2 Z2) (dblZ X2 Z2) (addX X2 Z2 X3 Z3)
      (addZ (uOf P) X2 Z2 X3 Z3) false := by
  have hD : (m + 1) • P - m • P = P := by rw [add_nsmul, one_nsmul]; abel
  have hS : m • P + (m + 1) • P = (2 * m + 1) • P := by
    rw [add_nsmul, add_nsmul, one_nsmul, two_mul, add_nsmul]; abel
  have h2 : (2 * m) • P = 2 • (m • P) := by rw [two_mul, add_nsmul, two_nsmul]
  have hsum := uRep_add hQ hR (by rw [hD]; exact hx) (by rw [hD]; exact hy)
  rw [hD, hS] at hsum
  show URep _ _ ((2 * m) • P) ∧ URep _ _ ((2 * m + 1) • P)
  rw [h2]
  exact ⟨uRep_double hQ, hsum⟩

private theorem step_one {P : UntwPoint d448F} (hx : P.1.1 ≠ 0) (hy : P.1.2 ≠ 0) {m : Nat}
    {X2 Z2 X3 Z3 : ZMod p448} (hQ : URep X2 Z2 ((m + 1) • P)) (hR : URep X3 Z3 (m • P)) :
    LadderInv P (2 * m + 1) (dblX X2 Z2) (dblZ X2 Z2) (addX X2 Z2 X3 Z3)
      (addZ (uOf P) X2 Z2 X3 Z3) true := by
  have hD : m • P - (m + 1) • P = -P := by rw [add_nsmul, one_nsmul]; abel
  have hS : (m + 1) • P + m • P = (2 * m + 1) • P := by
    rw [add_nsmul, add_nsmul, one_nsmul, two_mul, add_nsmul]; abel
  have h2 : (2 * m + 1 + 1) • P = 2 • ((m + 1) • P) := by
    rw [show 2 * m + 1 + 1 = (m + 1) + (m + 1) by omega, add_nsmul, two_nsmul]
  have hsum := uRep_add hQ hR (by rw [hD]; exact neg_ne_zero.mpr hx) (by rw [hD]; exact hy)
  rw [hD, uOf_neg, hS] at hsum
  show URep _ _ ((2 * m + 1 + 1) • P) ∧ URep _ _ ((2 * m + 1) • P)
  rw [h2]
  exact ⟨uRep_double hQ, hsum⟩

/-- One ladder iteration, with RFC 7748's conditional swap folded into which
pair is doubled. -/
private theorem loop_succ (u : ZMod p448) (k t : Nat) (x2 z2 x3 z3 : ZMod p448) (swap : Bool) :
    x448LadderLoop u k (t + 1) x2 z2 x3 z3 swap =
      if xor swap (k.testBit t) then
        x448LadderLoop u k t (dblX x3 z3) (dblZ x3 z3) (addX x3 z3 x2 z2) (addZ u x3 z3 x2 z2)
          (k.testBit t)
      else
        x448LadderLoop u k t (dblX x2 z2) (dblZ x2 z2) (addX x2 z2 x3 z3) (addZ u x2 z2 x3 z3)
          (k.testBit t) := by
  rw [x448LadderLoop]
  cases swap <;> cases k.testBit t <;> rfl

theorem ladderLoop_eq (P : UntwPoint d448F) (hx : P.1.1 ≠ 0) (hy : P.1.2 ≠ 0) (k : Nat) :
    ∀ (t : Nat) (x2 z2 x3 z3 : ZMod p448) (swap : Bool),
      LadderInv P (k / 2 ^ t) x2 z2 x3 z3 swap →
      x448LadderLoop (uOf P) k t x2 z2 x3 z3 swap = uOf (k • P) := by
  intro t
  induction t with
  | zero =>
    intro x2 z2 x3 z3 swap h
    rw [Nat.pow_zero, Nat.div_one] at h
    rw [x448LadderLoop]
    cases swap
    · obtain ⟨h2, _⟩ := h
      exact uRep_div h2
    · obtain ⟨_, h3⟩ := h
      exact uRep_div h3
  | succ t ih =>
    intro x2 z2 x3 z3 swap h
    have hdiv : k / 2 ^ (t + 1) = k / 2 ^ t / 2 := by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    have hbit : k.testBit t = decide (k / 2 ^ t % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
    rw [hdiv] at h
    rw [loop_succ]
    -- Each case's `if` on two literal bits reduces by `show`.
    cases hb : k.testBit t
    · have h0 : ¬(k / 2 ^ t % 2 = 1) := by
        intro h1; rw [hb, decide_eq_true h1] at hbit; exact Bool.false_ne_true hbit
      have hm : k / 2 ^ t = 2 * (k / 2 ^ t / 2) := by
        generalize k / 2 ^ t = q at h0 ⊢
        omega
      cases swap
      · obtain ⟨h2, h3⟩ := h
        show x448LadderLoop (uOf P) k t (dblX x2 z2) (dblZ x2 z2) (addX x2 z2 x3 z3)
          (addZ (uOf P) x2 z2 x3 z3) false = _
        apply ih
        rw [hm]
        exact step_zero hx hy h2 h3
      · obtain ⟨h2, h3⟩ := h
        show x448LadderLoop (uOf P) k t (dblX x3 z3) (dblZ x3 z3) (addX x3 z3 x2 z2)
          (addZ (uOf P) x3 z3 x2 z2) false = _
        apply ih
        rw [hm]
        exact step_zero hx hy h3 h2
    · have h1 : k / 2 ^ t % 2 = 1 := by
        rw [hb] at hbit; exact of_decide_eq_true hbit.symm
      have hm : k / 2 ^ t = 2 * (k / 2 ^ t / 2) + 1 := by
        generalize k / 2 ^ t = q at h1 ⊢
        omega
      cases swap
      · obtain ⟨h2, h3⟩ := h
        show x448LadderLoop (uOf P) k t (dblX x3 z3) (dblZ x3 z3) (addX x3 z3 x2 z2)
          (addZ (uOf P) x3 z3 x2 z2) true = _
        apply ih
        rw [hm]
        exact step_one hx hy h3 h2
      · obtain ⟨h2, h3⟩ := h
        show x448LadderLoop (uOf P) k t (dblX x2 z2) (dblZ x2 z2) (addX x2 z2 x3 z3)
          (addZ (uOf P) x2 z2 x3 z3) true = _
        apply ih
        rw [hm]
        exact step_one hx hy h2 h3

/-- RFC 7748's 448-step ladder from `u(P)` computes `u([k]P)` for every `k < 2^448`. -/
theorem ladder_uOf (P : UntwPoint d448F) (hx : P.1.1 ≠ 0) (hy : P.1.2 ≠ 0) (k : Nat)
    (hk : k < 2 ^ 448) :
    x448LadderLoop (uOf P) k 448 1 0 (uOf P) 1 false = uOf (k • P) := by
  apply ladderLoop_eq P hx hy k
  rw [Nat.div_eq_of_lt hk]
  show URep 1 0 (0 • P) ∧ URep (uOf P) 1 ((0 + 1) • P)
  rw [zero_nsmul, zero_add, one_nsmul]
  exact ⟨uRep_zero, uRep_base hx⟩

/-! ## The base point -/

private theorem ed448B_fst_nonneg : 0 ≤ ed448B.1 := by unfold ed448B; decide

private theorem ed448B_snd_nonneg : 0 ≤ ed448B.2 := by unfold ed448B; decide

private theorem B448_fst : B448.1.1 = ((ed448B.1.toNat : ℕ) : ZMod p448) := by
  show ((ed448B.1 : ℤ) : ZMod p448) = _
  conv_lhs => rw [← Int.toNat_of_nonneg ed448B_fst_nonneg]
  exact Int.cast_natCast _

private theorem B448_snd : B448.1.2 = ((ed448B.2.toNat : ℕ) : ZMod p448) := by
  show ((ed448B.2 : ℤ) : ZMod p448) = _
  conv_lhs => rw [← Int.toNat_of_nonneg ed448B_snd_nonneg]
  exact Int.cast_natCast _

theorem B448_x_ne_zero : B448.1.1 ≠ 0 := by
  rw [B448_fst, Ne, ZMod.natCast_eq_zero_iff]
  decide +kernel

theorem B448_y_ne_zero : B448.1.2 ≠ 0 := by
  rw [B448_snd, Ne, ZMod.natCast_eq_zero_iff]
  decide +kernel

/-- RFC 7748 §4.2: the 4-isogeny sends RFC 8032's base point to `u = 5`. -/
theorem uOf_B448 : uOf B448 = ((5 : ℕ) : ZMod p448) := by
  have hsq : ed448B.2.toNat ^ 2 % p448 = 5 * ed448B.1.toNat ^ 2 % p448 := by decide +kernel
  have h : ((ed448B.2.toNat ^ 2 % p448 : ℕ) : ZMod p448) =
      ((5 * ed448B.1.toNat ^ 2 % p448 : ℕ) : ZMod p448) := by rw [hsq]
  rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow] at h
  have hx : ((ed448B.1.toNat : ℕ) : ZMod p448) ≠ 0 := by
    rw [← B448_fst]; exact B448_x_ne_zero
  rw [uOf, B448_fst, B448_snd, div_pow, div_eq_iff (pow_ne_zero 2 hx)]
  exact h

/-! ## RFC 7748's X448 of base point 5 -/

theorem curve448Clamp_lt (a : Nat) : curve448Clamp a < 2 ^ 448 := by
  unfold curve448Clamp
  have h1 : a % 2 ^ 447 < 2 ^ 447 := Nat.mod_lt _ (Nat.two_pow_pos _)
  have h2 : a % 2 ^ 447 / 4 * 4 ≤ a % 2 ^ 447 := Nat.div_mul_le_self _ _
  have h3 : (2 : Nat) ^ 448 = 2 * 2 ^ 447 := by norm_num
  omega

/-- `B` has order `L`, so only `k mod L` matters. -/
theorem nsmul_mod_n448_B448 (k : Nat) : (k % n448) • B448 = k • B448 := by
  have h : ∀ q : Nat, (n448 * q) • B448 = 0 := by
    intro q
    induction q with
    | zero => simp
    | succ q ih => rw [mul_add, mul_one, add_nsmul, ih, n448_smul_B448, add_zero]
  conv_rhs => rw [← Nat.mod_add_div k n448]
  rw [add_nsmul, h, add_zero]

/-- RFC 7748's X448 of base point 5 is the u-coordinate `(y/x)²` of
`[clamp(a) mod L]B` on untwisted Ed448: clamping, scalar reduction and the
Edwards-to-Montgomery map together. -/
theorem rfcx448_base (a : Nat) :
    rfcx448 a 5 = (uOf ((curve448Clamp a % n448) • B448)).val := by
  rw [nsmul_mod_n448_B448]
  unfold rfcx448
  rw [← uOf_B448, ladder_uOf B448 B448_x_ne_zero B448_y_ne_zero _ (curve448Clamp_lt a)]

/-- For an RFC 7748 clamped scalar `k`, X448 of base point 5 is `u([k mod L]B)`. -/
theorem rfcx448_base_clamped (k : Nat) (hk : curve448Clamp k = k) :
    rfcx448 k 5 = (uOf ((k % n448) • B448)).val := by
  rw [rfcx448_base, hk]

theorem curve448Clamp_four_n448 : curve448Clamp (4 * n448) = 4 * n448 := by
  unfold curve448Clamp n448; decide

/-- The clamped scalar `4L` gives `[0]B`, whose `x` is zero: the ladder returns zero. -/
theorem rfcx448_base_four_n448 : rfcx448 (4 * n448) 5 = 0 := by
  have h0 : 4 * n448 % n448 = 0 := by unfold n448; decide
  rw [rfcx448_base, curve448Clamp_four_n448, h0, zero_nsmul]
  show (((1 : ZMod p448) / 0) ^ 2).val = 0
  simp

end rind.curve448_group
