module
public import Rind.P521Comb
public import Rind.P521Multiples
@[expose] public section
open rind.spec rind.spec.comb521

/-! The signed prefix includes the borrow from the next lower digit.
Reflecting scalars above n/2 keeps equal finite points out of the raw
addition formula, even when the next digit is negative. -/

namespace rind.armv7.nist.P521
set_option exponentiation.threshold 768

def prefixK (k w : Nat) : Nat := k / 32 ^ w + borrow k w

theorem prefix_step (k w : Nat) :
    (prefixK k w : Int) = 32 * prefixK k (w + 1) + digit k w := by
  unfold prefixK
  rw [digit_eq, pow_succ, ← Nat.div_div_eq_div_mul]
  omega

theorem top (k : Nat) (hk : k ≤ n521 / 2) :
    boothD (window k 104) = prefixK k 104 := by
  unfold boothD window prefixK borrow
  norm_num
  unfold n521 at hk
  split <;> omega

/-- The signed multiple of a point on the curve. -/
noncomputable abbrev multiple (X : p521Curve.Point) (a : Int) := rind.spec.nist.fromM (a • X)

variable {X : p521Curve.Point} {a b : Int}

theorem multiple_add (X : p521Curve.Point) (a b : Int) :
    p521Add (multiple X a) (multiple X b) = multiple X (a + b) := by
  rw [p521Add, multiple, multiple, multiple, add_zsmul, rind.spec.nist.fromM_add]

private theorem finite_ne (hX : X ≠ 0) (h : ¬ a ≡ b [ZMOD n521]) :
    multiple X a ≠ multiple X b := by
  intro he
  have hi (P Q : p521Curve.Point) (h : rind.spec.nist.fromM P = rind.spec.nist.fromM Q) : P = Q := by
    cases P <;> cases Q <;> simp [rind.spec.nist.fromM] at h ⊢
    exact ⟨ZMod.val_injective _ h.1, ZMod.val_injective _ h.2⟩
  have he' := hi _ _ he
  rw [zsmul_eq_zsmul_iff_modEq, p521_addOrderOf X hX] at he'
  exact h he'

theorem small_ne (hX : X ≠ 0) (ha : |a| ≤ 16) (hb : |b| ≤ 16) (hne : a ≠ b) :
    multiple X a ≠ multiple X b := by
  apply finite_ne hX
  intro h
  obtain ⟨m, hm⟩ := Int.ModEq.dvd h
  have := abs_le.mp ha
  have := abs_le.mp hb
  unfold n521 at hm
  push_cast at hm
  omega

theorem small_finite (hX : X ≠ 0) (ha : |a| ≤ 16) (hne : a ≠ 0) :
    multiple X a ≠ none := by
  have h := small_ne hX ha (show |(0 : Int)| ≤ 16 by decide) hne
  rw [show multiple X 0 = none by rw [multiple, zero_zsmul]; rfl] at h
  exact h

theorem unequal (hX : X ≠ 0) (k w : Nat) (hk : k ≤ n521 / 2) (hd : digit k w ≠ 0) :
    multiple X (32 * prefixK k (w + 1)) ≠ multiple X (digit k w) := by
  apply finite_ne hX
  intro h
  obtain ⟨m, hm⟩ := Int.ModEq.dvd h
  have hb := abs_le.mp (digit_abs k w)
  have he := prefix_step k w
  have hp : prefixK k w ≤ k + 1 := Nat.add_le_add (Nat.div_le_self _ _) (borrow_le k w)
  unfold n521 at hk hm
  push_cast at hm
  rcases lt_trichotomy m 0 with h | h | h <;> omega

/-- Scalar reduction and simultaneous negation preserve the multiple,
including when the original input is infinity. -/
theorem reflect (X : p521Curve.Point) (k : Nat) :
    let r := k % n521
    let y := if n521 / 2 < r then -X else X
    let d := if n521 / 2 < r then n521 - r else r
    d ≤ n521 / 2 ∧ multiple y d = p521Pow (rind.spec.nist.fromM X) k := by
  have hr := Nat.mod_lt k n521_prime.pos
  dsimp only
  rw [p521Pow, rind.spec.nist.pow_fromM]
  by_cases hX : X = 0
  · subst X
    refine ⟨by split <;> omega, ?_⟩
    simp only [neg_zero, ite_self, multiple, zsmul_zero, nsmul_zero]
  have ho := p521_addOrderOf X hX
  have h : (k % n521) • X = k • X := ho ▸ mod_addOrderOf_nsmul X k
  split
  · refine ⟨by omega, ?_⟩
    rw [multiple, zsmul_neg, natCast_zsmul, sub_nsmul _ hr.le, ← ho, addOrderOf_nsmul_eq_zero,
      zero_add, neg_neg, ho, h]
  · exact ⟨by omega, by rw [multiple, natCast_zsmul, h]⟩

end rind.armv7.nist.P521
