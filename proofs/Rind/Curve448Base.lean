module
public import Rind.Curve448Group
@[expose] public section
open rind.spec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 800000

namespace rind.curve448_group

private abbrev F448 := ZMod p448
private abbrev Point := UntwPoint d448F

/- Track the homogeneous pair (y² : x²) throughout the ladder. Neither
coordinate needs to be invertible, including at the identity. -/
private def Represents (P : Point) (X Z : F448) : Prop :=
  ∃ r : F448, r ≠ 0 ∧ X = r * P.1.2 ^ 2 ∧ Z = r * P.1.1 ^ 2

private theorem base :
    B448.1.2 ^ 2 = 5 * B448.1.1 ^ 2 ∧ B448.1.2 ≠ 0 := by
  decide +kernel

private theorem double {P : Point} {X Z : F448} (h : Represents P X Z) :
    let a := (X + Z) ^ 2
    let b := (X - Z) ^ 2
    Represents (P + P) (a * b) ((a - b) * (a + a24_448 * (a - b))) := by
  obtain ⟨r, hr, rfl, rfl⟩ := h
  let x := P.1.1
  let y := P.1.2
  let t := d448F * x * x * y * y
  have hp : 1 + t ≠ 0 := untw_one_add_ne_zero P.2 P.2
  have hm : 1 - t ≠ 0 := untw_one_sub_ne_zero P.2 P.2
  have hc : x ^ 2 + y ^ 2 = 1 + t := by
    unfold t
    have eq : x ^ 2 + y ^ 2 = 1 + d448F * x ^ 2 * y ^ 2 := P.2
    linear_combination eq
  have ha : (a24_448 : F448) = -d448F := by rw [d448F_eq, neg_neg]; rfl
  have he : (r * y ^ 2 + r * x ^ 2) ^ 2 - (r * y ^ 2 - r * x ^ 2) ^ 2 =
      (r * (2 * x * y)) ^ 2 := by ring
  have hs : (r * y ^ 2 + r * x ^ 2) ^ 2 = (r * (1 + t)) ^ 2 := by rw [← hc]; ring
  have hz : (r * (1 + t)) ^ 2 - d448F * (r * (2 * x * y)) ^ 2 = (r * (1 - t)) ^ 2 := by
    unfold t
    ring
  refine ⟨(r * r * (1 + t) * (1 - t)) ^ 2,
    pow_ne_zero _ (mul_ne_zero (mul_ne_zero (mul_ne_zero hr hr) hp) hm), ?_, ?_⟩
  · change _ = _ * ((y * y - x * x) / (1 - t)) ^ 2
    rw [hs]
    dsimp [x, y]
    field_simp
  · change _ = _ * ((x * y + y * x) / (1 + t)) ^ 2
    rw [he, hs, ha, neg_mul, ← sub_eq_add_neg, hz]
    field_simp
    ring

/-- The two Edwards additions have opposite denominators. Multiplying
their coordinates clears both with one common, nonzero factor. -/
private theorem differential {P Q : Point} {X Z Y W : F448}
    (hp : Represents P X Z) (hq : Represents Q Y W)
    (hd : P - Q = B448 ∨ P - Q = -B448) :
    let da := (Y - W) * (X + Z)
    let cb := (Y + W) * (X - Z)
    Represents (P + Q) ((da + cb) ^ 2) (5 * (da - cb) ^ 2) := by
  obtain ⟨r, hr, rfl, rfl⟩ := hp
  obtain ⟨s, hs, rfl, rfl⟩ := hq
  let x := P.1.1
  let y := P.1.2
  let u := Q.1.1
  let v := Q.1.2
  let t := d448F * x * u * y * v
  have h₁ : 1 + t ≠ 0 := untw_one_add_ne_zero P.2 Q.2
  have h₂ : 1 - t ≠ 0 := untw_one_sub_ne_zero P.2 Q.2
  let c := 2 * r * s * (1 + t) * (1 - t)
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero two_ne_zero_448 hr) hs) h₁) h₂
  have hd' : (P - Q).1.2 ^ 2 = 5 * (P - Q).1.1 ^ 2 ∧ (P - Q).1.2 ≠ 0 := by
    rcases hd with h|h <;> rw [h] <;> simpa only [UntwPoint.val_neg, neg_sq] using base
  have hdiff : (P - Q).1 = ((x * v - y * u) / (1 - t), (y * v + x * u) / (1 + t)) := by
    rw [sub_eq_add_neg, UntwPoint.val_add, UntwPoint.val_neg]
    simp only [untwAdd, t, x, y, u, v, mul_neg, neg_mul, neg_neg, sub_eq_add_neg]
  intro da cb
  have hy : da + cb = c * (P + Q).1.2 * (P - Q).1.2 := by
    rw [hdiff]
    change _ = c * ((y * v - x * u) / (1 - t)) * ((y * v + x * u) / (1 + t))
    unfold c
    field_simp
    dsimp [da, cb, x, y, u, v]
    ring
  have hx : da - cb = c * (P + Q).1.1 * (P - Q).1.1 := by
    rw [hdiff]
    change _ = c * ((x * v + y * u) / (1 + t)) * ((x * v - y * u) / (1 - t))
    unfold c
    field_simp
    dsimp [da, cb, x, y, u, v]
    ring
  refine ⟨(c * (P - Q).1.2) ^ 2, pow_ne_zero _ (mul_ne_zero hc hd'.2), ?_, ?_⟩
  · rw [hy]; ring
  · rw [hx, mul_pow c, hd'.1]; ring

private theorem ladderStep {P Q : Point} {X Z Y W : F448}
    (hp : Represents P X Z) (hq : Represents Q Y W)
    (hd : P - Q = B448 ∨ P - Q = -B448) :
    let (x, z, y, w) := x448Step 5 X Z Y W
    Represents (P + P) x z ∧ Represents (P + Q) y w :=
  ⟨double hp, differential hp hq hd⟩

private def pair (n : Nat) (swap : Bool) (X Z Y W : F448) : Prop :=
  let P := n • B448
  if swap then Represents (P + B448) X Z ∧ Represents P Y W
  else Represents P X Z ∧ Represents (P + B448) Y W

private theorem advance {n : Nat} {swap : Bool} {X Z Y W : F448}
    (h : pair n swap X Z Y W) (b : Bool) :
    let (x, y) := if xor swap b then (Y, X) else (X, Y)
    let (z, w) := if xor swap b then (W, Z) else (Z, W)
    let (x', z', y', w') := x448Step 5 x z y w
    pair (2 * n + b.toNat) b x' z' y' w' := by
  let P := n • B448
  have hl : P - (P + B448) = -B448 := by abel
  have hr : P + B448 - P = B448 := by abel
  have he : (2 * n) • B448 = P + P := by rw [mul_comm, mul_nsmul, two_nsmul]
  have ho : (2 * n + 1) • B448 = P + B448 + P := by rw [add_smul, he, one_smul]; abel
  have ht : P + B448 + P + B448 = P + B448 + (P + B448) := by abel
  have he' : P + P + B448 = P + (P + B448) := add_assoc _ _ _
  cases b <;> cases swap <;>
    simp only [pair, Bool.toNat_true, Bool.toNat_false, Nat.add_zero, he, ho, ht, he',
      Bool.false_eq_true, ↓reduceIte, Bool.false_xor, Bool.true_xor, Bool.not_true, Bool.not_false] at h ⊢
  · exact ladderStep h.1 h.2 (.inr hl)
  · exact ladderStep h.2 h.1 (.inr hl)
  · exact ladderStep h.2 h.1 (.inl hr)
  · exact ladderStep h.1 h.2 (.inl hr)

private theorem finish {P : Point} {X Z : F448} (h : Represents P X Z) :
    X * Z⁻¹ = (P.1.2 / P.1.1) ^ 2 := by
  obtain ⟨r, hr, rfl, rfl⟩ := h
  rw [← div_eq_mul_inv, mul_div_mul_left _ _ hr, div_pow]

private theorem ladder (k t : Nat) (X Z Y W : F448) (swap : Bool)
    (h : pair (k / 2 ^ t) swap X Z Y W) :
    x448LadderLoop 5 k t X Z Y W swap =
      ((k • B448).1.2 / (k • B448).1.1) ^ 2 := by
  induction t generalizing X Z Y W swap with
  | zero =>
    cases swap <;> simp [pair, x448LadderLoop] at h ⊢
    · exact finish h.1
    · exact finish h.2
  | succ t ih =>
    have hb : k / 2 ^ t = 2 * (k / 2 ^ (t + 1)) + (k.testBit t).toNat := by
      rw [Nat.testBit_eq_decide_div_mod_eq, pow_succ, ← Nat.div_div_eq_div_mul]
      by_cases hbit : k / 2 ^ t % 2 = 1 <;> simp [hbit] <;> omega
    rw [x448LadderLoop]
    apply ih
    rw [hb]
    exact advance h (k.testBit t)

/-- The RFC 7748 base ladder is the squared Edwards ratio, including
the zero returned by total inversion at the identity. -/
theorem x448_base (a : Nat) :
    let P := (curve448Clamp a % n448) • B448
    rfcx448 a 5 = ((P.1.2 / P.1.1) ^ 2).val := by
  have hb : B448.1.1 ^ 2 ≠ 0 := by
    intro h
    exact (pow_ne_zero 2 base.2) (base.1.trans (by rw [h, mul_zero]))
  have hinit : pair (curve448Clamp a / 2 ^ 448) false 1 0 5 1 := by
    have h : curve448Clamp a < 2 ^ 448 := by unfold curve448Clamp; omega
    rw [Nat.div_eq_of_lt h]
    simp only [pair, zero_smul, zero_add, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨1, one_ne_zero, by simp, by simp⟩, (B448.1.1 ^ 2)⁻¹, inv_ne_zero hb, ?_, ?_⟩
    · rw [base.1, mul_left_comm, inv_mul_cancel₀ hb, mul_one]
    · rw [inv_mul_cancel₀ hb]
  have hm : (curve448Clamp a % n448) • B448 = curve448Clamp a • B448 :=
    orderOf_B448 ▸ mod_addOrderOf_nsmul B448 _
  dsimp only
  rw [hm, rfcx448, Nat.cast_ofNat, ladder _ _ _ _ _ _ _ hinit]

/-- The clamped scalar 4L gives the identity and encodes as zero. -/
theorem x448_base_four_order : rfcx448 (4 * n448) 5 = 0 := by
  have h : curve448Clamp (4 * n448) % n448 = 0 := by decide +kernel
  rw [x448_base, h, zero_smul]
  simp

end rind.curve448_group
