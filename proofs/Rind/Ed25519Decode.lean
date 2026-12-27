module
public import Rind.Ed25519Points
@[expose] public section
open rind.edwards

/-!
# RFC 8032's decoding by a combined inverse and square root

RFC 8032 section 5.1.3 finds x from y and x's parity: with `u = y² - 1` and
`v = d y² + 1`, its candidate root of `u / v` is `u v³ (u v⁷)^((p - 5) / 8)`,
or that times √-1. These prove that an encoding is valid exactly when one of
them is a root, and that the root of the encoded parity is `edDecode`'s x.
-/

namespace rind.spec

/-- The candidate root of `u / v`. -/
def rootCandidate (u v : Fp) : Fp := u * v ^ 3 * (u * v ^ 7) ^ ((p25519 - 5) / 8)

/-- `d y² + 1` is never zero, since `-1` is a square and `d` is not. -/
theorem d_mul_sq_add_one_ne_zero (y : Fp) : dF * y ^ 2 + 1 ≠ 0 := by
  intro h
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  have hI : (sqrtM1 : Fp) ^ 2 = -1 := by decide +kernel
  apply dF_not_square
  refine ⟨sqrtM1 * y⁻¹, ?_⟩
  field_simp
  linear_combination h - hI

/-- The candidate squares to the quotient or its opposite, if the quotient has a root. -/
theorem rootCandidate_sq {u v X : Fp} (hv : v ≠ 0) (hX : v * X ^ 2 = u) :
    v * rootCandidate u v ^ 2 = u ∨ v * rootCandidate u v ^ 2 = -u := by
  have hf : v ^ (p25519 - 1) = 1 := ZMod.pow_card_sub_one_eq_one hv
  have he : rootCandidate u v = (X ^ 2) ^ ((p25519 + 3) / 8) := by
    rw [rootCandidate, ← hX, show (p25519 + 3) / 8 = (p25519 - 5) / 8 + 1 by decide]
    calc v * X ^ 2 * v ^ 3 * (v * X ^ 2 * v ^ 7) ^ ((p25519 - 5) / 8)
        = (X ^ 2) ^ ((p25519 - 5) / 8 + 1) * v ^ (4 + 8 * ((p25519 - 5) / 8)) := by ring
      _ = _ := by rw [show 4 + 8 * ((p25519 - 5) / 8) = p25519 - 1 by decide, hf, mul_one]
  rw [he, pow_two ((X ^ 2) ^ _)]
  rcases pow_dichotomy X with h | h
  · left; rw [h, hX]
  · right; rw [h, ← hX]; ring

/-- A valid encoding names a root. -/
theorem exists_root {n : Nat} (h : edValidEncode n) :
    n < 2 ^ 256 ∧ n % 2 ^ 255 < p25519 ∧ ∃ X : Fp, (dF * (n % 2 ^ 255 : Nat) ^ 2 + 1) * X ^ 2 = (n % 2 ^ 255 : Nat) ^ 2 - 1 ∧
      (X = 0 → n / 2 ^ 255 = 0) := by
  obtain ⟨P, hP, hn⟩ := h
  obtain ⟨Q, rfl⟩ := exists_ofPoint hP
  obtain ⟨⟨x, y⟩, hQ⟩ := Q
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  have hlt := p25519_lt
  simp only [ofPoint, edEncode, edModEncode, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hx),
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hy), Int.toNat_natCast] at hn
  have hyn : n % 2 ^ 255 = y.val := by omega
  have hxn : n / 2 ^ 255 = x.val % 2 := by omega
  refine ⟨by omega, by omega, x, ?_, fun h => by rw [hxn, h, ZMod.val_zero]⟩
  have hQ' : -x ^ 2 + y ^ 2 = 1 + dF * x ^ 2 * y ^ 2 := hQ
  rw [hyn, ZMod.natCast_val, ZMod.cast_id', id_eq]
  linear_combination -hQ'

/-- A root of the encoded parity is the point that the encoding names. -/
theorem decode_of_root {n : Nat} {X : Fp} (hn : n < 2 ^ 256) (hy : n % 2 ^ 255 < p25519)
    (hX : (dF * (n % 2 ^ 255 : Nat) ^ 2 + 1) * X ^ 2 = (n % 2 ^ 255 : Nat) ^ 2 - 1)
    (h0 : X = 0 → n / 2 ^ 255 = 0) :
    edValidEncode n ∧ edModEncodePair (edDecode n) =
      (if X.val % 2 = n / 2 ^ 255 then X.val else (-X).val, n % 2 ^ 255) := by
  set Z : Fp := if X.val % 2 = n / 2 ^ 255 then X else -X with hZ
  have hZ2 : Z ^ 2 = X ^ 2 := by rw [hZ]; split <;> ring
  have hpar : Z.val % 2 = n / 2 ^ 255 := by
    rw [hZ]
    split
    · assumption
    · rename_i hne
      have hX0 : X ≠ 0 := fun h => hne (by rw [h0 h, h, ZMod.val_zero])
      have hlt := ZMod.val_lt X
      have hodd := p25519_odd
      have hpos : X.val ≠ 0 := (ZMod.val_ne_zero X).mpr hX0
      rw [ZMod.neg_val, ite_eq_right hX0]
      omega
  have hQ : OnCurve dF (Z, ((n % 2 ^ 255 : Nat) : Fp)) := by
    change -Z ^ 2 + _ ^ 2 = 1 + dF * Z ^ 2 * _ ^ 2
    rw [hZ2]
    linear_combination -hX
  have hP := edOnCurve_ofPoint ⟨_, hQ⟩
  have hv := ZMod.val_natCast_of_lt hy
  have hlt := p25519_lt
  have hxl := ZMod.val_lt Z
  have hm : edModEncodePair (ofPoint ⟨_, hQ⟩) = (Z.val, n % 2 ^ 255) := by
    simp only [ofPoint, edModEncodePair, edModEncode, hv, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hxl),
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hy), Int.toNat_natCast]
  have he : edEncode (ofPoint ⟨_, hQ⟩) = n := by
    simp only [edModEncodePair, Prod.mk.injEq] at hm
    rw [edEncode, hm.1, hm.2, hpar]
    omega
  have hs := Classical.epsilon_spec (p := fun P => edOnCurve P ∧ edEncode P = n) ⟨_, hP, he⟩
  have hd : edDecode n = ofPoint ⟨_, hQ⟩ := encode_inj hs.1 hP (hs.2.trans he.symm)
  refine ⟨⟨_, hP, he⟩, ?_⟩
  rw [hd, hm, hZ]
  split <;> rfl

end rind.spec
