-- Copyright (c) 2016-2022 INRIA, CMU and Microsoft Corporation
-- Copyright (c) 2022-2023 HACL* Contributors
-- SPDX-License-Identifier: Apache-2.0

module
public import Rind.N256Prime
public import Mathlib.FieldTheory.Finite.Basic
@[expose] public section

/-!
# HACL*'s P-256 ECDSA specification

This is a direct semantic transliteration of `specs/Spec.P256.fst` at
https://github.com/hacl-star/hacl-star/blob/f557259007db9933442dde10aa995c1b00bd3446/specs/Spec.P256.fst,
and of the constants and `qinv` of `specs/Spec.P256.PointOps.fst` beside it.
The projective implementation details are erased at the specification boundary,
where HACL*'s point multiplication is the Mathlib group scalar multiplication.
HACL*'s spec hashes the message itself; this one takes the hash's integer `e`,
which HACL*'s `m_q` is mod `order`.
-/

namespace rind.spec.hacl

open rind.spec

/-- `prime`. -/
def prime : Nat := 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff

/-- `order`. -/
def order : Nat := 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551

/-- `b_coeff`; `a_coeff` is -3, as `nist.curve` fixes it. -/
def bCoeff : Nat := 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b

/-- `g_x`. -/
def gX : Nat := 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296

/-- `g_y`. -/
def gY : Nat := 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5

/-- HACL*'s constants are the ones `Rind.Spec` states its P-256 group over. -/
theorem constants_eq : prime = p256 ∧ order = n256 ∧ bCoeff = b256 ∧ p256G = some (gX, gY) := by
  simp only [prime, p256, order, n256, bCoeff, b256, p256G, gX, gY]; decide

/-- `qinv`, the inverse by Fermat's little theorem. -/
noncomputable def qinv (x : ZMod n256) : ZMod n256 := x ^ (n256 - 2)

theorem qinv_eq (x : ZMod n256) : qinv x = x⁻¹ := by
  have : Fact (Nat.Prime n256) := ⟨prime_n256⟩
  unfold qinv
  by_cases hx : x = 0
  · subst hx
    rw [inv_zero]
    exact zero_pow (by unfold n256; omega)
  · apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, show n256 - 2 + 1 = n256 - 1 by unfold n256; omega]
    exact ZMod.pow_card_sub_one_eq_one hx

abbrev Point := p256Curve.Point

noncomputable def basePoint : Point := Classical.choose (exists_fromM p256G p256OnCurve_G)

theorem basePoint_eq : nist.fromM basePoint = p256G := by
  exact Classical.choose_spec (exists_fromM p256G p256OnCurve_G)

noncomputable def pointMul (a : ZMod n256) (P : Point) : Point := a.val • P

noncomputable def pointMulG (a : ZMod n256) : Point := pointMul a basePoint

noncomputable def xCoord (P : Point) : Option Nat :=
  match P with
  | .zero => none
  | .some x _ _ => some x.val


theorem xCoord_fromM (P : Point) :
    xCoord P = match nist.fromM P with
      | none => none
      | some (x, _) => some x := by
  cases P <;> rfl

theorem fromM_pointMulG (k : Nat) (hk : k < n256) :
    nist.fromM (pointMulG (k : ZMod n256)) = nist.pow p256 p256G k := by
  simp only [pointMulG, pointMul, ZMod.val_natCast_of_lt hk]
  rw [← nist.pow_fromM basePoint k, basePoint_eq]

theorem xCoord_pointMulG (k : Nat) (hk : k < n256) :
    xCoord (pointMulG (k : ZMod n256)) =
      match nist.pow p256 p256G k with
      | none => none
      | some (x, _) => some x := by
  rw [xCoord_fromM, fromM_pointMulG k hk]


/-- HACL*'s `ecdsa_sign_msg_as_qelem`, with the already-hashed message integer. -/
noncomputable def ecdsaSign (d k e : Nat) : Option (Nat × Nat) :=
  if 0 < d ∧ d < n256 ∧ 0 < k ∧ k < n256 then
    match xCoord (pointMulG (k : ZMod n256)) with
    | none => none
    | some x =>
      let r := x % n256
      let s := qinv (k : ZMod n256) * ((e : ZMod n256) + (r : ZMod n256) * (d : ZMod n256))
      if r = 0 ∨ s.val = 0 then none else some (r, s.val)
  else none

/-- HACL*'s `ecdsa_verify_msg_as_qelem`, with the public key any group point:
HACL*'s `load_point` yields only finite ones, and rind refuses infinity when
parsing a key, so this is HACL*'s on every key either accepts. -/
noncomputable def ecdsaVerifies (Q : Point) (e r s : Nat) : Bool :=
  if 0 < r ∧ r < n256 ∧ 0 < s ∧ s < n256 then
    match xCoord (((qinv (s : ZMod n256) * (e : ZMod n256)).val) • basePoint +
      ((qinv (s : ZMod n256) * (r : ZMod n256)).val) • Q) with
    | none => false
    | some x => x % n256 == r
  else false

end rind.spec.hacl

namespace rind.spec.hacl

open rind.spec

/-- For a private key in [1, n), as `SigningKeyOf` holds of every loaded key,
HACL*'s signature is `Rind.Spec`'s for a nonce in [1, n) whose r and s are
nonzero: exactly what the P-256 signing proofs show of every signature rind
returns. -/
theorem ecdsaSign_some_iff (d k e r s : Nat) (hd : 0 < d) (hdn : d < n256) :
    ecdsaSign d k e = some (r, s) ↔
      0 < k ∧ k < n256 ∧ nist.ecdsaSign p256 n256 p256G d k e = some (r, s) ∧ r ≠ 0 ∧ s ≠ 0 := by
  unfold ecdsaSign
  by_cases hk : 0 < k ∧ k < n256
  · simp only [show 0 < d ∧ d < n256 ∧ 0 < k ∧ k < n256 from ⟨hd, hdn, hk.1, hk.2⟩]
    rw [xCoord_pointMulG k hk.2]
    simp only [nist.ecdsaSign, qinv_eq, true_and]
    cases hp : nist.pow p256 p256G k with
    | none => simp
    | some q =>
      obtain ⟨x, y⟩ := q
      dsimp only
      have hs : (k : ZMod n256)⁻¹ * ((e : ZMod n256) + ((x % n256 : Nat) : ZMod n256) * (d : ZMod n256)) =
          ((e + x % n256 * d : Nat) : ZMod n256) * (k : ZMod n256)⁻¹ := by
        push_cast; ring
      rw [hs]
      by_cases h0 : x % n256 = 0 ∨ (((e + x % n256 * d : Nat) : ZMod n256) * (k : ZMod n256)⁻¹).val = 0
      · simp only [h0, ↓reduceIte]
        constructor
        · intro h; cases h
        · rintro ⟨h1, hr, hs0⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          exact absurd h0 (not_or.mpr ⟨hr, hs0⟩)
      · simp only [h0, ↓reduceIte]
        rw [not_or] at h0
        constructor
        · intro h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, h0.1, h0.2⟩
        · rintro ⟨h1, -, -⟩; exact h1
  · simp only [show ¬ (0 < d ∧ d < n256 ∧ 0 < k ∧ k < n256) from
      fun h => hk ⟨h.2.2.1, h.2.2.2⟩, ↓reduceIte]
    constructor
    · intro h; cases h
    · rintro ⟨h1, h2, -⟩; exact (hk ⟨h1, h2⟩).elim

theorem fromM_pointMul (P : Point) (a : Nat) :
    nist.fromM (a • P) = nist.pow p256 (nist.fromM P) a := by
  symm
  exact nist.pow_fromM P a

theorem fromM_verifyPoint (Q : Point) (e r s : Nat) :
    nist.fromM (((s : ZMod n256)⁻¹ * (e : ZMod n256)).val • basePoint +
      ((s : ZMod n256)⁻¹ * (r : ZMod n256)).val • Q) =
      nist.add p256
        (nist.pow p256 p256G ((s : ZMod n256)⁻¹ * (e : ZMod n256)).val)
        (nist.pow p256 (nist.fromM Q) ((s : ZMod n256)⁻¹ * (r : ZMod n256)).val) := by
  rw [← basePoint_eq, ← fromM_pointMul basePoint ((s : ZMod n256)⁻¹ * (e : ZMod n256)).val,
    ← fromM_pointMul Q ((s : ZMod n256)⁻¹ * (r : ZMod n256)).val,
    ← nist.fromM_add]

theorem ecdsaVerifies_eq (Q : Point) (e r s : Nat) :
    ecdsaVerifies Q e r s = true ↔
      nist.ecdsaVerifies p256 n256 p256G (nist.fromM Q) e r s := by
  simp only [ecdsaVerifies, nist.ecdsaVerifies, qinv_eq]
  by_cases h : 0 < r ∧ r < n256 ∧ 0 < s ∧ s < n256
  · simp only [h, true_and, and_self, ↓reduceIte]
    rw [xCoord_fromM, fromM_verifyPoint]
    rw [mul_comm (s : ZMod n256)⁻¹ (e : ZMod n256),
      mul_comm (s : ZMod n256)⁻¹ (r : ZMod n256)]
    cases hq : nist.add p256 (nist.pow p256 p256G ((e : ZMod n256) * (s : ZMod n256)⁻¹).val)
        (nist.pow p256 (nist.fromM Q) ((r : ZMod n256) * (s : ZMod n256)⁻¹).val) with
    | none => simp
    | some q => cases q with | mk x y => simp
  · simp only [h, ↓reduceIte]
    constructor
    · intro hf
      cases hf
    · rintro ⟨hr, hrn, hs, hsn, _⟩
      exact (h ⟨hr, hrn, hs, hsn⟩).elim

end rind.spec.hacl
