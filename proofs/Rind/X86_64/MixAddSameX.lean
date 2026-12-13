module
public import Rind.P256Group
public import Rind.P384Group
@[expose] public section

/-!
# The Z coordinate of a mixed addition with equal or opposite inputs

Only four field operations feed the final Z coordinate. The first square
may leave an unreduced residue. The first multiplication reduces it before
the subtraction. No curve membership assumption is needed.
-/

namespace rind.x86_64.mixAdd

open rind.spec

/-- The arithmetic facts needed from the four macros and the final mux.
The Montgomery radix is R. Both products and the difference are reduced. -/
structure ZPath (p R x₁ z₁ x₂ z₃ : Nat) where
  zp2 : Nat
  x2a : Nat
  xd : Nat
  resz : Nat
  square : R * zp2 % p = z₁ ^ 2 % p
  scale : R * x2a % p = zp2 * x₂ % p
  scale_lt : x2a < p
  diff : xd = (x2a + p - x₁) % p
  product : R * resz % p = xd * z₁ % p
  product_lt : resz < p
  mux : z₁ ≠ 0 → z₃ = resz

private theorem same_x {p R i x₁ y₁ z₁ x₂ y₂ z₃ : Nat} [Fact (Nat.Prime p)]
    (hi : R * i % p = 1) (hx : x₁ < p)
    (h : ZPath p R x₁ z₁ x₂ z₃)
    (he : let P := nist.ofJacobian p (i * x₁ % p) (i * y₁ % p) (i * z₁ % p)
          let Q := some (i * x₂ % p, i * y₂ % p)
          P = Q ∨ P = nist.neg p Q) : z₃ = 0 := by
  dsimp only [nist.ofJacobian, nist.neg] at he
  split at he
  · simp at he
  rename_i hz
  have hz₁ : z₁ ≠ 0 := by rintro rfl; simp at hz
  have hz' : (i : ZMod p) * z₁ ≠ 0 := by
    rw [Ne, ← Nat.cast_mul, ← ZMod.val_eq_zero, ZMod.val_natCast]
    exact hz
  have heq : (((i : ZMod p) * x₁) * ((i * (z₁ : ZMod p)) ^ 2)⁻¹) = i * (x₂ : ZMod p) := by
    have eq : (((i * x₁ % p : Nat) : ZMod p) * (((i * z₁ % p : Nat) : ZMod p) ^ 2)⁻¹).val =
        i * x₂ % p := by
      rcases he with h | h <;> exact (Prod.mk.inj (Option.some.inj h)).1
    rw [ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, ← ZMod.val_natCast,
      Nat.cast_mul] at eq
    exact ZMod.val_injective p eq
  rw [← div_eq_mul_inv, div_eq_iff (pow_ne_zero 2 hz')] at heq
  have cast {a b : Nat} (e : a % p = b % p) : (a : ZMod p) = b := by
    apply ZMod.val_injective
    simpa only [ZMod.val_natCast] using e
  have hs := cast h.square
  have hm := cast h.scale
  have hp := cast h.product
  have hr : (R : ZMod p) * i = 1 := by
    rw [← Nat.cast_mul, ← ZMod.natCast_mod, hi, Nat.cast_one]
  simp only [Nat.cast_mul, Nat.cast_pow] at hs hm hp
  have cancel (a b : ZMod p) (e : R * a = b) : a = i * b := by
    rw [← e, ← mul_assoc, mul_comm (i : ZMod p), hr, one_mul]
  have hscale : (h.x2a : ZMod p) = x₁ := by
    apply mul_left_cancel₀ (show (i : ZMod p) ≠ 0 from right_ne_zero_of_mul_eq_one hr)
    rw [cancel _ _ hm, cancel _ _ hs, heq]
    ring
  have hdiff : h.xd = 0 := by
    have hval := congrArg ZMod.val hscale
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h.scale_lt, Nat.mod_eq_of_lt hx] at hval
    rw [h.diff, hval, Nat.add_sub_cancel_left, Nat.mod_self]
  have hzout := cancel _ _ hp
  rw [hdiff, Nat.cast_zero, zero_mul, mul_zero] at hzout
  rw [h.mux hz₁, ← Nat.mod_eq_of_lt h.product_lt, ← ZMod.val_natCast, hzout, ZMod.val_zero]

theorem p256_same_x {P Q : nist.Point} {x₁ y₁ z₁ x₂ y₂ z₃ : Nat}
    (h : ZPath p256 (2 ^ 256) x₁ z₁ x₂ z₃)
    (h₁ : p256Represents P (x₁, y₁, z₁)) (h₂ : p256Represents2 Q (x₂, y₂))
    (he : P = Q ∨ P = p256Neg Q) : z₃ = 0 := by
  obtain ⟨hx, -, -, rfl⟩ := h₁
  obtain ⟨-, -, rfl⟩ := h₂
  exact same_x (y₁ := y₁) (y₂ := y₂) p256RInv_spec.2 hx h he

theorem p384_same_x {P Q : nist.Point} {x₁ y₁ z₁ x₂ y₂ z₃ : Nat}
    (h : ZPath p384 (2 ^ 384) x₁ z₁ x₂ z₃)
    (h₁ : p384Represents P (x₁, y₁, z₁)) (h₂ : p384Represents2 Q (x₂, y₂))
    (he : P = Q ∨ P = p384Neg Q) : z₃ = 0 := by
  obtain ⟨hx, -, -, rfl⟩ := h₁
  obtain ⟨-, -, rfl⟩ := h₂
  exact same_x (y₁ := y₁) (y₂ := y₂) p384RInv_spec.2 hx h he

end rind.x86_64.mixAdd
