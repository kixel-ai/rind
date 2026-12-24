module
public import Rind.Armv7.Nist.P521.Field
public import Rind.Armv7.Nist.Inverse
import Rind.VgNist
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow rind.spec

/-! The field addition chain. Keep the exponent symbolic between steps,
then check the final exponent against the modulus in the kernel. -/

namespace rind.armv7.nist.P521
open low.generic.limb32
set_option exponentiation.threshold 768

variable {x y : Fe521} {a : ZMod p521} {i j : Nat}

private theorem fe_mul_pow (hx : Encoded x (a ^ i)) (hy : Encoded y (a ^ j)) :
    p521.fe_mul x y ⦃ r => Encoded r (a ^ (i + j)) ⦄ := by
  rw [pow_add]
  exact fe_mul hx hy

private theorem fe_sqr_pow (hx : Encoded x (a ^ i)) :
    p521.fe_sqr x ⦃ r => Encoded r (a ^ (i * 2)) ⦄ := by
  rw [pow_mul]
  exact fe_sqr hx

private theorem fe_sqr_n (hx : Encoded x (a ^ i)) (n : Usize) :
    p521.fe_invert.sqr_n x n ⦃ r => Encoded r (a ^ (i * 2 ^ n.val)) ⦄ := by
  rw [pow_mul]
  exact squares Encoded p521.fe_sqr fe_sqr hx n

set_option maxRecDepth 4096 in
theorem fe_invert_spec (hx : Encoded x a) :
    p521.fe_invert x ⦃ r => Encoded r a⁻¹ ⦄ := by
  unfold p521.fe_invert
  have h : Encoded x (a ^ 1) := by simpa
  step with fe_sqr_pow h as ⟨_, s1⟩
  step with fe_mul_pow s1 h as ⟨_, h2⟩
  step with fe_sqr_pow h2 as ⟨_, s2⟩
  step with fe_mul_pow s2 h as ⟨_, h3⟩
  step with fe_sqr_n h2 2#usize as ⟨_, sq4⟩
  step with fe_mul_pow sq4 h2 as ⟨_, h4⟩
  step with fe_sqr_n h4 3#usize as ⟨_, sq7⟩
  step with fe_mul_pow sq7 h3 as ⟨_, h7⟩
  step with fe_sqr_n h4 4#usize as ⟨_, sq8⟩
  step with fe_mul_pow sq8 h4 as ⟨_, h8⟩
  step with fe_sqr_n h8 8#usize as ⟨_, sq16⟩
  step with fe_mul_pow sq16 h8 as ⟨_, h16⟩
  step with fe_sqr_n h16 16#usize as ⟨_, sq32⟩
  step with fe_mul_pow sq32 h16 as ⟨_, h32⟩
  step with fe_sqr_n h32 32#usize as ⟨_, sq64⟩
  step with fe_mul_pow sq64 h32 as ⟨_, h64⟩
  step with fe_sqr_n h64 64#usize as ⟨_, sq128⟩
  step with fe_mul_pow sq128 h64 as ⟨_, h128⟩
  step with fe_sqr_n h128 128#usize as ⟨_, sq256⟩
  step with fe_mul_pow sq256 h128 as ⟨_, h256⟩
  step with fe_sqr_n h256 256#usize as ⟨_, sq512⟩
  step with fe_mul_pow sq512 h256 as ⟨_, h512⟩
  step with fe_sqr_n h512 7#usize as ⟨_, sq519⟩
  step with fe_mul_pow sq519 h7 as ⟨_, h519⟩
  step with fe_sqr_n h519 2#usize as ⟨_, last⟩
  rw [← vgNist.pow_sub_two_eq_inv (by unfold p521; decide) a]
  have hh := fe_mul_pow last h
  norm_num [p521] at hh ⊢
  exact hh

end rind.armv7.nist.P521
