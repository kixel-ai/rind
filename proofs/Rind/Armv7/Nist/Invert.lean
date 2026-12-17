module
public import Rind.Armv7.Nist.Encoded
public import Rind.Armv7.Nist.Inverse
import Rind.VgNist
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow rind.spec

/-! The field addition chain. Keep the exponent symbolic between steps,
then check the final exponent against the modulus in the kernel. -/

namespace rind.armv7.nist
open low.generic.limb32

variable {x y : Limbs} {a : ZMod p256} {i j : Nat}

private theorem fe_mul_pow (hx : Encoded x (a ^ i)) (hy : Encoded y (a ^ j)) :
    p256_mul.fe_mul x y ⦃ r => Encoded r (a ^ (i + j)) ⦄ := by
  rw [pow_add]
  exact fe_mul hx hy

private theorem fe_sqr_pow (hx : Encoded x (a ^ i)) :
    p256_mul.fe_sqr x ⦃ r => Encoded r (a ^ (i * 2)) ⦄ := by
  rw [pow_mul]
  exact fe_sqr hx

private theorem fe_sqr_n (hx : Encoded x (a ^ i)) (n : Usize) :
    p256.fe_invert.sqr_n x n ⦃ r => Encoded r (a ^ (i * 2 ^ n.val)) ⦄ := by
  rw [pow_mul]
  exact squares Encoded p256_mul.fe_sqr fe_sqr hx n

set_option maxRecDepth 4096 in
theorem fe_invert_spec (hx : Encoded x a) :
    p256.fe_invert x ⦃ r => Encoded r a⁻¹ ⦄ := by
  unfold p256.fe_invert
  have h : Encoded x (a ^ 1) := by simpa
  step with fe_sqr_pow h as ⟨_, s1⟩
  step with fe_mul_pow s1 h as ⟨_, h2⟩
  step with fe_sqr_pow h2 as ⟨_, s2⟩
  step with fe_mul_pow s2 h as ⟨_, h3⟩
  step with fe_sqr_n h3 3#usize as ⟨_, s3⟩
  step with fe_mul_pow s3 h3 as ⟨_, h6⟩
  step with fe_sqr_n h6 6#usize as ⟨_, s6⟩
  step with fe_mul_pow s6 h6 as ⟨_, h12⟩
  step with fe_sqr_n h12 3#usize as ⟨_, s12⟩
  step with fe_mul_pow s12 h3 as ⟨_, h15⟩
  step with fe_sqr_n h15 15#usize as ⟨_, s15⟩
  step with fe_mul_pow s15 h15 as ⟨_, h30⟩
  step with fe_sqr_n h30 2#usize as ⟨_, s30⟩
  step with fe_mul_pow s30 h2 as ⟨_, h32⟩
  step with fe_sqr_n h32 32#usize as ⟨_, s32⟩
  step with fe_mul_pow s32 h as ⟨_, h64⟩
  step with fe_sqr_n h64 128#usize as ⟨_, s64⟩
  step with fe_mul_pow s64 h32 as ⟨_, h192⟩
  step with fe_sqr_n h192 32#usize as ⟨_, s192⟩
  step with fe_mul_pow s192 h32 as ⟨_, h224⟩
  step with fe_sqr_n h224 30#usize as ⟨_, s224⟩
  step with fe_mul_pow s224 h30 as ⟨_, h254⟩
  step with fe_sqr_n h254 2#usize as ⟨_, s254⟩
  rw [← vgNist.pow_sub_two_eq_inv (by unfold p256; decide) a]
  have hh := fe_mul_pow s254 h
  norm_num [p256] at hh ⊢
  exact hh

@[step]
theorem bignum_inv_p256_spec (z x : Words) :
    p256.bignum_inv_p256 z x ⦃ r =>
      wordsNat r.val < p256 ∧ (wordsNat x.val % p256 = 0 → wordsNat r.val = 0) ∧
      (wordsNat x.val % p256 ≠ 0 → wordsNat x.val * wordsNat r.val % p256 = 1) ⦄ := by
  unfold p256.bignum_inv_p256
  step as ⟨a, ha⟩
  step as ⟨m, hm⟩
  rw [wordsNat_P] at hm
  have h : eval256 a < 2 * eval256 m := by rw [hm]; exact (eval256_lt a).trans (by unfold p256; decide)
  step with reduce_spec a m h as ⟨b, hb⟩
  rw [ha, hm] at hb
  step with fe_to_mont_spec b (by rw [hb]; exact Nat.mod_lt _ p256_prime.pos) as ⟨c, hc⟩
  have he : Encoded c (wordsNat x.val : ZMod p256) := by
    refine ⟨by rw [hc]; exact Nat.mod_lt _ p256_prime.pos, ?_⟩
    rw [hc, hb, Nat.mul_mod_mod, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  step with fe_invert_spec he as ⟨d, hd⟩
  step with fe_from_mont_spec d hd.bound as ⟨e, he'⟩
  step as ⟨r, hr⟩
  rw [hr, he', hd.decoded pInv]
  exact inverse_spec _

end rind.armv7.nist
