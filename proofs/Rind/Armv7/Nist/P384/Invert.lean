module
public import Rind.Armv7.Nist.P384.Encoded
public import Rind.Armv7.Nist.Inverse
import Rind.VgNist
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow rind.spec

/-! The field addition chain. Keep the exponent symbolic between steps,
then check the final exponent against the modulus in the kernel. -/

namespace rind.armv7.nist.P384
open low.generic.limb32
set_option exponentiation.threshold 768

variable {x y : Limbs384} {a : ZMod p384} {i j : Nat}

private theorem fe_mul_pow (hx : Encoded x (a ^ i)) (hy : Encoded y (a ^ j)) :
    p384_mul.fe_mul x y ⦃ r => Encoded r (a ^ (i + j)) ⦄ := by
  rw [pow_add]
  exact fe_mul hx hy

private theorem fe_sqr_pow (hx : Encoded x (a ^ i)) :
    p384_mul.fe_sqr x ⦃ r => Encoded r (a ^ (i * 2)) ⦄ := by
  rw [pow_mul]
  exact fe_sqr hx

private theorem fe_sqr_n (hx : Encoded x (a ^ i)) (n : Usize) :
    p384.fe_invert.sqr_n x n ⦃ r => Encoded r (a ^ (i * 2 ^ n.val)) ⦄ := by
  rw [pow_mul]
  exact squares Encoded p384_mul.fe_sqr fe_sqr hx n

set_option maxRecDepth 4096 in
theorem fe_invert_spec (hx : Encoded x a) :
    p384.fe_invert x ⦃ r => Encoded r a⁻¹ ⦄ := by
  unfold p384.fe_invert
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
  step with fe_sqr_n h30 30#usize as ⟨_, s31⟩
  step with fe_mul_pow s31 h30 as ⟨_, h60⟩
  step with fe_sqr_n h60 60#usize as ⟨_, s60⟩
  step with fe_mul_pow s60 h60 as ⟨_, h120⟩
  step with fe_sqr_n h120 120#usize as ⟨_, s120⟩
  step with fe_mul_pow s120 h120 as ⟨_, h240⟩
  step with fe_sqr_n h240 15#usize as ⟨_, s240⟩
  step with fe_mul_pow s240 h15 as ⟨_, h255⟩
  step with fe_sqr_n h255 33#usize as ⟨_, s255⟩
  step with fe_mul_pow s255 h32 as ⟨_, r⟩
  step with fe_sqr_n r 94#usize as ⟨_, sr⟩
  step with fe_mul_pow sr h30 as ⟨_, r'⟩
  step with fe_sqr_n r' 2#usize as ⟨_, sr'⟩
  rw [← vgNist.pow_sub_two_eq_inv (by unfold p384; decide) a]
  have hh := fe_mul_pow sr' h
  norm_num [p384] at hh ⊢
  exact hh

@[step]
theorem bignum_inv_p384_spec (z x : Words) :
    p384.bignum_inv_p384 z x ⦃ r =>
      wordsNat r.val < p384 ∧ (wordsNat x.val % p384 = 0 → wordsNat r.val = 0) ∧
      (wordsNat x.val % p384 ≠ 0 → wordsNat x.val * wordsNat r.val % p384 = 1) ⦄ := by
  unfold p384.bignum_inv_p384
  step as ⟨a, ha⟩
  step as ⟨m, hm⟩
  rw [wordsNat_P] at hm
  have h : eval384 a < 2 * eval384 m := by rw [hm]; exact (eval384_lt a).trans (by unfold p384; decide)
  step with reduce_spec a m h as ⟨b, hb⟩
  rw [ha, hm] at hb
  step with fe_to_mont_spec b (by rw [hb]; exact Nat.mod_lt _ p384_prime.pos) as ⟨c, hc⟩
  have he : Encoded c (wordsNat x.val : ZMod p384) := by
    refine ⟨by rw [hc]; exact Nat.mod_lt _ p384_prime.pos, ?_⟩
    rw [hc, hb, Nat.mul_mod_mod, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  step with fe_invert_spec he as ⟨d, hd⟩
  step as ⟨e, he'⟩
  step with bignum_demont_p384_spec z e (by rw [he']; exact hd.bound) as ⟨r, hr⟩
  rw [hr, he', hd.decoded pInv]
  exact inverse_spec _

end rind.armv7.nist.P384
