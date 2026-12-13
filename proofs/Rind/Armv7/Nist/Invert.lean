module
public import Rind.Armv7.Nist.Encoded
import Rind.VgNist
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow rind.spec

/-! The field addition chain. Keep the exponent symbolic between steps,
then check the final exponent against the modulus in the kernel. -/

namespace rind.armv7.nist
open low.generic.limb32

/-- Field and scalar inversion use the same repeated-squaring loop. -/
theorem squares {m : Nat} (s : Limbs → Result Limbs)
    (hs : ∀ {x : Limbs} {a : ZMod m}, Encoded x a → s x ⦃ r => Encoded r (a ^ 2) ⦄)
    {x : Limbs} {a : ZMod m} (hx : Encoded x a) (n : Usize) :
    loop (fun (it, r) => do
      let (o, it') ← core.iter.range.IteratorRange.next core.iter.range.StepUsize it
      match o with
      | none => ok (done r)
      | some _ => do
        let r' ← s r
        ok (cont (it', r')))
      (⟨0#usize, n⟩, x) ⦃ r => Encoded r (a ^ (2 ^ n.val : Nat)) ⦄ := by
  apply loop.spec_decr_nat (fun q => n.val - q.1.start.val)
    (fun q => q.1.end.val = n.val ∧ q.1.start.val ≤ n.val ∧ Encoded q.2 (a ^ (2 ^ q.1.start.val : Nat)))
  · rintro ⟨it, r⟩ ⟨he, hb, hr⟩
    simp only at he hb hr ⊢
    step as ⟨o, it', ho, he'⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      step with hs hr as ⟨r', hr'⟩
      refine ⟨by rw [he', he], by omega, ?_, by omega⟩
      rw [hst, pow_succ, pow_mul]
      exact hr'
    · obtain ⟨rfl, -⟩ := ho
      rw [show it.start.val = n.val by omega] at hr
      exact (WP.spec_ok _).mpr hr
  · simp [hx]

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
  exact squares p256_mul.fe_sqr fe_sqr hx n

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

theorem inverse_spec {m : Nat} [Fact m.Prime] (x : Nat) :
    let r := ((x : ZMod m)⁻¹).val
    r < m ∧ (x % m = 0 → r = 0) ∧ (x % m ≠ 0 → x * r % m = 1) := by
  dsimp
  refine ⟨ZMod.val_lt _, ?_, ?_⟩
  · intro hx
    have h : (x : ZMod m) = 0 := by rwa [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
    simp [h]
  · intro hx
    have h : (x : ZMod m) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
    rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val, mul_inv_cancel₀ h, ZMod.val_one]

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
