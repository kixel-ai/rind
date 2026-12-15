module
public import Rind.Armv7.Nist.P521.Invert
public import Rind.Armv7.Nist.P521.Normalize
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! The nine-word field interface. The inversion input may fill all
576 bits, so it must be folded before the first field multiplication. -/

namespace rind.armv7.nist.P521
open low.generic.limb32
set_option exponentiation.threshold 768

private theorem small (x : Nat) (hx : x ≤ p521) : x % 2 ^ 521 = x :=
  Nat.mod_eq_of_lt (by unfold p521 at hx; omega)

@[step]
theorem bignum_mul_p521_spec (z x y : Words) :
    p521.bignum_mul_p521 z x y ⦃ r => wordsNat x.val < p521 → wordsNat y.val < p521 →
      wordsNat r.val = wordsNat x.val * wordsNat y.val % p521 ⦄ := by
  unfold p521.bignum_mul_p521
  step with fe_spec x as ⟨a, ha⟩
  step with fe_spec y as ⟨b, hb⟩
  step with fe_mul ha hb as ⟨c, hc⟩
  apply WP.spec_mono (words_spec hc)
  intro r hr hx hy
  rw [hr, small _ hx.le, small _ hy.le, ← Nat.cast_mul, ZMod.val_natCast]

@[step]
theorem bignum_sqr_p521_spec (z x : Words) :
    p521.bignum_sqr_p521 z x ⦃ r => wordsNat x.val < p521 →
      wordsNat r.val = wordsNat x.val ^ 2 % p521 ⦄ := by
  unfold p521.bignum_sqr_p521
  step with fe_spec x as ⟨a, ha⟩
  step with fe_sqr ha as ⟨c, hc⟩
  apply WP.spec_mono (words_spec hc)
  intro r hr hx
  rw [hr, small _ hx.le, ← Nat.cast_pow, ZMod.val_natCast]

@[step]
theorem bignum_add_p521_spec (z x y : Words) :
    p521.bignum_add_p521 z x y ⦃ r => wordsNat x.val < p521 → wordsNat y.val < p521 →
      wordsNat r.val = (wordsNat x.val + wordsNat y.val) % p521 ⦄ := by
  unfold p521.bignum_add_p521
  step with fe_spec x as ⟨a, ha⟩
  step with fe_spec y as ⟨b, hb⟩
  step with fe_add ha hb as ⟨c, hc⟩
  apply WP.spec_mono (words_spec hc)
  intro r hr hx hy
  rw [hr, small _ hx.le, small _ hy.le, ← Nat.cast_add, ZMod.val_natCast]

@[step]
theorem bignum_neg_p521_spec (z x : Words) :
    p521.bignum_neg_p521 z x ⦃ r => wordsNat x.val ≤ p521 →
      wordsNat r.val = (p521 - wordsNat x.val) % p521 ⦄ := by
  unfold p521.bignum_neg_p521
  step with fe_spec x as ⟨a, ha⟩
  step with fe_opp ha as ⟨c, hc⟩
  apply WP.spec_mono (words_spec hc)
  intro r hr hx
  rw [hr, small _ hx, ← ZMod.val_natCast p521 (p521 - wordsNat x.val), Nat.cast_sub hx,
    ZMod.natCast_self, zero_sub]

theorem inv_full (z x : Words) :
    p521.bignum_inv_p521 z x ⦃ r => wordsNat r.val = ((wordsNat x.val : ZMod p521)⁻¹).val ⦄ := by
  unfold p521.bignum_inv_p521
  obtain ⟨hh, hl, hx⟩ := high_low x
  step as ⟨v, hv⟩
  simp only [lift, bind_ok]
  step as ⟨l, he⟩
  step as ⟨h, hf, _⟩
  have el : wordsNat l.val = wordsNat (x.val.set 8 (x.val[8]! &&& 511#u64)) := by
    rw [he, Std.Array.set_val_eq, show (8#usize).val = 8 by rfl, hv, ← getElem!_pos]
  have eh : h.val = x.val[8]!.val / 2 ^ 9 := by
    rw [hf, Nat.shiftRight_eq_div_pow, hv, ← getElem!_pos]
  step with fe_bounded l (by rw [el]; exact hl) as ⟨a, ha⟩
  rw [el] at ha
  let high := Array.make 9#usize [h, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64]
  have hhigh : wordsNat high.val = h.val := by simp [high, Array.make, wordsNat, Nat.ofDigits]
  step with fe_bounded high (by rw [hhigh, eh]; omega) as ⟨b, hb⟩
  rw [hhigh, eh] at hb
  step with fe_add ha hb as ⟨c, hc⟩
  step with fe_invert_spec hc as ⟨d, hd⟩
  apply WP.spec_mono (words_spec hd)
  intro r hr
  rw [hr, fold_field, ← hx]

@[step]
theorem bignum_inv_p521_spec (z x : Words) :
    p521.bignum_inv_p521 z x ⦃ r => wordsNat x.val < p521 →
      wordsNat r.val = rind.spec.nist.inv p521 (wordsNat x.val) ⦄ := by
  apply WP.spec_mono (inv_full z x)
  intro r hr hx
  simpa only [ZMod.val_natCast_of_lt hx] using
    hr.trans (rind.spec.nist.inv_val (wordsNat x.val : ZMod p521)).symm

end rind.armv7.nist.P521
