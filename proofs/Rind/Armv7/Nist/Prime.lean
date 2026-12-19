module
public import Rind.Armv7.Nist.Columns
public import Rind.Armv7.Nist.Montgomery
import Mathlib.Tactic.LinearCombination
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! The sparse Montgomery reduction for p = B⁸ − B⁷ + B⁶ + B³ − 1.
The signed column sum of the live suffix, shifted back to its place, is
the input plus a known bounded multiple of the prime. -/

namespace rind.armv7.nist
open low.generic.limb32 columns

private def live (t : Nat) (a : Cols) (i : Nat) : Prop :=
  bounded a (1 + 5 * i) ∧ ∃ q : ℤ, 0 ≤ q ∧ q < B ^ i ∧
    B ^ i * value (a.val.drop i) = t + q * p256

private theorem advance (t : Nat) (i : Nat) (a r : Cols) (hi : i < 8)
    (ha : live t a i) (hb : bounded r (1 + 5 * i + 1 + 1 + 1 + 1 + 1))
    (m s : ℤ) (hm : 0 ≤ m ∧ m < B) (hs : a.val[i]!.val = m + B * s)
    (hr : value (r.val.drop (i + 1)) = value (a.val.drop (i + 1)) +
      B ^ 0 * s + B ^ 2 * m + B ^ 5 * m + B ^ 6 * (-m) + B ^ 7 * m) :
    live t r (i + 1) := by
  obtain ⟨-, q, hq, hq', he⟩ := ha
  have hb' : (1 + 5 * ((i + 1 : Nat) : ℤ)) = 1 + 5 * (i : ℤ) + 1 + 1 + 1 + 1 + 1 := by omega
  refine ⟨hb' ▸ hb, q + B ^ i * m, add_nonneg hq (mul_nonneg (by unfold B; positivity) hm.1), ?_, ?_⟩
  · rw [pow_succ]
    have := mul_le_mul_of_nonneg_left (show m + 1 ≤ B by omega) (show 0 ≤ B ^ i by unfold B; positivity)
    rw [mul_add, mul_one] at this
    omega
  · rw [List.drop_eq_getElem_cons (show i < a.val.length by simp; omega), value, ← getElem!_pos, hs] at he
    rw [hr, pow_succ]
    have prime : (p256 : ℤ) = B ^ 8 - B ^ 7 + B ^ 6 + B ^ 3 - 1 := by unfold p256 B; decide
    rw [prime] at he ⊢
    linear_combination he

set_option maxHeartbeats 1000000 in
private theorem eliminate (t : Nat) (a : Cols) (ha : bounded a 1) (ht : value a.val = t) :
    p256_mul.reduce_p_loop1 ⟨0#usize, 8#usize⟩ a ⦃ r => live t r 8 ⦄ := by
  unfold p256_mul.reduce_p_loop1
  apply loop.spec_decr_nat (fun q => 8 - q.1.start.val)
    (fun q => q.1.end.val = 8 ∧ q.1.start.val ≤ 8 ∧ live t q.2 q.1.start.val)
  · rintro ⟨it, u⟩ ⟨he, hs, hu⟩
    simp only at he hs hu ⊢
    unfold p256_mul.reduce_p_loop1.body
    step as ⟨o, it', ho, he'⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      have hi : it.start.val < 8 := by omega
      step as ⟨x, hx⟩
      simp only [lift, bind_ok]
      step with widen _ as ⟨m, hm⟩
      step as ⟨k1, hk1⟩
      step as ⟨x1, hx1⟩
      step as ⟨s, hs', _⟩
      step as ⟨u1, hu1⟩
      step as ⟨k3, hk3⟩
      step as ⟨x3, hx3⟩
      step as ⟨u3, hu3⟩
      step as ⟨k6, hk6⟩
      step as ⟨x6, hx6⟩
      step as ⟨u6, hu6⟩
      step as ⟨k7, hk7⟩
      step as ⟨x7, hx7⟩
      step as ⟨u7, hu7⟩
      step as ⟨k8, hk8⟩
      step as ⟨x8, hx8⟩
      step as ⟨u8, hu8⟩
      refine ⟨by rw [he', he], by omega, ?_, by omega⟩
      rw [low] at hm
      rw [Int.shiftRight_eq_div_pow, Nat.cast_pow, Nat.cast_ofNat] at hs'
      have hm' : 0 ≤ m.val ∧ m.val < B := by rw [hm]; unfold B; omega
      have hm'' : -B ≤ m.val ∧ m.val ≤ B := by unfold B at hm' ⊢; omega
      have hsb : -B ≤ s.val ∧ s.val ≤ B := by
        have := hu.1 it.start.val (by simp; omega)
        rw [← getElem!_pos] at hx
        rw [← hx] at this
        unfold B at this ⊢
        omega
      obtain ⟨b1, v1⟩ := update u u1 (it.start.val + 1) 0 k1 x1 _ s.val _ 1
        (by omega) (by simp; omega) (by rw [hx1, ← getElem!_pos]) hu1 hu.1 (by omega) (by simpa using hsb)
        (core.num.I64.wrapping_add_val_eq _ _)
      obtain ⟨b3, v3⟩ := update u1 u3 (it.start.val + 1) 2 k3 x3 _ m.val _ 1
        (by omega) (by simp; omega) (by rw [hx3, ← getElem!_pos]) hu3 b1 (by omega) (by simpa using hm'')
        (core.num.I64.wrapping_add_val_eq _ _)
      obtain ⟨b6, v6⟩ := update u3 u6 (it.start.val + 1) 5 k6 x6 _ m.val _ 1
        (by omega) (by simp; omega) (by rw [hx6, ← getElem!_pos]) hu6 b3 (by omega) (by simpa using hm'')
        (core.num.I64.wrapping_add_val_eq _ _)
      obtain ⟨b7, v7⟩ := update u6 u7 (it.start.val + 1) 6 k7 x7 _ (-m.val) _ 1
        (by omega) (by simp; omega) (by rw [hx7, ← getElem!_pos]) hu7 b6 (by omega) (by simp; omega)
        (by rw [core.num.I64.wrapping_sub_val_eq, sub_eq_add_neg])
      obtain ⟨b8, v8⟩ := update u7 u8 (it.start.val + 1) 7 k8 x8 _ m.val _ 1
        (by omega) (by simp; omega) (by rw [hx8, ← getElem!_pos]) hu8 b7 (by omega) (by simpa using hm'')
        (core.num.I64.wrapping_add_val_eq _ _)
      rw [hst]
      apply advance t _ u u8 hi hu b8 m.val s.val hm'
      · rw [getElem!_pos u.val _ (by simp; omega), ← hx, hm, hs']
        exact (Int.emod_add_mul_ediv x.val B).symm
      · rw [v8, v7, v6, v3, v1]
    · obtain ⟨rfl, -⟩ := ho
      rw [show it.start.val = 8 by omega] at hu
      exact (WP.spec_ok _).mpr hu
  · simp only [live]
    exact ⟨rfl, by simp, by simpa, 0, by simp, by simp, by simpa⟩

private theorem normalize (a : Cols) (ha : bounded a 41) :
    p256_mul.reduce_p_loop2 ⟨0#usize, 8#usize⟩ a (Array.repeat 8#usize 0#u32) 0#i64
      ⦃ r => (eval256 r.1 : ℤ) + B ^ 8 * r.2.val = value (a.val.drop 8) ⦄ := by
  unfold p256_mul.reduce_p_loop2
  apply loop.spec_decr_nat (fun q => 8 - q.1.start.val)
    (fun q => q.1.end.val = 8 ∧ q.1.start.val ≤ 8 ∧ -B ≤ q.2.2.val ∧ q.2.2.val ≤ B ∧
      (limbPrefix q.2.1.val q.1.start.val : ℤ) + B ^ q.1.start.val *
        (q.2.2.val + value (a.val.drop (q.1.start.val + 8))) = value (a.val.drop 8))
  · rintro ⟨it, r, c⟩ ⟨he, hs, hc1, hc2, h⟩
    simp only at he hs hc1 hc2 h ⊢
    unfold p256_mul.reduce_p_loop2.body
    step as ⟨o, it', ho, he'⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      step as ⟨k, hk⟩
      step as ⟨y, hy⟩
      simp only [lift, bind_ok]
      step as ⟨r', hr⟩
      step as ⟨c', hc, _⟩
      have hb := ha k.val (by simp; omega)
      rw [← getElem!_pos] at hy
      rw [← hy] at hb
      have heq : (core.num.I64.wrapping_add y c).val = y.val + c.val := by
        rw [core.num.I64.wrapping_add_val_eq]
        apply Int.bmod_eq_of_le <;> unfold B at hb hc1 hc2 <;> norm_num <;> omega
      rw [heq, Int.shiftRight_eq_div_pow, Nat.cast_pow, Nat.cast_ofNat] at hc
      have hc' : -B ≤ c'.val ∧ c'.val ≤ B := by unfold B at hb hc1 hc2 ⊢; omega
      refine ⟨by rw [he', he], by omega, hc'.1, hc'.2, ?_, by omega⟩
      rw [← hk, List.drop_eq_getElem_cons (show k.val < a.val.length by simp; omega), value,
        ← getElem!_pos, ← hy] at h
      rw [hr, Std.Array.set_val_eq, hst, extend_set _ _ _ (by simp; omega),
        show it.start.val + 1 + 8 = k.val + 1 by omega, pow_succ B it.start.val]
      push_cast
      rw [columns.low, heq, hc]
      unfold B at h ⊢
      linear_combination h + (2 ^ 32 : ℤ) ^ it.start.val * Int.emod_add_mul_ediv (y.val + c.val) (2 ^ 32)
    · obtain ⟨rfl, -⟩ := ho
      rw [show it.start.val = 8 by omega, List.drop_eq_nil_of_le (by simp), value, add_zero] at h
      unfold limbPrefix at h
      rw [List.take_of_length_le (by simp)] at h
      exact (WP.spec_ok _).mpr h
  · simp [limbPrefix, B]

/-- The high carry is a bit, even though intermediate carries may be
negative. Convert it to an unsigned word only after bounding the quotient. -/
theorem reduce_p_spec (t : Std.Array U32 16#usize) (ht : limbsNat t.val < 2 ^ 256 * p256) :
    p256_mul.reduce_p t ⦃ r => eval256 r = p256RInv * limbsNat t.val % p256 ⦄ := by
  unfold p256_mul.reduce_p
  step with columns.init t as ⟨a, hb, ha⟩
  step with eliminate _ a hb ha as ⟨u, hu⟩
  obtain ⟨hb', q, hq, hq', he⟩ := hu
  step with normalize u hb' as ⟨x, c, hc⟩
  simp only [lift, bind_ok]
  step as ⟨m, hm⟩
  rw [wordsNat_P] at hm
  rw [← hc] at he
  have hx := eval256_lt x
  have hc' : 0 ≤ c.val ∧ c.val ≤ 1 := by
    unfold B at he hq'
    unfold p256 at ht he
    omega
  have heq : 2 ^ 256 * (eval256 x + 2 ^ 256 * (IScalar.hcast .U32 c).val) =
      limbsNat t.val + q.toNat * eval256 m := by
    rw [hm]
    zify
    rw [columns.low, Int.emod_eq_of_lt hc'.1 (by unfold B; omega), Int.toNat_of_nonneg hq]
    exact he
  apply WP.spec_mono (mont_finish _ _ _ _ q.toNat (by rwa [hm]) (by unfold B at hq'; omega) heq)
  intro r hr
  rw [hm] at hr
  exact hr p256RInv (by rw [p256RInv_spec.2]; unfold p256; decide)

@[step]
theorem fe_mul_spec (x y : Limbs) (hx : eval256 x < p256) (hy : eval256 y < p256) :
    p256_mul.fe_mul x y ⦃ r => eval256 r = p256RInv * eval256 x * eval256 y % p256 ⦄ := by
  unfold p256_mul.fe_mul
  step as ⟨a, ha⟩
  step with reduce_p_spec a (by rw [ha]; exact mul_bound (by unfold p256; decide) hx hy) as ⟨r, hr⟩
  rw [hr, ha, Nat.mul_assoc]

@[step]
theorem fe_sqr_spec (x : Limbs) (hx : eval256 x < p256) :
    p256_mul.fe_sqr x ⦃ r => eval256 r = p256RInv * eval256 x ^ 2 % p256 ⦄ := by
  unfold p256_mul.fe_sqr
  step as ⟨a, ha⟩
  step with reduce_p_spec a (by rw [ha, sq]; exact mul_bound (by unfold p256; decide) hx hx) as ⟨r, hr⟩
  rw [hr, ha]

end rind.armv7.nist
