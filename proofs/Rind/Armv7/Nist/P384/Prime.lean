module
public import Rind.Armv7.Nist.Columns
public import Rind.Armv7.Nist.P384.Montgomery
import Mathlib.Tactic.LinearCombination
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! The sparse Montgomery reduction for p = B¹² − B⁴ − B³ + B − 1.
The signed column sum of the live suffix, shifted back to its place, is
the input plus a known bounded multiple of the prime. -/

namespace rind.armv7.nist.P384
open low.generic.limb32
open columns hiding Cols
set_option exponentiation.threshold 768

private abbrev Cols := Std.Array I64 24#usize

private theorem init (t : Std.Array U32 24#usize) :
    p384_mul.reduce_p_loop0 ⟨0#usize, 24#usize⟩ t (Array.repeat 24#usize 0#i64)
      ⦃ a => bounded a 1 ∧ value a.val = limbsNat t.val ⦄ := by
  unfold p384_mul.reduce_p_loop0
  apply loop.spec_decr_nat (fun q => 24 - q.1.start.val)
    (fun q => q.1.end.val = 24 ∧ q.1.start.val ≤ 24 ∧
      ∀ k < q.1.start.val, q.2.val[k]!.val = (t.val[k]!.val : ℤ))
  · rintro ⟨it, a⟩ ⟨he, hs, h⟩
    simp only at he hs h ⊢
    unfold p384_mul.reduce_p_loop0.body
    step as ⟨o, it', ho, he'⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      step as ⟨x, hx⟩
      step with widen x as ⟨v, hv⟩
      step as ⟨r, hr⟩
      refine ⟨by rw [he', he], by omega, ?_, by omega⟩
      intro k hk
      rw [hr, Std.Array.set_val_eq, getElem!_pos _ k (by simp; omega), List.getElem_set]
      split
      · subst k
        rw [hv, hx, ← getElem!_pos]
      · rw [← getElem!_pos, h k (by omega)]
    · obtain ⟨rfl, -⟩ := ho
      rw [show it.start.val = 24 by omega] at h
      rw [WP.spec_ok]
      constructor
      · intro k hk
        rw [h k hk]
        have hx : t.val[k]!.val < 2 ^ 32 := t.val[k]!.hBounds
        unfold B
        omega
      · apply of_words
        apply List.ext_getElem (by simp)
        intro k hk _
        rw [List.getElem_map, List.getElem_map, ← getElem!_pos, ← getElem!_pos]
        exact h k (by simp at hk; omega)
  · simp

private def live (t : Nat) (a : Cols) (i : Nat) : Prop :=
  bounded a (1 + 5 * i) ∧ ∃ q : ℤ, 0 ≤ q ∧ q < B ^ i ∧
    B ^ i * value (a.val.drop i) = t + q * p384

private theorem advance (t : Nat) (i : Nat) (a r : Cols) (hi : i < 12)
    (ha : live t a i) (hb : bounded r (1 + 5 * i + 2 + 1 + 1 + 1))
    (m s : ℤ) (hm : 0 ≤ m ∧ m < B) (hs : a.val[i]!.val = m + B * s)
    (hr : value (r.val.drop (i + 1)) = value (a.val.drop (i + 1)) +
      B ^ 0 * (s + m) + B ^ 2 * (-m) + B ^ 3 * (-m) + B ^ 11 * m) :
    live t r (i + 1) := by
  obtain ⟨-, q, hq, hq', he⟩ := ha
  have hb' : (1 + 5 * ((i + 1 : Nat) : ℤ)) = 1 + 5 * (i : ℤ) + 2 + 1 + 1 + 1 := by omega
  refine ⟨hb' ▸ hb, q + B ^ i * m, add_nonneg hq (mul_nonneg (by unfold B; positivity) hm.1), ?_, ?_⟩
  · rw [pow_succ]
    have := mul_le_mul_of_nonneg_left (show m + 1 ≤ B by omega) (show 0 ≤ B ^ i by unfold B; positivity)
    rw [mul_add, mul_one] at this
    omega
  · rw [List.drop_eq_getElem_cons (show i < a.val.length by simp; omega), value, ← getElem!_pos, hs] at he
    rw [hr, pow_succ]
    have prime : (p384 : ℤ) = B ^ 12 - B ^ 4 - B ^ 3 + B - 1 := by unfold p384 B; decide
    rw [prime] at he ⊢
    linear_combination he

set_option maxHeartbeats 1000000 in
private theorem eliminate (t : Nat) (a : Cols) (ha : bounded a 1) (ht : value a.val = t) :
    p384_mul.reduce_p_loop1 ⟨0#usize, 12#usize⟩ a ⦃ r => live t r 12 ⦄ := by
  unfold p384_mul.reduce_p_loop1
  apply loop.spec_decr_nat (fun q => 12 - q.1.start.val)
    (fun q => q.1.end.val = 12 ∧ q.1.start.val ≤ 12 ∧ live t q.2 q.1.start.val)
  · rintro ⟨it, u⟩ ⟨he, hs, hu⟩
    simp only at he hs hu ⊢
    unfold p384_mul.reduce_p_loop1.body
    step as ⟨o, it', ho, he'⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      have hi : it.start.val < 12 := by omega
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
      step as ⟨k4, hk4⟩
      step as ⟨x4, hx4⟩
      step as ⟨u4, hu4⟩
      step as ⟨k12, hk12⟩
      step as ⟨x12, hx12⟩
      step as ⟨u12, hu12⟩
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
      have hsum : (core.num.I64.wrapping_add x1 s).val = x1.val + s.val := by
        have hx1' := hu.1 k1.val (by simp; omega)
        rw [← getElem!_pos] at hx1
        rw [← hx1] at hx1'
        rw [core.num.I64.wrapping_add_val_eq]
        apply Int.bmod_eq_of_le <;> unfold B at hx1' hsb <;> norm_num <;> omega
      obtain ⟨b1, v1⟩ := update u u1 (it.start.val + 1) 0 k1 x1 _ (s.val + m.val) _ 2
        (by omega) (by simp; omega) (by rw [hx1, ← getElem!_pos]) hu1 hu.1 (by omega) (by unfold B at hsb hm'' ⊢; omega)
        (by rw [core.num.I64.wrapping_add_val_eq, hsum, add_assoc])
      obtain ⟨b3, v3⟩ := update u1 u3 (it.start.val + 1) 2 k3 x3 _ (-m.val) _ 1
        (by omega) (by simp; omega) (by rw [hx3, ← getElem!_pos]) hu3 b1 (by omega) (by simp; omega)
        (by rw [core.num.I64.wrapping_sub_val_eq, sub_eq_add_neg])
      obtain ⟨b4, v4⟩ := update u3 u4 (it.start.val + 1) 3 k4 x4 _ (-m.val) _ 1
        (by omega) (by simp; omega) (by rw [hx4, ← getElem!_pos]) hu4 b3 (by omega) (by simp; omega)
        (by rw [core.num.I64.wrapping_sub_val_eq, sub_eq_add_neg])
      obtain ⟨b12, v12⟩ := update u4 u12 (it.start.val + 1) 11 k12 x12 _ m.val _ 1
        (by omega) (by simp; omega) (by rw [hx12, ← getElem!_pos]) hu12 b4 (by omega) (by simpa using hm'')
        (core.num.I64.wrapping_add_val_eq _ _)
      rw [hst]
      apply advance t _ u u12 hi hu b12 m.val s.val hm'
      · rw [getElem!_pos u.val _ (by simp; omega), ← hx, hm, hs']
        exact (Int.emod_add_mul_ediv x.val B).symm
      · rw [v12, v4, v3, v1]
    · obtain ⟨rfl, -⟩ := ho
      rw [show it.start.val = 12 by omega] at hu
      exact (WP.spec_ok _).mpr hu
  · simp only [live]
    exact ⟨rfl, by simp, by simpa, 0, by simp, by simp, by simpa⟩

private theorem normalize (a : Cols) (ha : bounded a 61) :
    p384_mul.reduce_p_loop2 ⟨0#usize, 12#usize⟩ a (Array.repeat 12#usize 0#u32) 0#i64
      ⦃ r => (eval384 r.1 : ℤ) + B ^ 12 * r.2.val = value (a.val.drop 12) ⦄ := by
  unfold p384_mul.reduce_p_loop2
  apply loop.spec_decr_nat (fun q => 12 - q.1.start.val)
    (fun q => q.1.end.val = 12 ∧ q.1.start.val ≤ 12 ∧ -B ≤ q.2.2.val ∧ q.2.2.val ≤ B ∧
      (limbPrefix q.2.1.val q.1.start.val : ℤ) + B ^ q.1.start.val *
        (q.2.2.val + value (a.val.drop (q.1.start.val + 12))) = value (a.val.drop 12))
  · rintro ⟨it, r, c⟩ ⟨he, hs, hc1, hc2, h⟩
    simp only at he hs hc1 hc2 h ⊢
    unfold p384_mul.reduce_p_loop2.body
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
        show it.start.val + 1 + 12 = k.val + 1 by omega, pow_succ B it.start.val]
      push_cast
      rw [columns.low, heq, hc]
      unfold B at h ⊢
      linear_combination h + (2 ^ 32 : ℤ) ^ it.start.val * Int.emod_add_mul_ediv (y.val + c.val) (2 ^ 32)
    · obtain ⟨rfl, -⟩ := ho
      rw [show it.start.val = 12 by omega, List.drop_eq_nil_of_le (by simp), value, add_zero] at h
      unfold limbPrefix at h
      rw [List.take_of_length_le (by simp)] at h
      exact (WP.spec_ok _).mpr h
  · simp [limbPrefix, B]

/-- The high carry is a bit, even though intermediate carries may be
negative. Convert it to an unsigned word only after bounding the quotient. -/
theorem reduce_p_spec (t : Std.Array U32 24#usize) (ht : limbsNat t.val < 2 ^ 384 * p384) :
    p384_mul.reduce_p t ⦃ r => eval384 r = p384RInv * limbsNat t.val % p384 ⦄ := by
  unfold p384_mul.reduce_p
  step with init t as ⟨a, hb, ha⟩
  step with eliminate _ a hb ha as ⟨u, hu⟩
  obtain ⟨hb', q, hq, hq', he⟩ := hu
  step with normalize u hb' as ⟨x, c, hc⟩
  simp only [lift, bind_ok]
  step as ⟨m, hm⟩
  rw [wordsNat_P] at hm
  rw [← hc] at he
  have hx := eval384_lt x
  have hc' : 0 ≤ c.val ∧ c.val ≤ 1 := by
    unfold B at he hq'
    unfold p384 at ht he
    omega
  have heq : 2 ^ 384 * (eval384 x + 2 ^ 384 * (IScalar.hcast .U32 c).val) =
      limbsNat t.val + q.toNat * eval384 m := by
    rw [hm]
    zify
    rw [columns.low, Int.emod_eq_of_lt hc'.1 (by unfold B; omega), Int.toNat_of_nonneg hq]
    exact he
  apply WP.spec_mono (mont_finish _ _ _ _ q.toNat (by rwa [hm]) (by unfold B at hq'; omega) heq)
  intro r hr
  rw [hm] at hr
  exact hr p384RInv (by rw [p384RInv_spec.2]; unfold p384; decide)

@[step]
theorem fe_mul_spec (x y : Limbs384) (hx : eval384 x < p384) (hy : eval384 y < p384) :
    p384_mul.fe_mul x y ⦃ r => eval384 r = p384RInv * eval384 x * eval384 y % p384 ⦄ := by
  unfold p384_mul.fe_mul
  step as ⟨a, ha⟩
  step with reduce_p_spec a (by rw [ha]; exact mul_bound (by unfold p384; decide) hx hy) as ⟨r, hr⟩
  rw [hr, ha, Nat.mul_assoc]

@[step]
theorem fe_sqr_spec (x : Limbs384) (hx : eval384 x < p384) :
    p384_mul.fe_sqr x ⦃ r => eval384 r = p384RInv * eval384 x ^ 2 % p384 ⦄ := by
  unfold p384_mul.fe_sqr
  step as ⟨a, ha⟩
  step with reduce_p_spec a (by rw [ha, sq]; exact mul_bound (by unfold p384; decide) hx hx) as ⟨r, hr⟩
  rw [hr, ha]

end rind.armv7.nist.P384
