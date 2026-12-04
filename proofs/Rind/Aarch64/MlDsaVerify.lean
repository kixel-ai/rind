import Rind.Aarch64.MlDsaExpand
import Rind.Aarch64.MlDsaHints
import Rind.Aarch64.MlDsaW1
import Rind.Aarch64.CtEqual

/-!
# ML-DSA's verification on aarch64

`verify_expanded` against FIPS 204's `ML-DSA.Verify_internal` (Algorithm 8)
from `μ` on: each row of `w'_Approx = NTT⁻¹(Â ẑ - ĉ t̂₁)`, through the
routines' Montgomery factors, which cancel, `UseHint`, `w1Encode`, and the
hash `c̃'` it compares with `c̃`.
-/

open Aeneas Aeneas.Std Result VG.Spec.MlDsa rind.spec rind.spec.mldsa

namespace rind.aarch64

namespace MlDsaVerify

open MlKemCoding MlDsaRoutines MlDsaPack MlDsaBall MlDsaExpand

/-! ## `sub` and `mldsa_reduce` -/

/-- `sub` subtracts coefficientwise, for coefficients at most `q - 1` in
magnitude. -/
theorem sub_spec (a b : Coeffs) (ha : ∀ i < 256, |(a.val[i]!).val| ≤ 8380416)
    (hb : ∀ i < 256, |(b.val[i]!).val| ≤ 8380416) :
    mid.mldsa.sub a b ⦃ r => ∀ i < 256, (r.val[i]!).val = (a.val[i]!).val - (b.val[i]!).val ⦄ := by
  unfold mid.mldsa.sub mid.mldsa.sub_loop
  simp only [mid.mldsa.N]
  apply range_loop' (σ := Coeffs × Coeffs) 256
    (fun t (g : Coeffs × Coeffs) => g.2 = b ∧
      (∀ i < t, (g.1.val[i]!).val = (a.val[i]!).val - (b.val[i]!).val) ∧
      ∀ i, t ≤ i → g.1.val[i]! = a.val[i]!) _ _ _
    { start := 0#usize, «end» := 256#usize } (a, b) rfl (by simp)
    ⟨rfl, fun i hi => by simp at hi, fun _ _ => rfl⟩
  rintro it ⟨g, b'⟩ he' hs' ⟨rfl, hinv, hrest⟩
  simp only at hb hinv hrest
  unfold mid.mldsa.sub_loop.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hgl : g.val.length = 256 := g.property
    step*
    have hgs : g.val[it.start.val]! = a.val[it.start.val]! := hrest _ le_rfl
    refine ⟨by rw [he1]; exact he', hst, by omega, fun i hi => ?_, fun i hi => ?_⟩
    · rw [a1_post, Std.Array.set_val_eq, list_set_getElem! _ _ _ (by omega)]
      by_cases hie : it.start.val = i
      · subst hie
        have h1 := abs_le.mp (ha it.start.val (by omega))
        have h2 := abs_le.mp (hb it.start.val (by omega))
        rw [ite_eq_left rfl, i2_post, core.num.I32.wrapping_sub_val_eq, i_post, i1_post,
          ← getElem!_pos g.val _ (by omega), ← getElem!_pos b'.val _ (by have : b'.val.length = 256 := b'.property; omega), hgs]
        generalize (a.val[it.start.val]!).val = x at h1 ⊢
        generalize (b'.val[it.start.val]!).val = y at h2 ⊢
        exact Int.bmod_eq_of_le (by simp; omega) (by simp; omega)
      · rw [ite_eq_right hie]
        exact hinv i (by omega)
    · rw [a1_post, Std.Array.set_val_eq, list_set_getElem! _ _ _ (by omega), ite_eq_right (by omega)]
      exact hrest i (by omega)
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    intro i hi
    exact hinv i (by omega)

/-- A value of `i32`'s range, reduced as `i32` arithmetic wraps. -/
theorem bmod32 (v : ℤ) (h1 : -2147483648 ≤ v) (h2 : v < 2147483648) : v.bmod (2 ^ 32) = v :=
  Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)

/-- The generic `mldsa_reduce` keeps each coefficient modulo `q` and brings it
within `q - 1` in magnitude, for coefficients at most `2 ^ 24` in magnitude. -/
theorem reduce_spec (a : Coeffs) (ha : ∀ i < 256, |(a.val[i]!).val| ≤ 2 ^ 24) :
    low.generic.mldsa_poly.mldsa_reduce a ⦃ r => ∀ i < 256,
      (r.val[i]!).val ≡ (a.val[i]!).val [ZMOD 8380417] ∧ |(r.val[i]!).val| ≤ 8380416 ⦄ := by
  unfold low.generic.mldsa_poly.mldsa_reduce low.generic.mldsa_poly.mldsa_reduce_loop
  have hal : a.val.length = 256 := a.property
  simp only [lift, bind_ok]
  apply range_loop' (σ := Coeffs) 256
    (fun t (g : Coeffs) =>
      (∀ i < t, (g.val[i]!).val ≡ (a.val[i]!).val [ZMOD 8380417] ∧ |(g.val[i]!).val| ≤ 8380416) ∧
      ∀ i, t ≤ i → g.val[i]! = a.val[i]!) _ _ _
    { start := 0#usize, «end» := _ } a (by simp) (by simp)
    ⟨fun i hi => by simp at hi, fun _ _ => rfl⟩
  rintro it g he' hs' ⟨hinv, hrest⟩
  unfold low.generic.mldsa_poly.mldsa_reduce_loop.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hgl : g.val.length = 256 := g.property
    step*
    have hj : it.start.val < 256 := by omega
    have hx : i.val = (a.val[it.start.val]!).val := by
      rw [i_post, ← getElem!_pos g.val _ (by omega), hrest _ le_rfl]
    have hxb := abs_le.mp (ha _ hj)
    generalize hxa : (a.val[it.start.val]!).val = x at hx hxb
    have hi1 : i1.val = 2 ^ 22 := by
      rw [i1_post]
      simp only [I32.size, I32.numBits, IScalarTy.numBits, Int.shiftLeft_eq]
      decide
    have hi2 : i2.val = x + 2 ^ 22 := by
      rw [i2_post, core.num.I32.wrapping_add_val_eq, hx, hi1]
      exact bmod32 _ (by omega) (by omega)
    have ht : t.val = (x + 2 ^ 22) / 2 ^ 23 := by
      rw [t_post, hi2, Int.shiftRight_eq_div_pow]
      rfl
    have htb : -2 ≤ t.val ∧ t.val ≤ 2 := by rw [ht]; omega
    have hQ : low.generic.mldsa_poly.Q.val = 8380417 := by rw [q_eq]; rfl
    have hi3 : i3.val = t.val * 8380417 := by
      rw [i3_post, core.num.I32.wrapping_mul_val_eq, hQ]
      exact bmod32 _ (by omega) (by omega)
    have hi4 : i4.val = x - t.val * 8380417 := by
      rw [i4_post, core.num.I32.wrapping_sub_val_eq, hx, hi3]
      exact bmod32 _ (by omega) (by omega)
    refine ⟨by rw [he1]; exact he', hst, hj, fun k hk => ?_, fun k hk => ?_⟩
    · rw [a1_post, Std.Array.set_val_eq, list_set_getElem! _ _ _ (by omega)]
      by_cases hke : it.start.val = k
      · subst hke
        rw [ite_eq_left rfl, hi4, hxa]
        exact ⟨Int.modEq_iff_dvd.mpr ⟨t.val, by ring⟩, abs_le.mpr ⟨by rw [ht]; omega, by rw [ht]; omega⟩⟩
      · rw [ite_eq_right hke]
        exact hinv k (by omega)
    · rw [a1_post, Std.Array.set_val_eq, list_set_getElem! _ _ _ (by omega), ite_eq_right (by omega)]
      exact hrest k (by omega)
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    intro i hi
    exact hinv i (by omega)

end MlDsaVerify

end rind.aarch64
