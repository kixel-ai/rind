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
open rind.spec.s2n.mldsa Fin.CommRing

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

/-! ## A row of `w'_Approx`, in `R_q` -/

/-- Row `i` of `NTT⁻¹(Â ẑ - ĉ t̂₁)`, from row `i` of `Â`, `ẑ`, `ĉ`, and
`t̂₁[i]`. -/
def wApprox (Arow zHat : List Poly) (cHat t1i : Poly) : Poly :=
  nttInv (sub ((List.zipWith multiplyNTT Arow zHat).foldl add zero) (multiplyNTT cHat t1i))

theorem zipWith_get (f : Zq → Zq → Zq) (a b : Poly) (j : ℕ) (hj : j < 256) :
    (Vector.zipWith f a b)[j]! = f a[j]! b[j]! := by
  rw [getElem!_pos _ j hj, getElem!_pos a j hj, getElem!_pos b j hj]
  simp

theorem foldl_add_get (j : ℕ) (hj : j < 256) :
    ∀ (ps : List Poly) (acc : Poly), (ps.foldl add acc)[j]! = acc[j]! + (ps.map (·[j]!)).sum
  | [], acc => by simp
  | p :: ps, acc => by
    rw [List.foldl_cons, foldl_add_get j hj ps, add, zipWith_get _ _ _ j hj]
    simp [add_assoc]

theorem sum_zipWith_range {α β : Type} [Inhabited α] [Inhabited β] (f : α → β → Zq) :
    ∀ (l1 : List α) (l2 : List β), l1.length = l2.length →
      (List.zipWith f l1 l2).sum = ∑ m ∈ Finset.range l1.length, f l1[m]! l2[m]!
  | [], [], _ => by simp
  | x :: l1, y :: l2, h => by
    rw [List.zipWith_cons_cons, List.sum_cons, sum_zipWith_range f l1 l2 (by simpa using h),
      List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

theorem zero_get (j : ℕ) (hj : j < 256) : zero[j]! = 0 := by
  rw [getElem!_pos _ j hj]
  simp [zero]

/-- Coefficient `j` of row `i` of `Â ẑ - ĉ t̂₁`. -/
theorem wHat_get (Arow zHat : List Poly) (cHat t1i : Poly) (hl : Arow.length = zHat.length)
    (j : ℕ) (hj : j < 256) :
    (sub ((List.zipWith multiplyNTT Arow zHat).foldl add zero) (multiplyNTT cHat t1i))[j]! =
      (∑ m ∈ Finset.range Arow.length, ((Arow[m]!)[j]! : Zq) * (zHat[m]!)[j]!) - cHat[j]! * t1i[j]! := by
  rw [sub, zipWith_get _ _ _ j hj, foldl_add_get j hj, zero_get j hj, zero_add, multiplyNTT,
    zipWith_get _ _ _ j hj, List.map_zipWith]
  simp only [multiplyNTT]
  rw [sum_zipWith_range _ _ _ hl]
  refine congrArg (· - _) (Finset.sum_congr rfl fun m _ => ?_)
  exact zipWith_get _ _ _ j hj

/-- `NTT⁻¹` of a polynomial `2 ^ -32` times another, times `2 ^ 32`, is
`NTT⁻¹` of the other. -/
theorem nttInv_scale (g w : Poly) (h : ∀ i < 256, (g[i]! : Zq) * 2 ^ 32 = w[i]!) (j : ℕ) (hj : j < 256) :
    (2 : Zq) ^ 32 * (nttInv g)[j]! = (nttInv w)[j]! := by
  rw [nttInv_get g j hj, nttInv_get w j hj, ← mul_assoc, mul_comm ((2 : Zq) ^ 32) 8347681, mul_assoc,
    Finset.mul_sum]
  refine congrArg (8347681 * ·) (Finset.sum_congr rfl fun i hi => ?_)
  rw [← h i (Finset.mem_range.1 hi)]
  ring

/-- The accumulated products, in `R_q`. -/
theorem acc_zq (out : Coeffs) (A Z : Slice Coeffs) (i : ℕ) (hi : i < 256)
    (h : (out.val[i]!).val * 2 ^ 32 ≡ ∑ k ∈ Finset.range A.length,
      ((A.val[k]!).val[i]!).val * ((Z.val[k]!).val[i]!).val [ZMOD 8380417]) :
    (toPoly out)[i]! * 2 ^ 32 =
      ∑ k ∈ Finset.range A.length, (toPoly (A.val[k]!))[i]! * (toPoly (Z.val[k]!))[i]! := by
  have := ofInt_of_modEq h
  rw [ofInt_eq_cast, ofInt_eq_cast] at this
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_sum, Int.cast_ofNat] at this
  rw [toPoly_get _ _ hi, ofInt_eq_cast, this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [toPoly_get _ _ hi, toPoly_get _ _ hi, ofInt_eq_cast, ofInt_eq_cast]

/-- A difference of coefficients, in `R_q`. -/
theorem sub_zq (r a b : Coeffs) (i : ℕ) (hi : i < 256)
    (h : (r.val[i]!).val = (a.val[i]!).val - (b.val[i]!).val) :
    (toPoly r)[i]! = (toPoly a)[i]! - (toPoly b)[i]! := by
  rw [toPoly_get _ _ hi, toPoly_get _ _ hi, toPoly_get _ _ hi, h, ofInt_eq_cast, ofInt_eq_cast,
    ofInt_eq_cast]
  push_cast
  rfl

/-- A nonnegative `i32`'s bits, as a number. -/
theorem i32_nonneg (x : I32) (h : 0 ≤ x.val) : (x.bv.toNat : ℤ) = x.val := by
  have e : x.val = x.bv.toInt := rfl
  have hlt := x.bv.isLt
  rw [e, BitVec.toInt_eq_toNat_cond] at h ⊢
  split_ifs at h ⊢ with hc
  · rfl
  · push_cast at h hlt
    omega

/-- A coefficient in `[0, q)` is its own representative. -/
theorem coeff_of_nonneg (a : Coeffs) (ha : Canonical a) (j : Fin 256) (h0 : 0 ≤ (a.val[j.val]!).val) :
    coeff a ha j = (toPoly a)[j.val]! := by
  rw [toPoly_get _ _ j.isLt, ← i32_nonneg _ h0]
  apply Fin.ext
  have hlt : unsigned a j < q := ha j
  unfold unsigned at hlt
  simp only [coeff, unsigned, ofInt, Fin.val_ofNat]
  have hq : (q : ℤ) = 8380417 := rfl
  have : (((a.val[j.val]!).bv.toNat : ℤ) % (q : ℤ)) = (a.val[j.val]!).bv.toNat :=
    Int.emod_eq_of_lt (by omega) (by rw [hq]; have : q = 8380417 := rfl; omega)
  rw [this, Int.toNat_natCast, Nat.mod_eq_of_lt hlt]

end MlDsaVerify

end rind.aarch64
