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

open MlKemCoding MlDsaRoutines MlDsaPack MlDsaBall MlDsaExpand MlDsaHints MlDsaW1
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

/-- `caddq`'s wrapper: each coefficient's representative in `[0, q)`. -/
theorem mldsa_caddq_spec (a : Coeffs) (hb : ∀ i < 256, |(a.val[i]!).val| < 8380417) :
    low.aarch64.mldsa.mldsa_caddq a ⦃ r => ∀ i < 256, (r.val[i]!).val = (a.val[i]!).val % 8380417 ⦄ := by
  unfold low.aarch64.mldsa.mldsa_caddq
  exact caddq_axiom a hb

/-- One row after `caddq`: `w'_Approx[i]`, as the routines' Montgomery factors
cancel. -/
theorem row_eq (s s1 : Slice Coeffs) (t1 a1 a2 a3 w11 a4 a5 a6 : Coeffs)
    (Arow zHat : List Poly) (cHat t1i : Poly)
    (hl : Arow.length = s.length) (hzl : zHat.length = s.length)
    (hA : ∀ m < s.length, ∀ j < 256, (toPoly (s.val[m]!))[j]! = (Arow[m]!)[j]!)
    (hZ : ∀ m < s.length, ∀ j < 256, (toPoly (s1.val[m]!))[j]! = (zHat[m]!)[j]!)
    (ht1 : toPoly t1 = t1i) (ha1 : toPoly a1 = cHat)
    (h2 : ∀ j < 256, (a2.val[j]!).val * 2 ^ 32 ≡ ∑ k ∈ Finset.range s.length,
      ((s.val[k]!).val[j]!).val * ((s1.val[k]!).val[j]!).val [ZMOD 8380417])
    (h3 : ∀ j < 256, (toPoly a3)[j]! * (2 : Zq) ^ 32 = (toPoly t1)[j]! * (toPoly a1)[j]!)
    (h11 : ∀ j < 256, (w11.val[j]!).val = (a2.val[j]!).val - (a3.val[j]!).val)
    (h4 : ∀ j < 256, (a4.val[j]!).val ≡ (w11.val[j]!).val [ZMOD 8380417])
    (h5 : ∀ j < 256, (toPoly a5)[j]! = (2 : Zq) ^ 32 * (nttInv (toPoly a4))[j]!)
    (h6 : ∀ j < 256, (a6.val[j]!).val = (a5.val[j]!).val % 8380417) :
    ∀ j < 256, (toPoly a6)[j]! = (wApprox Arow zHat cHat t1i)[j]! := by
  intro j hj
  have e6 : (toPoly a6)[j]! = (toPoly a5)[j]! := by
    rw [toPoly_get _ _ hj, toPoly_get _ _ hj, h6 j hj]
    exact ofInt_of_modEq (Int.mod_modEq _ _)
  rw [e6, h5 j hj, wApprox]
  apply nttInv_scale _ _ _ j hj
  intro i hi
  have e4 : (toPoly a4)[i]! = (toPoly w11)[i]! := by
    rw [toPoly_get _ _ hi, toPoly_get _ _ hi]
    exact ofInt_of_modEq (h4 i hi)
  have hsum : ∑ k ∈ Finset.range s.length, (toPoly (s.val[k]!))[i]! * (toPoly (s1.val[k]!))[i]! =
      ∑ m ∈ Finset.range Arow.length, ((Arow[m]!)[i]! : Zq) * (zHat[m]!)[i]! := by
    rw [hl]
    exact Finset.sum_congr rfl fun k hk => by
      rw [hA k (Finset.mem_range.1 hk) i hi, hZ k (Finset.mem_range.1 hk) i hi]
  rw [wHat_get _ _ _ _ (by rw [hl, hzl]) i hi, e4, sub_zq _ _ _ i hi (h11 i hi), sub_mul]
  simp only [Nat.cast_ofNat]
  rw [acc_zq _ _ _ i hi (h2 i hi), h3 i hi, hsum, ht1, ha1]
  ring

/-- `t̂₁` modulo nothing: the coefficient of a canonical `Zq`, through `ℤ`. -/
theorem zq_cast (x : Zq) : (((x.val : ℕ) : ℤ) : Zq) = x := by
  rw [Int.cast_natCast]
  exact Fin.cast_val_eq_self x

/-! ## The rows -/

/-- Row `i` of `w'₁`: `UseHint` of each hint bit and coefficient. -/
def w1Row (γ : ℕ) (h : Vector Bool n) (w : Poly) : Vector ℕ n :=
  Vector.zipWith (fun hj wj => (useHint γ hj wj).toNat) h w

/-- `UseHint` of each coefficient, as `use_hint` states it, is the row of
`w'₁`. -/
theorem w1Row_eq (γ : ℕ) (h : Vector Bool n) (w : Poly) (b : Fin 256 → Bool) (c : Fin 256 → Zq)
    (hb : ∀ j : Fin 256, b j = h[j.val]!) (hc : ∀ j : Fin 256, c j = w[j.val]!) :
    (Vector.ofFn fun j => (useHint γ (b j) (c j)).toNat) = w1Row γ h w := by
  apply Vector.ext
  intro j hj
  rw [Vector.getElem_ofFn, w1Row, Vector.getElem_zipWith, hb ⟨j, hj⟩, hc ⟨j, hj⟩,
    getElem!_pos h j hj, getElem!_pos w j hj]

/-- Where `verify_expanded` reads `t̂₁[i]`: unpacked from the public key, or
from a cached expansion. -/
def T1Source (pk : Slice U8) (kept : Option (Slice Coeffs)) (K : ℕ) (t1Hat : List Poly) : Prop :=
  match kept with
  | none => 32 + 320 * K ≤ pk.length ∧ ∀ i < K, t1Hat[i]! =
      ntt ((simpleBitUnpack (bv ((pk.val.drop (32 + 320 * i)).take 320)) t1Max).map
        fun c => ofInt (c * 2 ^ d : ℕ))
  | some s => K ≤ s.length ∧ ∀ i < K, toPoly (s.val[i]!) = t1Hat[i]! ∧
      ∀ j < 256, |((s.val[i]!).val[j]!).val| ≤ 75423752

/-- Row `i` of `t̂₁`, from either source. -/
theorem t1_row_spec (pk : Slice U8) (kept : Option (Slice Coeffs)) (K : ℕ) (t1Hat : List Poly)
    (ht1 : T1Source pk kept K t1Hat) (hK : K ≤ 8) (i i2 : Usize) (hi : i.val < K)
    (hi2 : i2.val = i.val + 1) :
    (match kept with
      | none => do
        let i4 ← i * mid.mldsa.T1_PACKED
        let i5 ← mid.mldsa.SEED_LEN + i4
        let i6 ← i2 * mid.mldsa.T1_PACKED
        let i7 ← mid.mldsa.SEED_LEN + i6
        let s2 ← core.slice.index.SliceIndexRangeUsizeSlice.index { start := i5, «end» := i7 } pk
        mid.mldsa.t1_hat s2
      | some kept => kept.index_usize i) ⦃ t1 =>
      toPoly t1 = t1Hat[i.val]! ∧ ∀ j < 256, |(t1.val[j]!).val| ≤ 75423752 ⦄ := by
  cases kept with
  | none =>
    obtain ⟨hpk, ht⟩ := ht1
    simp only [mid.mldsa.T1_PACKED, mid.mldsa.SEED_LEN]
    have hb : 32 + 320 * (i.val + 1) ≤ pk.length := le_trans (by omega) hpk
    step*
    have hs : s2.val = (pk.val.drop (32 + 320 * i.val)).take 320 := by
      rw [s2_post, List.slice, i5_post, i7_post, i4_post, i6_post, hi2,
        show 32 + (i.val + 1) * 320 - (32 + i.val * 320) = 320 by omega,
        show 32 + i.val * 320 = 32 + 320 * i.val by omega]
    apply WP.spec_mono (t1_hat_spec s2 (by rw [s2_post1, i7_post, i6_post, hi2, i5_post, i4_post]; omega))
    rintro r ⟨hr1, hr2⟩
    exact ⟨by rw [hr1, ht i.val hi, hs], hr2⟩
  | some kept =>
    obtain ⟨hl, ht⟩ := ht1
    step*
    rw [t1_post, ← getElem!_pos kept.val i.val (by have : kept.val.length = kept.length := rfl; omega)]
    exact ht i.val hi

/-- `verify_expanded`'s loop writes each row of `w'₁`, packed. -/
theorem rows_spec {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (K L OM W1P : Usize) (G2 : I32) (γ B : ℕ)
    (hO : P.OMEGA = ok OM) (hW1P : P.W1_PACKED = ok W1P) (hG : P.GAMMA2 = ok G2) (hγ : (γ : ℤ) = G2.val)
    (hγv : (γ = 95232 ∧ W1P.val = 192 ∧ B = 43) ∨ (γ = 261888 ∧ W1P.val = 128 ∧ B = 15))
    (hL : L.val = 4 ∨ L.val = 5 ∨ L.val = 7) (hK : K.val ≤ 8) (hKW : K.val * W1P.val ≤ 1024)
    (pk : Slice U8) (a : Slice Coeffs) (ha : K.val * L.val ≤ a.length)
    (Ahat : List (List Poly)) (hAl : ∀ i < K.val, (Ahat[i]!).length = L.val)
    (hA : ∀ i < K.val, ∀ m < L.val, ∀ j < 256,
      ((a.val[i * L.val + m]!).val[j]!).val = ((((Ahat[i]!)[m]!)[j]!).val : ℤ))
    (kept : Option (Slice Coeffs)) (t1Hat : List Poly) (ht1 : T1Source pk kept K.val t1Hat)
    (z : Std.Array Coeffs 7#usize) (zHat : List Poly) (hzl : zHat.length = L.val)
    (hz : ∀ m < L.val, toPoly (z.val[m]!) = zHat[m]! ∧ ∀ j < 256, |((z.val[m]!).val[j]!).val| ≤ 75423752)
    (a1 : Coeffs) (cHat : Poly) (ha1 : toPoly a1 = cHat) (ha1b : ∀ j < 256, |(a1.val[j]!).val| ≤ 75423752)
    (hints : Slice U8) (hhl : hints.length = OM.val + K.val) (hh : HintsOk (bv hints.val) OM.val K.val)
    (w1_packed : Std.Array U8 1024#usize) (w1 ct1 : Coeffs) :
    mid.mldsa.verify_expanded_loop P { start := 0#usize, «end» := K } pk a kept z L hints a1 w1_packed w1 ct1
      ⦃ r => bv (r.val.take (K.val * W1P.val)) = (List.range K.val).flatMap fun i =>
        simpleBitPack (w1Row γ (hintVec (bv hints.val) OM.val i) (wApprox (Ahat[i]!) zHat cHat (t1Hat[i]!))) B ⦄ := by
  unfold mid.mldsa.verify_expanded_loop
  apply range_loop' (σ := Std.Array U8 1024#usize × Coeffs × Coeffs) K.val
    (fun t (g : Std.Array U8 1024#usize × Coeffs × Coeffs) => bv (g.1.val.take (t * W1P.val)) =
      (List.range t).flatMap fun i =>
        simpleBitPack (w1Row γ (hintVec (bv hints.val) OM.val i) (wApprox (Ahat[i]!) zHat cHat (t1Hat[i]!))) B)
    _ _ _ { start := 0#usize, «end» := K } (w1_packed, w1, ct1) rfl (by simp) (by simp [bv])
  rintro it ⟨wp, w1', ct1'⟩ he' hs' hinv
  simp only at hinv
  unfold mid.mldsa.verify_expanded_loop.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hi : it.start.val < K.val := by omega
    have hKL : K.val * L.val ≤ 56 := by rcases hL with h | h | h <;> rw [h] <;> omega
    have hrow : (it.start.val + 1) * L.val ≤ K.val * L.val := Nat.mul_le_mul_right _ (by omega)
    have hm1 : it.start.val * L.val ≤ (it.start.val + 1) * L.val := Nat.mul_le_mul_right _ (by omega)
    have hm1' : it.start.val * L.val ≤ 56 := le_trans hm1 (le_trans hrow hKL)
    have hzl7 : z.to_slice.length = 7 := by simp
    have hLz : L.val ≤ 7 := by omega
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have hi3b : i2.val * L.val ≤ 56 := by rw [hi2]; exact le_trans hrow hKL
    step as ⟨i3, hi3⟩
    have h13 : i1.val ≤ i3.val := by rw [hi1, hi3, hi2]; exact hm1
    have h3a : i3.val ≤ a.length := by rw [hi3, hi2]; exact le_trans hrow ha
    step as ⟨s, hs, hsl⟩
    step as ⟨s1, hs1, hs1l⟩
    have hsL : s.length = L.val := by rw [hsl, hi3, hi1, hi2, Nat.add_mul, one_mul]; omega
    have hsA : ∀ m < L.val, s.val[m]! = a.val[it.start.val * L.val + m]! := by
      intro m hm
      rw [hs, List.getElem!_slice _ _ _ _ ⟨h3a, by rw [hi1, hi3, hi2, Nat.add_mul, one_mul]; omega⟩, hi1]
    have hs1Z : ∀ m < L.val, s1.val[m]! = z.val[m]! := by
      intro m hm
      rw [hs1, Std.Array.val_to_slice, List.getElem!_slice _ _ _ _ ⟨by simp; omega, by omega⟩, Nat.zero_add]
    have hq : q = 8380417 := rfl
    step with pointwiseAcc_spec w1' s s1 (by rw [hsL, hs1l]) (by rw [hsL]; exact hL)
      (fun m hm j hj => by
        rw [hsL] at hm
        rw [hsA m hm, hA it.start.val hi m hm j hj]
        have := (((Ahat[it.start.val]!)[m]!)[j]!).isLt
        exact abs_le.mpr ⟨by omega, by omega⟩)
      (fun m hm j hj => by
        rw [hs1l] at hm
        rw [hs1Z m hm]
        exact (hz m hm).2 j hj)
      as ⟨a2, ha2⟩
    step with t1_row_spec pk kept K.val t1Hat ht1 hK it.start i2 hi hi2 as ⟨t1, ht1e, ht1b⟩
    step with mldsa_pointwise_spec ct1' t1 a1 ht1b ha1b as ⟨a3, ha3, ha3b⟩
    step with sub_spec a2 a3 (fun j hj => (ha2 j hj).2) ha3b as ⟨w11, hw11⟩
    step with reduce_spec w11 (fun j hj => by
        have h1 := abs_le.mp (ha2 j hj).2
        have h2 := abs_le.mp (ha3b j hj)
        rw [hw11 j hj, show (2 : ℤ) ^ 24 = 16777216 by norm_num]
        exact abs_le.mpr ⟨by omega, by omega⟩) as ⟨a4, ha4⟩
    step with mldsa_intt_spec a4 (fun j hj => (ha4 j hj).2) as ⟨a5, ha5, ha5b⟩
    step with mldsa_caddq_spec a5 (fun j hj => lt_of_le_of_lt (ha5b j hj) (by norm_num)) as ⟨a6, ha6⟩
    have hc : CountsOk (bv hints.val) OM.val it.start.val := (hh.1 it.start.val hi).1
    step with unpack_hints_spec P OM hO hints K.val hhl it.start hi hc as ⟨mp, hmp⟩
    have h6n : ∀ j < 256, 0 ≤ (a6.val[j]!).val ∧ (a6.val[j]!).val < 8380417 := fun j hj => by
      rw [ha6 j hj]
      omega
    have hcan : Canonical a6 := fun j => by
      have h0 := h6n j.val j.isLt
      have e := i32_nonneg _ h0.1
      unfold unsigned
      omega
    step with use_hint_spec P G2 hG γ hγ (hγv.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)) a6 mp hcan
      (fun j => (hintVec (bv hints.val) OM.val it.start.val)[j.val]!) hmp as ⟨w12, hw12⟩
    have hrowEq := row_eq s s1 t1 a1 a2 a3 w11 a4 a5 a6 (Ahat[it.start.val]!) zHat cHat (t1Hat[it.start.val]!)
      (by rw [hAl _ hi, hsL]) (by rw [hzl, hsL])
      (fun m hm j hj => by
        rw [hsL] at hm
        rw [toPoly_get _ _ hj, hsA m hm, hA it.start.val hi m hm j hj, ofInt_eq_cast, zq_cast])
      (fun m hm j hj => by
        rw [hsL] at hm
        rw [hs1Z m hm, (hz m hm).1])
      ht1e ha1 (fun j hj => (ha2 j hj).1) ha3 hw11 (fun j hj => (ha4 j hj).1) ha5 ha6
    have hw1 := w1Row_eq γ (hintVec (bv hints.val) OM.val it.start.val)
      (wApprox (Ahat[it.start.val]!) zHat cHat (t1Hat[it.start.val]!))
      (fun j => (hintVec (bv hints.val) OM.val it.start.val)[j.val]!) (coeff a6 hcan) (fun _ => rfl)
      (fun j => by rw [coeff_of_nonneg a6 hcan j (h6n j.val j.isLt).1, hrowEq j.val j.isLt])
    rw [hw1] at hw12
    simp only [hW1P, bind_ok]
    have hW1 : W1P.val ≤ 192 := by omega
    have hi5b : it.start.val * W1P.val ≤ 1024 := le_trans (Nat.mul_le_mul_right _ (by omega)) hKW
    step as ⟨i5, hi5⟩
    have hi6b : i2.val * W1P.val ≤ 1024 := by rw [hi2]; exact le_trans (Nat.mul_le_mul_right _ (by omega)) hKW
    step as ⟨i6, hi6⟩
    have h56 : i5.val ≤ i6.val := by rw [hi5, hi6, hi2]; exact Nat.mul_le_mul_right _ (by omega)
    have h6w : i6.val ≤ wp.length := by have : wp.length = 1024 := by simp
                                        omega
    step as ⟨s2, back, hs2, hs2l, hback⟩
    have hs2l' : s2.length = W1P.val := by rw [hs2l, hi6, hi5, hi2, Nat.add_mul, one_mul]; omega
    step with pack_w1_spec P W1P hW1P s2 hs2l' w12 (w1Row γ (hintVec (bv hints.val) OM.val it.start.val)
        (wApprox (Ahat[it.start.val]!) zHat cHat (t1Hat[it.start.val]!))) B (by
        rcases hγv with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
        · exact Or.inl ⟨h1, h2, by simpa using hw12⟩
        · exact Or.inr ⟨h1, h2, by simpa using hw12⟩) as ⟨s3, hs3⟩
    have hs3l : s3.val.length = W1P.val := by
      have := congrArg List.length hs3
      rw [List.length_map, simpleBitPack_length] at this
      rw [this]
      rcases hγv with ⟨_, h1, rfl⟩ | ⟨_, h1, rfl⟩ <;> rw [h1] <;> decide
    refine ⟨by rw [he1]; exact he', hst, hi, ?_⟩
    have hwl : wp.val.length = 1024 := by simp
    rw [hback, hst, Nat.add_mul, one_mul, hi5.symm.trans rfl, ← hs3l,
      take_setSlice! _ _ _ (by rw [hs3l, hwl]; omega)]
    have e : bv (wp.val.take i5.val ++ s3.val) = bv (wp.val.take i5.val) ++ bv s3.val := List.map_append ..
    rw [e, hi5, hinv, List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact congrArg _ hs3
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = K.val := by omega
    rw [this] at hinv
    exact hinv

/-! ## `c`, the hash, and the comparison -/

theorem set!_get (v : Vector ℤ 256) (i : ℕ) (x : ℤ) (k : ℕ) (hk : k < 256) :
    (v.set! i x)[k]! = if i = k then x else v[k]! := by
  rw [getElem!_pos _ k hk, getElem!_pos v k hk]
  simp only [Vector.set!, Vector.getElem_mk, Array.set!_eq_setIfInBounds]
  rw [Array.getElem_setIfInBounds (by simp; omega)]
  rfl

/-- `SampleInBall`'s coefficients are `-1`, `0`, or `1`. -/
theorem ballLoop_bound (τ : ℕ) (hb : Array Bool) : ∀ (out : List Byte) (c : IPoly) (i : ℕ) (r : IPoly),
    (∀ k < 256, |c[k]!| ≤ 1) → ballLoop τ hb c i out = some r → ∀ k < 256, |r[k]!| ≤ 1
  | [], c, i, r, hc, h => by
    simp only [ballLoop] at h
    split_ifs at h
    cases h
    exact hc
  | j :: out, c, i, r, hc, h => by
    simp only [ballLoop] at h
    split_ifs at h with h1 h2
    · cases h
      exact hc
    · exact ballLoop_bound τ hb out c i r hc h
    all_goals
      refine ballLoop_bound τ hb out _ _ r ?_ h
      intro k hk
      simp only [n] at h1
      rw [set!_get _ _ _ k hk, set!_get _ _ _ k hk]
      split_ifs
      · simp
      · exact hc _ (by omega)
      · exact hc k hk

theorem sampleInBall_bound (τ bound : ℕ) (ρ : List Byte) (c : IPoly) (h : sampleInBall τ bound ρ = some c) :
    ∀ k < 256, |c[k]!| ≤ 1 := by
  unfold sampleInBall at h
  dsimp only at h
  split_ifs at h
  refine ballLoop_bound τ _ _ _ _ c (fun k hk => ?_) h
  rw [getElem!_pos _ k hk]
  simp

theorem toPoly_toRq (r : Coeffs) (c : IPoly) (h : ∀ k < 256, (r.val[k]!).val = c[k]!) :
    toPoly r = toRq c := by
  apply Vector.ext
  intro k hk
  rw [← getElem!_pos (toPoly r) k hk, toPoly_get r k hk, h k hk, getElem!_pos c k hk]
  simp [toRq]

theorem bytes_inj (l l' : List U8) : bv l = bv l' ↔ l = l' := by
  constructor
  · exact fun e => List.map_injective_iff.mpr (fun a b hab => by cases a; cases b; simp_all) e
  · intro e; rw [e]

/-- `verify_expanded`: whether `c̃` is SHAKE256 of `μ ‖ w1Encode(w'₁)`, for
`c` sampled from `c̃` within any bound `SampleInBall` finishes in. -/
theorem verify_expanded_spec (h : RunsSha3) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (K L ZP CT OM W1P TAU : Usize) (G2 : I32) (γ B : ℕ)
    (hK : P.K = ok K) (hL : P.L = ok L) (hZ : P.Z_PACKED = ok ZP) (hCT : P.CTILDE_LEN = ok CT)
    (hO : P.OMEGA = ok OM) (hW1P : P.W1_PACKED = ok W1P) (hG : P.GAMMA2 = ok G2) (hT : P.TAU = ok TAU)
    (hγ : (γ : ℤ) = G2.val)
    (hγv : (γ = 95232 ∧ W1P.val = 192 ∧ B = 43) ∨ (γ = 261888 ∧ W1P.val = 128 ∧ B = 15))
    (hLv : L.val = 4 ∨ L.val = 5 ∨ L.val = 7) (hKv : K.val ≤ 8) (hKW : K.val * W1P.val ≤ 1024)
    (hCTv : CT.val ≤ 64) (hTv : TAU.val ≤ 256)
    (pk : Slice U8) (a : Slice Coeffs) (ha : K.val * L.val ≤ a.length)
    (Ahat : List (List Poly)) (hAl : ∀ i < K.val, (Ahat[i]!).length = L.val)
    (hA : ∀ i < K.val, ∀ m < L.val, ∀ j < 256,
      ((a.val[i * L.val + m]!).val[j]!).val = ((((Ahat[i]!)[m]!)[j]!).val : ℤ))
    (kept : Option (Slice Coeffs)) (t1Hat : List Poly) (ht1 : T1Source pk kept K.val t1Hat)
    (mu : Std.Array U8 64#usize) (sig : Slice U8)
    (hsig : sig.length = CT.val + L.val * ZP.val + OM.val + K.val)
    (hh : HintsOk (bv (sig.val.drop (CT.val + L.val * ZP.val))) OM.val K.val)
    (bound : ℕ) (c : IPoly) (hc : sampleInBall TAU.val bound (bv (sig.val.take CT.val)) = some c)
    (z : Std.Array Coeffs 7#usize) (zHat : List Poly) (hzl : zHat.length = L.val)
    (hz : ∀ m < L.val, toPoly (z.val[m]!) = zHat[m]! ∧ ∀ j < 256, |((z.val[m]!).val[j]!).val| ≤ 75423752) :
    mid.mldsa.verify_expanded P pk a kept mu sig z ⦃ r =>
      r = if bv (sig.val.take CT.val) = shake256 (bv mu.val ++ (List.range K.val).flatMap fun i =>
          simpleBitPack (w1Row γ (hintVec (bv (sig.val.drop (CT.val + L.val * ZP.val))) OM.val i)
            (wApprox (Ahat[i]!) zHat (ntt (toRq c)) (t1Hat[i]!))) B) CT.val
        then .Ok () else .Err .BadSignature ⦄ := by
  unfold mid.mldsa.verify_expanded
  simp only [hK, hL, hZ, hCT, bind_ok]
  have hLZ : L.val * ZP.val ≤ sig.length := by omega
  step*
  have hsv : s.val = sig.val.take CT.val := by rw [s_post, List.slice, List.drop_zero, Nat.sub_zero]
  have hhv : hints.val = sig.val.drop (CT.val + L.val * ZP.val) := by rw [hints_post, i3_post, i1_post]
  have hhl : hints.length = OM.val + K.val := by rw [hints_post1, i3_post, i1_post]; omega
  step with sample_in_ball_spec h P TAU hT hTv s bound c (by rw [hsv]; exact hc) as ⟨cr, hcr⟩
  have hcb := sampleInBall_bound _ _ _ c hc
  step with mldsa_ntt_spec cr (fun k hk => by rw [hcr k hk]; exact le_trans (hcb k hk) (by norm_num))
    as ⟨a1, ha1, ha1b⟩
  rw [toPoly_toRq cr c hcr] at ha1
  step with rows_spec P K L OM W1P G2 γ B hO hW1P hG hγ hγv hLv hKv hKW pk a ha Ahat hAl hA kept t1Hat ht1
    z zHat hzl hz a1 (ntt (toRq c)) ha1 ha1b hints hhl (by rw [hhv]; exact hh) _ _ _ as ⟨w1p, hw1p⟩
  rw [hhv] at hw1p
  step with sponge_new_spec 136#usize (by decide) 31#u8 as ⟨sp, hsp⟩
  simp only [lift, bind_ok]
  step with sponge_absorb_spec h (by decide) sp [] hsp mu.to_slice as ⟨sp1, hsp1⟩
  simp only [hW1P, bind_ok]
  step*
  step with sponge_absorb_spec h (by decide) sp1 _ hsp1 s2 as ⟨sp2, hsp2⟩
  step with shake_new_spec (by decide) sp2 _ hsp2 as ⟨xof, hxof⟩
  step as ⟨s4, back, hs4, hs4l, hback⟩
  step with shake_read_spec h (by decide) xof _ 0 hxof s4 as ⟨xof1, s5, hs5l, hs5, hxof1⟩
  step*
  have h6 : s6.val = sig.val.take CT.val := by rw [s6_post, List.slice, List.drop_zero, Nat.sub_zero]
  have hs5v : s5.val.length = CT.val := by rw [show s5.val.length = s5.length from rfl, hs5l, hs4l]
  have h7 : s7.val = s5.val := by
    have e := take_setSlice! (Array.repeat 64#usize 0#u8).val s5.val 0 (by simp; omega)
    rw [Nat.zero_add] at e
    rw [s7_post, Std.Array.val_to_slice, hback, List.slice, List.drop_zero, Nat.sub_zero, ← hs5v, e]
    simp
  have hm : bv s7.val = shake256 (bv mu.val ++ (List.range K.val).flatMap fun i =>
      simpleBitPack (w1Row γ (hintVec (bv (sig.val.drop (CT.val + L.val * ZP.val))) OM.val i)
        (wApprox (Ahat[i]!) zHat (ntt (toRq c)) (t1Hat[i]!))) B) CT.val := by
    have hs2v : bv s2.val = bv (w1p.val.take (K.val * W1P.val)) := by
      rw [s2_post, Std.Array.val_to_slice, List.slice, List.drop_zero, Nat.sub_zero, i5_post]
    rw [h7, hs5, List.drop_zero, Nat.zero_add, hs4l, List.nil_append, hs2v, hw1p, Std.Array.val_to_slice]
    rfl
  rw [← h6, ← hm]
  step with ct_equal_spec h.2.1 s6 s7 as ⟨b, hb⟩
  subst hb
  simp only [bytes_inj]
  by_cases hc : s6.val = s7.val <;> simp [hc]

end MlDsaVerify
