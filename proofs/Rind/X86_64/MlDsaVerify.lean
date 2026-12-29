module
public import Rind.X86_64.MlDsaExpand
public import Rind.X86_64.MlDsaHints
public import Rind.X86_64.MlDsaW1
public import Rind.X86_64.CtEqual
public import Rind.ReuseCache
import all Rind.ReuseCache
import all Rind.ReuseCache.TypesExternal
@[expose] public section

/-!
# ML-DSA's verification on x86_64

`verify_expanded` against FIPS 204's `ML-DSA.Verify_internal` (Algorithm 8)
from `μ` on: each row of `w'_Approx = NTT⁻¹(Â ẑ - ĉ t̂₁)`, through the
routines' Montgomery factors, which cancel, `UseHint`, `w1Encode`, and the
hash `c̃'` it compares with `c̃`.
-/

open Aeneas Aeneas.Std Result rind.spec rind.spec.mldsa

namespace rind.x86_64

open rind.x86_64.mldsa

namespace MlDsaVerify

open rind.Loop MlDsaRoutines MlDsaPack MlDsaBall MlDsaExpand MlDsaHints MlDsaW1
open rind.spec.s2n.mldsa Fin.CommRing

/-! ## `sub` -/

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
    (h : (out.val[layout i]!).val * 2 ^ 32 ≡ ∑ k ∈ Finset.range A.length,
      ((A.val[k]!).val[layout i]!).val * ((Z.val[k]!).val[layout i]!).val [ZMOD 8380417]) :
    (nttPoly out)[i]! * 2 ^ 32 =
      ∑ k ∈ Finset.range A.length, (nttPoly (A.val[k]!))[i]! * (nttPoly (Z.val[k]!))[i]! := by
  have := ofInt_of_modEq h
  rw [ofInt_eq_cast, ofInt_eq_cast] at this
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_sum, Int.cast_ofNat] at this
  rw [nttPoly_get _ _ hi, ofInt_eq_cast, this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [nttPoly_get _ _ hi, nttPoly_get _ _ hi, ofInt_eq_cast, ofInt_eq_cast]

/-- A difference of coefficients, in `R_q`. -/
theorem sub_zq (r a b : Coeffs) (i : ℕ) (hi : i < 256)
    (h : (r.val[layout i]!).val = (a.val[layout i]!).val - (b.val[layout i]!).val) :
    (nttPoly r)[i]! = (nttPoly a)[i]! - (nttPoly b)[i]! := by
  rw [nttPoly_get _ _ hi, nttPoly_get _ _ hi, nttPoly_get _ _ hi, h, ofInt_eq_cast, ofInt_eq_cast,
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

/-- One row after `caddq`: `w'_Approx[i]`, as the routines' Montgomery factors
cancel. -/
theorem row_eq (s s1 : Slice Coeffs) (t1 a1 a2 a3 w11 a4 a5 a6 : Coeffs)
    (Arow zHat : List Poly) (cHat t1i : Poly)
    (hl : Arow.length = s.length) (hzl : zHat.length = s.length)
    (hA : ∀ m < s.length, ∀ j < 256, (nttPoly (s.val[m]!))[j]! = (Arow[m]!)[j]!)
    (hZ : ∀ m < s.length, ∀ j < 256, (nttPoly (s1.val[m]!))[j]! = (zHat[m]!)[j]!)
    (ht1 : nttPoly t1 = t1i) (ha1 : nttPoly a1 = cHat)
    (h2 : ∀ j < 256, (a2.val[j]!).val * 2 ^ 32 ≡ ∑ k ∈ Finset.range s.length,
      ((s.val[k]!).val[j]!).val * ((s1.val[k]!).val[j]!).val [ZMOD 8380417])
    (h3 : ∀ j < 256, (nttPoly a3)[j]! * (2 : Zq) ^ 32 = (nttPoly t1)[j]! * (nttPoly a1)[j]!)
    (h11 : ∀ j < 256, (w11.val[j]!).val = (a2.val[j]!).val - (a3.val[j]!).val)
    (h4 : ∀ j < 256, (a4.val[j]!).val ≡ (w11.val[j]!).val [ZMOD 8380417])
    (h5 : ∀ j < 256, (toPoly a5)[j]! = (2 : Zq) ^ 32 * (nttInv (nttPoly a4))[j]!)
    (h6 : ∀ j < 256, (a6.val[j]!).val = (a5.val[j]!).val % 8380417) :
    ∀ j < 256, (toPoly a6)[j]! = (wApprox Arow zHat cHat t1i)[j]! := by
  intro j hj
  have e6 : (toPoly a6)[j]! = (toPoly a5)[j]! := by
    rw [toPoly_get _ _ hj, toPoly_get _ _ hj, h6 j hj]
    exact ofInt_of_modEq (Int.mod_modEq _ _)
  rw [e6, h5 j hj, wApprox]
  apply nttInv_scale _ _ _ j hj
  intro i hi
  have hli := layout_lt i hi
  have e4 : (nttPoly a4)[i]! = (nttPoly w11)[i]! := by
    rw [nttPoly_get _ _ hi, nttPoly_get _ _ hi]
    exact ofInt_of_modEq (h4 _ hli)
  have hsum : ∑ k ∈ Finset.range s.length, (nttPoly (s.val[k]!))[i]! * (nttPoly (s1.val[k]!))[i]! =
      ∑ m ∈ Finset.range Arow.length, ((Arow[m]!)[i]! : Zq) * (zHat[m]!)[i]! := by
    rw [hl]
    exact Finset.sum_congr rfl fun k hk => by
      rw [hA k (Finset.mem_range.1 hk) i hi, hZ k (Finset.mem_range.1 hk) i hi]
  rw [wHat_get _ _ _ _ (by rw [hl, hzl]) i hi, e4, sub_zq _ _ _ i hi (h11 _ hli), sub_mul]
  simp only [Nat.cast_ofNat]
  rw [acc_zq _ _ _ i hi (h2 _ hli), h3 i hi, hsum, ht1, ha1]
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

/-- `t̂₁[i] = NTT(t₁[i] · 2^d)`, from row `i` of the public key's `t₁`. -/
def t1Row (pk : List U8) (i : ℕ) : Poly :=
  ntt ((simpleBitUnpack (bv ((pk.drop (32 + 320 * i)).take 320)) t1Max).map fun c => ofInt (c * 2 ^ d : ℕ))

theorem expandA_shape (p : Params) (b : Bounds) (ρ : List Byte) (Ahat : List (List Poly))
    (h : expandA p b ρ = some Ahat) : Ahat.length = p.k ∧ ∀ i < p.k, (Ahat[i]!).length = p.ℓ := by
  unfold expandA at h
  obtain ⟨hl, hrow⟩ := mapM_range_some _ _ _ h
  exact ⟨hl, fun i hi => (mapM_range_some _ _ _ (hrow i hi)).1⟩

/-- `e` is the expansion of `pk`: `Â`, then `t̂₁`. -/
def Expansion (pk : Slice U8) (K L : ℕ) (Ahat : List (List Poly)) (e : Slice Coeffs) : Prop :=
  e.length = K * L + K ∧
  (∀ i < K, ∀ m < L, ∀ j < 256,
    ((e.val[i * L + m]!).val[layout j]!).val = ((((Ahat[i]!)[m]!)[j]!).val : ℤ)) ∧
  ∀ i < K, nttPoly (e.val[K * L + i]!) = t1Row pk.val i ∧
    ∀ j < 256, |((e.val[K * L + i]!).val[j]!).val| ≤ 75423752

/-- What a row takes from its source: `w` is the row of `Â ẑ`, up to the
Montgomery factor, and `t1` is `t̂₁`'s entry. -/
def RowOk (Arow zHat : List Poly) (t1i : Poly) (w t1 : Coeffs) : Prop :=
  nttPoly t1 = t1i ∧ (∀ j < 256, |(t1.val[j]!).val| ≤ 75423752) ∧ (∀ j < 256, |(w.val[j]!).val| ≤ 8380416) ∧
  ∃ s s1 : Slice Coeffs, Arow.length = s.length ∧ zHat.length = s.length ∧
    (∀ m < s.length, ∀ j < 256, (nttPoly (s.val[m]!))[j]! = (Arow[m]!)[j]!) ∧
    (∀ m < s.length, ∀ j < 256, (nttPoly (s1.val[m]!))[j]! = (zHat[m]!)[j]!) ∧
    ∀ j < 256, (w.val[j]!).val * 2 ^ 32 ≡ ∑ k ∈ Finset.range s.length,
      ((s.val[k]!).val[j]!).val * ((s1.val[k]!).val[j]!).val [ZMOD 8380417]

/-- `mldsa_pointwise_acc` on a row of `Â` and `ẑ`. -/
theorem acc_row_spec (hcpu : MlDsaRoutines.Simd) (L : Usize) (hL : L.val = 4 ∨ L.val = 5 ∨ L.val = 7)
    (z : Std.Array Coeffs 7#usize) (zHat : List Poly) (hzl : zHat.length = L.val)
    (hz : ∀ m < L.val, nttPoly (z.val[m]!) = zHat[m]! ∧ ∀ j < 256, |((z.val[m]!).val[j]!).val| ≤ 75423752)
    (Arow : List Poly) (hAl : Arow.length = L.val) (w1 : Coeffs) (s s1 : Slice Coeffs) (hsL : s.length = L.val)
    (hsA : ∀ m < L.val, ∀ j < 256, ((s.val[m]!).val[layout j]!).val = (((Arow[m]!)[j]!).val : ℤ))
    (hs1 : s1.val = z.val.take L.val) (hs1l : s1.length = L.val) :
    low.x86_64.mldsa.mldsa_pointwise_acc w1 s s1 ⦃ w => ∀ t1 t1i, nttPoly t1 = t1i →
      (∀ j < 256, |(t1.val[j]!).val| ≤ 75423752) → RowOk Arow zHat t1i w t1 ⦄ := by
  have hs1Z : ∀ m < L.val, s1.val[m]! = z.val[m]! := by
    intro m hm
    have h7 : z.val.length = 7 := z.property
    rw [hs1, getElem!_pos _ m (by rw [List.length_take]; omega), getElem!_pos z.val m (by omega), List.getElem_take]
  have hq : q = 8380417 := rfl
  apply WP.spec_mono (pointwiseAcc_spec hcpu w1 s s1 (by rw [hsL, hs1l]) (by rw [hsL]; exact hL)
      (fun m hm j hj => by
        rw [hsL] at hm
        obtain ⟨p, hp, rfl⟩ := layout_surj j hj
        rw [hsA m hm p hp]
        have := ((Arow[m]!)[p]!).isLt
        exact abs_le.mpr ⟨by omega, by omega⟩)
      (fun m hm j hj => by
        rw [hs1l] at hm
        rw [hs1Z m hm]
        exact (hz m hm).2 j hj))
  intro w hw t1 t1i ht1 ht1b
  exact ⟨ht1, ht1b, fun j hj => (hw j hj).2, s, s1, by rw [hAl, hsL], by rw [hzl, hsL],
    fun m hm j hj => by
      rw [hsL] at hm
      rw [nttPoly_get _ _ hj, hsA m hm j hj, ofInt_eq_cast, zq_cast],
    fun m hm j hj => by
      rw [hsL] at hm
      rw [hs1Z m hm, (hz m hm).1],
    fun j hj => (hw j hj).1⟩

/-- `finish_row` packs a row of `w'₁`. -/
theorem finish_row_spec (hcpu : MlDsaRoutines.Simd) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (W1P : Usize) (G2 : I32) (γ B : ℕ)
    (hW1P : P.W1_PACKED = ok W1P) (hG : P.GAMMA2 = ok G2) (hγ : (γ : ℤ) = G2.val)
    (hγv : (γ = 95232 ∧ W1P.val = 192 ∧ B = 43) ∨ (γ = 261888 ∧ W1P.val = 128 ∧ B = 15))
    (w1 ct1 t1 c mp : Coeffs) (Arow zHat : List Poly) (cHat t1i : Poly) (hrow : RowOk Arow zHat t1i w1 t1)
    (hc : nttPoly c = cHat) (hcb : ∀ j < 256, |(c.val[j]!).val| ≤ 75423752)
    (hv : Vector Bool n) (hmp : ∀ j : Fin 256, unsigned mp j = (hv[j.val]!).toNat)
    (packed : Slice U8) (hpl : packed.length = W1P.val) :
    mid.mldsa.finish_row P w1 ct1 t1 c mp packed ⦃ r =>
      bv r.2.2.val = simpleBitPack (w1Row γ hv (wApprox Arow zHat cHat t1i)) B ⦄ := by
  obtain ⟨ht1e, ht1b, hwb, s, s1, hAs, hzs, hA, hZ, ha2⟩ := hrow
  unfold mid.mldsa.finish_row
  step with mldsa_pointwise_spec hcpu ct1 t1 c ht1b hcb as ⟨a3, ha3, ha3b⟩
  step with sub_spec w1 a3 hwb ha3b as ⟨w11, hw11⟩
  step with mldsa_reduce_spec hcpu w11 (fun j hj => by
      have h1 := abs_le.mp (hwb j hj)
      have h2 := abs_le.mp (ha3b j hj)
      rw [hw11 j hj, show (2 : ℤ) ^ 24 = 16777216 by norm_num]
      exact abs_le.mpr ⟨by omega, by omega⟩) as ⟨a4, ha4⟩
  step with mldsa_intt_spec hcpu a4 (fun j hj => le_trans (ha4 j hj).2 (by norm_num)) as ⟨a5, ha5, ha5b⟩
  step with mldsa_caddq_spec hcpu a5 (fun j hj => lt_of_le_of_lt (ha5b j hj) (by norm_num)) as ⟨a6, ha6⟩
  have h6n : ∀ j < 256, 0 ≤ (a6.val[j]!).val ∧ (a6.val[j]!).val < 8380417 := fun j hj => by
    rw [ha6 j hj]
    omega
  have hq : q = 8380417 := rfl
  have hcan : Canonical a6 := fun j => by
    have h0 := h6n j.val j.isLt
    have e := i32_nonneg _ h0.1
    unfold unsigned
    omega
  step with use_hint_spec hcpu P G2 hG γ hγ (hγv.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)) a6 mp hcan
    (fun j => hv[j.val]!) hmp as ⟨w12, hw12⟩
  have hrowEq := row_eq s s1 t1 c w1 a3 w11 a4 a5 a6 Arow zHat cHat t1i hAs hzs hA hZ ht1e hc ha2 ha3 hw11
    (fun j hj => (ha4 j hj).1) ha5 ha6
  have hw1 := w1Row_eq γ hv (wApprox Arow zHat cHat t1i) (fun j => hv[j.val]!) (coeff a6 hcan) (fun _ => rfl)
    (fun j => by rw [coeff_of_nonneg a6 hcan j (h6n j.val j.isLt).1, hrowEq j.val j.isLt])
  rw [hw1] at hw12
  step with high_bytes_spec _ w12 as ⟨high, hhigh⟩
  have hbytes := high_holds w12 high _ _ hw12 hhigh
  step with pack_w1_spec P W1P hW1P packed hpl high (w1Row γ hv (wApprox Arow zHat cHat t1i)) B (by
      rcases hγv with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
      · exact Or.inl ⟨h1, h2, by simpa using hbytes⟩
      · exact Or.inr ⟨h1, h2, by simpa using hbytes⟩) as ⟨s3, hs3⟩
  exact hs3

/-- The rest of a row, from what its source gives: `finish_row` appends the
row to `w1_packed`. -/
theorem row_rest_spec (hcpu : MlDsaRoutines.Simd) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (OM W1P : Usize) (G2 : I32) (γ B : ℕ)
    (hO : P.OMEGA = ok OM) (hW1P : P.W1_PACKED = ok W1P) (hG : P.GAMMA2 = ok G2) (hγ : (γ : ℤ) = G2.val)
    (hγv : (γ = 95232 ∧ W1P.val = 192 ∧ B = 43) ∨ (γ = 261888 ∧ W1P.val = 128 ∧ B = 15))
    (K : Usize) (hKW : K.val * W1P.val ≤ 1024)
    (hints : Slice U8) (hhl : hints.length = OM.val + K.val) (hh : HintsOk (bv hints.val) OM.val K.val)
    (c : Coeffs) (cHat : Poly) (hc : nttPoly c = cHat) (hcb : ∀ j < 256, |(c.val[j]!).val| ≤ 75423752)
    (i : Usize) (hi : i.val < K.val) (Arow zHat : List Poly) (t1i : Poly) (w1 ct1 t1 : Coeffs)
    (hrow : RowOk Arow zHat t1i w1 t1) (wp : Std.Array U8 1024#usize) (i2 : Usize) (hi2 : i2.val = i.val + 1)
    {α : Type} (f : Std.Array U8 1024#usize → Coeffs → Coeffs → α) (Q : α → Prop)
    (hQ : ∀ wp' w1' ct1', bv (wp'.val.take ((i.val + 1) * W1P.val)) = bv (wp.val.take (i.val * W1P.val)) ++
        simpleBitPack (w1Row γ (hintVec (bv hints.val) OM.val i.val) (wApprox Arow zHat cHat t1i)) B →
      Q (f wp' w1' ct1')) :
    (do
      let mp ← mid.mldsa.unpack_hints P hints i
      let i1 ← P.W1_PACKED
      let i3 ← i * i1
      let i4 ← i2 * i1
      let (s, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeUsizeSlice U8)) wp { start := i3, «end» := i4 }
      let (w12, ct11, s1) ← mid.mldsa.finish_row P w1 ct1 t1 c mp s
      let w1_packed1 := index_mut_back s1
      ok (f w1_packed1 w12 ct11)) ⦃ Q ⦄ := by
  have hcnt : CountsOk (bv hints.val) OM.val i.val := (hh.1 i.val hi).1
  step with unpack_hints_spec P OM hO hints K.val hhl i hi hcnt as ⟨mp, hmp⟩
  simp only [hW1P, bind_ok]
  have hW1 : W1P.val ≤ 192 := by omega
  have hi5b : i.val * W1P.val ≤ 1024 := le_trans (Nat.mul_le_mul_right _ (by omega)) hKW
  step as ⟨i5, hi5⟩
  have hi6b : i2.val * W1P.val ≤ 1024 := by rw [hi2]; exact le_trans (Nat.mul_le_mul_right _ (by omega)) hKW
  step as ⟨i6, hi6⟩
  have h56 : i5.val ≤ i6.val := by rw [hi5, hi6, hi2]; exact Nat.mul_le_mul_right _ (by omega)
  have h6w : i6.val ≤ wp.length := by
    have : wp.length = 1024 := by simp
    omega
  step as ⟨s2, back, hs2, hs2l, hback⟩
  have hs2l' : s2.length = W1P.val := by rw [hs2l, hi6, hi5, hi2, Nat.add_mul, one_mul]; omega
  step with finish_row_spec hcpu P W1P G2 γ B hW1P hG hγ hγv w1 ct1 t1 c mp Arow zHat cHat t1i hrow hc hcb
    (hintVec (bv hints.val) OM.val i.val) hmp s2 hs2l' as ⟨w12, ct11, s3, hs3⟩
  have hs3l : s3.val.length = W1P.val := by
    have := congrArg List.length hs3
    rw [simpleBitPack_length] at this
    simp only [bv, List.length_map] at this
    rw [this]
    rcases hγv with ⟨_, h1, rfl⟩ | ⟨_, h1, rfl⟩ <;> rw [h1] <;> decide
  apply hQ
  have hwl : wp.val.length = 1024 := by simp
  rw [hback, Nat.add_mul, one_mul, ← hi5, ← hs3l, take_setSlice! _ _ _ (by rw [hs3l, hwl]; omega)]
  have e : bv (wp.val.take i5.val ++ s3.val) = bv (wp.val.take i5.val) ++ bv s3.val := List.map_append ..
  rw [e]
  exact congrArg _ hs3

/-- Inside an eight-entry group, all its active lanes still have the SHAKE
output for their matrix indices. On a boundary the buffer may be empty. -/
def Window (rho : List Byte) (L N next : ℕ) (buf : Batch) : Prop :=
  next % 8 ≠ 0 → ∀ i < N, i / 8 = next / 8 →
    bv (buf.val[i % 8]!).val = rind.spec.shake128 (seed rho L i) 840

theorem refill_spec (h : RunsSha3) {X PK SK Sig : Type}
    (P : mid.mldsa.Params X PK SK Sig) (K L : Usize)
    (hK : P.K = ok K) (hL : P.L = ok L) (hKv : K.val ≤ 8) (hLv : 0 < L.val ∧ L.val ≤ 7)
    (rho : Std.Array U8 32#usize) (idx lane : Usize) (buf : Batch)
    (hi : idx.val < K.val * L.val) (hl : lane.val = idx.val % 8)
    (hw : Window (bv rho.val) L.val (K.val * L.val) idx.val buf) :
    (if lane = 0#usize then do
      let (_, buf2) ← mid.mldsa.squeeze_batch P rho idx 8#usize buf
      ok buf2
    else ok buf) ⦃ r =>
      bv (r.val[lane.val]!).val = rind.spec.shake128 (seed (bv rho.val) L.val idx.val) 840 ∧
      Window (bv rho.val) L.val (K.val * L.val) (idx.val + 1) r ⦄ := by
  have next_window : ∀ b : Batch, (∀ i < K.val * L.val, i / 8 = idx.val / 8 →
      bv (b.val[i % 8]!).val = rind.spec.shake128 (seed (bv rho.val) L.val i) 840) →
      bv (b.val[lane.val]!).val = rind.spec.shake128 (seed (bv rho.val) L.val idx.val) 840 ∧
      Window (bv rho.val) L.val (K.val * L.val) (idx.val + 1) b :=
    fun b hb => ⟨by rw [hl]; exact hb _ hi rfl, fun hn i hni he => hb _ hni (by omega)⟩
  split_ifs with hz
  · have hz' : idx.val % 8 = 0 := by rw [← hl, hz]; rfl
    refine WP.spec_bind (squeeze_batch_spec h P K L hK hL hKv ⟨hLv.1, by omega⟩ rho idx 8#usize buf
      (by decide) hi) ?_
    rintro ⟨⟨count, xof⟩, b⟩ ⟨hc, _, _, hb⟩
    dsimp only at hc hb ⊢
    apply (WP.spec_ok _).mpr
    apply next_window
    intro i hni he
    have hc' : count.val = min (K.val * L.val - idx.val) 8 := hc
    rw [hb (i % 8) (by omega), show idx.val + i % 8 = i by omega]
  · simp only [WP.spec_ok]
    apply next_window
    exact hw (by rw [← hl]; scalar_tac)

/-- Extending a row preserves its prefix, whether the initial five blocks
sufficed or the entry needed the full sampler. -/
def RowPrefix (rho : List Byte) (L first t : ℕ) (rows : Slice Coeffs) : Prop :=
  rows.length = 7 ∧ ∀ n < t, Entry rho L (first + n) (rows.val[n]!)

theorem RowPrefix.push {rho : List Byte} {L first t : ℕ} {rows rows' : Slice Coeffs}
    (hr : RowPrefix rho L first t rows) (hl : rows'.length = rows.length)
    (hu : ∀ n < t, rows'.val[n]! = rows.val[n]!)
    (he : Entry rho L (first + t) (rows'.val[t]!)) :
    RowPrefix rho L first (t + 1) rows' := by
  refine ⟨hl.trans hr.1, fun n hn => ?_⟩
  by_cases h : n = t
  · exact h.symm ▸ he
  · rw [hu n (by omega)]
    exact hr.2 n (by omega)

theorem fill_row_spec (h : RunsSha3) {X PK SK Sig : Type}
    (P : mid.mldsa.Params X PK SK Sig) (K L : Usize)
    (hK : P.K = ok K) (hL : P.L = ok L) (hKv : K.val ≤ 8) (hLv : 0 < L.val ∧ L.val ≤ 7)
    (rho : Std.Array U8 32#usize)
    (bound : ℕ) (Pf : ℕ → List Zq) (hP : ∀ idx < K.val * L.val,
      rejNTTLoop [] (rind.spec.shake128 (seed (bv rho.val) L.val idx) bound) = some (Pf idx))
    (first : Usize) (rows : Slice Coeffs) (buf : Batch) (hf : first.val + L.val ≤ K.val * L.val)
    (hr : rows.length = 7) (hw : Window (bv rho.val) L.val (K.val * L.val) first.val buf) :
    mid.mldsa.fill_row P rho first rows buf ⦃ r =>
      RowPrefix (bv rho.val) L.val first.val L.val r.1 ∧
      Window (bv rho.val) L.val (K.val * L.val) (first.val + L.val) r.2 ⦄ := by
  unfold mid.mldsa.fill_row mid.mldsa.fill_row_loop
  simp only [hL, bind_ok]
  have hKL : K.val * L.val ≤ 56 := Nat.mul_le_mul hKv hLv.2
  apply range_loop (σ := Slice Coeffs × Batch) L.val (fun t g =>
      RowPrefix (bv rho.val) L.val first.val t g.1 ∧
      Window (bv rho.val) L.val (K.val * L.val) (first.val + t) g.2)
    _ _ { start := 0#usize, «end» := L } (rows, buf) rfl (by simp)
    ⟨⟨hr, fun n hn => by simp at hn⟩, hw⟩
  rintro it ⟨g, b⟩ he' hs' ⟨hg, hwin⟩
  simp only at hg hwin
  unfold mid.mldsa.fill_row_loop.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hgl := hg.1
    have hgv : g.val.length = 7 := hgl
    step as ⟨idx, hi⟩
    step as ⟨lane, hl⟩
    rw [← hi] at hwin
    step with refill_spec h P K L hK hL hKv hLv rho idx lane b (by omega) hl hwin as ⟨b1, hb, hnxt⟩
    have hnxt' : Window (bv rho.val) L.val (K.val * L.val) (first.val + it1.start.val) b1 := by
      rw [hst, ← Nat.add_assoc, ← hi]; exact hnxt
    step as ⟨mp, back, hmp, hback⟩
    step as ⟨a, ha⟩
    simp only [lift, bind_ok, mid.mldsa.N]
    have ha' : a = b1.val[lane.val]! := by rw [ha, getElem!_pos b1.val _ (by simp; omega)]
    have hsl : a.to_slice.length = 840 := by
      show a.to_slice.val.length = 840
      rw [Std.Array.val_to_slice]; exact a.property
    step with rej_uniform_spec h.mldsa [] mp 0#usize a.to_slice (by rw [hsl]) (by rw [hsl])
      ⟨by simp, fun k hk => by simp at hk⟩ as ⟨i, mp1, hf1⟩
    have hbl : (back mp1).length = g.length := by rw [hback]; simp [Slice.length]
    have hup : ∀ n < it.start.val, (back mp1).val[n]! = g.val[n]! := by
      intro n hn
      rw [hback, Slice.set_val_eq, getElem!_set_ne _ _ _ _ (by omega)]
    split_ifs with hfull
    · have hacc : acc a.to_slice.val = accB (rind.spec.shake128 (seed (bv rho.val) L.val idx.val) 840) := by
        rw [Std.Array.val_to_slice, ha', acc, hb]
      rw [List.nil_append, hacc] at hf1
      obtain ⟨c, hc3, hc, hv⟩ := lane_full _ 840 (by decide) mp1 i hf1 (by rw [hfull]; decide)
      step as ⟨mp2, back2, hmp2, hback2⟩
      step with mldsa_nttunpack_spec h.mldsa mp2 as ⟨mp3, hmp3⟩
      have hgv' : (back mp1).val.length = 7 := hbl.trans hgl
      have hm : mp2 = mp1 := by
        rw [hmp2, ← getElem!_pos (back mp1).val _ (by omega), hback, Slice.set_val_eq,
          getElem!_set_self _ _ _ (by omega)]
      refine ⟨by rw [he1]; exact he', hst, by omega, ?_, hnxt'⟩
      rw [hst]
      apply hg.push
      · rw [hback2]; simp [Slice.length, hgv', hgv]
      · intro n hn
        rw [hback2, Slice.set_val_eq, getElem!_set_ne _ _ _ _ (by omega), hup n hn]
      · rw [hback2, Slice.set_val_eq, getElem!_set_self _ _ _ (by omega), ← hi]
        exact ⟨c, hc3, hc, fun k hk => by dsimp only; rw [hmp3 k hk, hm]; exact hv k hk⟩
    · step with expand_one_spec h P L hL hLv.1 rho idx (back mp1) it.start (by omega) bound (Pf idx.val)
        (hP _ (by omega)) as ⟨g', hl', hu, he⟩
      refine ⟨by rw [he1]; exact he', hst, by omega, ?_, hnxt'⟩
      rw [hst]
      refine hg.push (hl'.trans hbl) (fun n hn => (hu n (by omega)).trans (hup n hn)) ?_
      rwa [hi] at he
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = L.val := by omega
    rw [this] at hg hwin
    exact ⟨hg, hwin⟩

theorem fill_row_dspec (h : RunsSha3) {X PK SK Sig : Type}
    (P : mid.mldsa.Params X PK SK Sig) (K L : Usize)
    (hK : P.K = ok K) (hL : P.L = ok L) (hKv : K.val ≤ 8) (hLv : 0 < L.val ∧ L.val ≤ 7)
    (rho : Std.Array U8 32#usize)
    (first : Usize) (rows : Slice Coeffs) (buf : Batch) (hf : first.val + L.val ≤ K.val * L.val)
    (hr : rows.length = 7) (hw : Window (bv rho.val) L.val (K.val * L.val) first.val buf) :
    mid.mldsa.fill_row P rho first rows buf ⦃ r =>
      RowPrefix (bv rho.val) L.val first.val L.val r.1 ∧
      Window (bv rho.val) L.val (K.val * L.val) (first.val + L.val) r.2 ⦄div := by
  unfold mid.mldsa.fill_row mid.mldsa.fill_row_loop
  simp only [hL, bind_ok]
  have hKL : K.val * L.val ≤ 56 := Nat.mul_le_mul hKv hLv.2
  refine loop_dspec (fun (x : core.ops.range.Range Usize × Slice Coeffs × Batch) =>
      x.1.end.val = L.val ∧ x.1.start.val ≤ L.val ∧
      RowPrefix (bv rho.val) L.val first.val x.1.start.val x.2.1 ∧
      Window (bv rho.val) L.val (K.val * L.val) (first.val + x.1.start.val) x.2.2)
    _ _ ?_ ({ start := 0#usize, «end» := L }, rows, buf)
    ⟨rfl, by simp, ⟨hr, fun n hn => by simp at hn⟩, hw⟩
  rintro ⟨it, g, b⟩ ⟨he', hs', hg, hwin⟩
  simp only at he' hs' hg hwin ⊢
  unfold mid.mldsa.fill_row_loop.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hgl := hg.1
    have hgv : g.val.length = 7 := hgl
    step as ⟨idx, hi⟩
    step as ⟨lane, hl⟩
    rw [← hi] at hwin
    step with refill_spec h P K L hK hL hKv hLv rho idx lane b (by omega) hl hwin as ⟨b1, hb, hnxt⟩
    have hnxt' : Window (bv rho.val) L.val (K.val * L.val) (first.val + it1.start.val) b1 := by
      rw [hst, ← Nat.add_assoc, ← hi]; exact hnxt
    step as ⟨mp, back, hmp, hback⟩
    step as ⟨a, ha⟩
    simp only [lift, bind_ok, mid.mldsa.N]
    have ha' : a = b1.val[lane.val]! := by rw [ha, getElem!_pos b1.val _ (by simp; omega)]
    have hsl : a.to_slice.length = 840 := by
      show a.to_slice.val.length = 840
      rw [Std.Array.val_to_slice]; exact a.property
    step with rej_uniform_spec h.mldsa [] mp 0#usize a.to_slice (by rw [hsl]) (by rw [hsl])
      ⟨by simp, fun k hk => by simp at hk⟩ as ⟨i, mp1, hf1⟩
    have hbl : (back mp1).length = g.length := by rw [hback]; simp [Slice.length]
    have hup : ∀ n < it.start.val, (back mp1).val[n]! = g.val[n]! := by
      intro n hn
      rw [hback, Slice.set_val_eq, getElem!_set_ne _ _ _ _ (by omega)]
    split_ifs with hfull
    · have hacc : acc a.to_slice.val = accB (rind.spec.shake128 (seed (bv rho.val) L.val idx.val) 840) := by
        rw [Std.Array.val_to_slice, ha', acc, hb]
      rw [List.nil_append, hacc] at hf1
      obtain ⟨c, hc3, hc, hv⟩ := lane_full _ 840 (by decide) mp1 i hf1 (by rw [hfull]; decide)
      step as ⟨mp2, back2, hmp2, hback2⟩
      step with mldsa_nttunpack_spec h.mldsa mp2 as ⟨mp3, hmp3⟩
      have hgv' : (back mp1).val.length = 7 := hbl.trans hgl
      have hm : mp2 = mp1 := by
        rw [hmp2, ← getElem!_pos (back mp1).val _ (by omega), hback, Slice.set_val_eq,
          getElem!_set_self _ _ _ (by omega)]
      apply (WP.dspec_ok _).mpr
      dsimp only
      refine ⟨by rw [he1]; exact he', by omega, ?_, hnxt'⟩
      rw [hst]
      apply hg.push
      · rw [hback2]; simp [Slice.length, hgv', hgv]
      · intro n hn
        rw [hback2, Slice.set_val_eq, getElem!_set_ne _ _ _ _ (by omega), hup n hn]
      · rw [hback2, Slice.set_val_eq, getElem!_set_self _ _ _ (by omega), ← hi]
        exact ⟨c, hc3, hc, fun k hk => by dsimp only; rw [hmp3 k hk, hm]; exact hv k hk⟩
    · step with expand_one_dspec h P L hL hLv.1 rho idx (back mp1) it.start (by omega) as ⟨g', hl', hu, he⟩
      apply (WP.dspec_ok _).mpr
      dsimp only
      refine ⟨by rw [he1]; exact he', by omega, ?_, hnxt'⟩
      rw [hst]
      refine hg.push (hl'.trans hbl) (fun n hn => (hu n (by omega)).trans (hup n hn)) ?_
      rwa [hi] at he
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.dspec_ok]
    have : it.start.val = L.val := by omega
    rw [this] at hg hwin
    exact ⟨hg, hwin⟩

/-- A row whose entries of `Â` are in `rows` from the start, for whatever takes
it on. -/
theorem fresh_row_spec (hcpu : MlDsaRoutines.Simd) (L : Usize) (hL : L.val = 4 ∨ L.val = 5 ∨ L.val = 7)
    (z : Std.Array Coeffs 7#usize) (zHat : List Poly) (hzl : zHat.length = L.val)
    (hz : ∀ m < L.val, nttPoly (z.val[m]!) = zHat[m]! ∧ ∀ j < 256, |((z.val[m]!).val[j]!).val| ≤ 75423752)
    (pk : Slice U8) (i : Usize) (hpk : 32 + 320 * (i.val + 1) ≤ pk.length) (w1 : Coeffs)
    (rows : Slice Coeffs) (hat : L.val ≤ rows.length)
    (Arow : List Poly) (hAl : Arow.length = L.val)
    (hA : ∀ m < L.val, ∀ j < 256, ((rows.val[m]!).val[layout j]!).val = (((Arow[m]!)[j]!).val : ℤ))
    {α : Type} (k : Usize → Coeffs → Coeffs → Result α) (Q : α → Prop)
    (hk : ∀ i5 w t1, i5.val = i.val + 1 → RowOk Arow zHat (t1Row pk.val i.val) w t1 → k i5 w t1 ⦃ Q ⦄) :
    (do
      let s ←
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Coeffs) rows
          { «end» := L }
      let s1 ←
        core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Coeffs)) z
          { «end» := L }
      let w12 ← low.x86_64.mldsa.mldsa_pointwise_acc w1 s s1
      let i3 ← i * mid.mldsa.T1_PACKED
      let i4 ← mid.mldsa.SEED_LEN + i3
      let i5 ← i + 1#usize
      let i6 ← i5 * mid.mldsa.T1_PACKED
      let i7 ← mid.mldsa.SEED_LEN + i6
      let s2 ←
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) pk
          { start := i4, «end» := i7 }
      let t11 ← mid.mldsa.t1_hat s2
      k i5 w12 t11) ⦃ Q ⦄ := by
  have hzl7 : z.to_slice.length = 7 := by simp
  have hLz : L.val ≤ 7 := by omega
  have hrl : rows.val.length = rows.length := rfl
  have hpkm : pk.length ≤ Usize.max := by scalar_tac
  have hrm : rows.length ≤ Usize.max := by scalar_tac
  simp only [mid.mldsa.T1_PACKED, mid.mldsa.SEED_LEN]
  step as ⟨s, hs, hsl⟩
  step as ⟨s1, hs1, hs1l⟩
  step with acc_row_spec hcpu L hL z zHat hzl hz Arow hAl w1 s s1 (by rw [hsl])
    (fun m hm j hj => by
      rw [hs, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]
      simpa using hA m hm j hj)
    (by rw [hs1, Std.Array.val_to_slice, List.slice, List.drop_zero, Nat.sub_zero]) (by rw [hs1l]) as ⟨w, hw⟩
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  step as ⟨s2, hs2, hs2l⟩
  have hs2v : s2.val = (pk.val.drop (32 + 320 * i.val)).take 320 := by
    rw [hs2, List.slice, show i7.val - i4.val = 320 by omega, show i4.val = 32 + 320 * i.val by omega]
  step with t1_hat_spec hcpu s2 (by rw [hs2l]; omega) as ⟨t1, ht1, ht1b⟩
  exact hk i5 w t1 hi5 (hw t1 _ (by rw [ht1, hs2v, t1Row]) ht1b)

/-- A row from a kept expansion, for whatever takes it on. -/
theorem kept_row_spec (hcpu : MlDsaRoutines.Simd) (K L : Usize) (hL : L.val = 4 ∨ L.val = 5 ∨ L.val = 7)
    (hK : K.val ≤ 8)
    (z : Std.Array Coeffs 7#usize) (zHat : List Poly) (hzl : zHat.length = L.val)
    (hz : ∀ m < L.val, nttPoly (z.val[m]!) = zHat[m]! ∧ ∀ j < 256, |((z.val[m]!).val[j]!).val| ≤ 75423752)
    (pk : Slice U8) (Ahat : List (List Poly)) (hAl : ∀ i < K.val, (Ahat[i]!).length = L.val)
    (e : Slice Coeffs) (he : Expansion pk K.val L.val Ahat e) (i : Usize) (hi : i.val < K.val) (w1 : Coeffs)
    {α : Type} (k : Usize → Coeffs → Coeffs → Result α) (Q : α → Prop)
    (hk : ∀ i2 w t1, i2.val = i.val + 1 → RowOk (Ahat[i.val]!) zHat (t1Row pk.val i.val) w t1 → k i2 w t1 ⦃ Q ⦄) :
    (do
      let i1 ← i * L
      let i2 ← i + 1#usize
      let i3 ← i2 * L
      let s ←
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Coeffs) e
          { start := i1, «end» := i3 }
      let s1 ←
        core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Coeffs)) z
          { «end» := L }
      let w12 ← low.x86_64.mldsa.mldsa_pointwise_acc w1 s s1
      let i4 ← K * L
      let i5 ← i4 + i
      let t11 ← Slice.index_usize e i5
      k i2 w12 t11) ⦃ Q ⦄ := by
  obtain ⟨hel, heA, heT⟩ := he
  have hzl7 : z.to_slice.length = 7 := by simp
  have hLz : L.val ≤ 7 := by omega
  have hvl : e.val.length = e.length := rfl
  have hKL : K.val * L.val ≤ 56 := Nat.mul_le_mul hK (show L.val ≤ 7 by omega)
  have hrow : (i.val + 1) * L.val ≤ K.val * L.val := Nat.mul_le_mul_right _ (by omega)
  have hsucc : (i.val + 1) * L.val = i.val * L.val + L.val := by rw [Nat.add_mul, one_mul]
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have hi2' : i2.val * L.val = i.val * L.val + L.val := by rw [hi2, hsucc]
  step as ⟨i3, hi3⟩
  step as ⟨s, hs, hsl⟩
  step as ⟨s1, hs1, hs1l⟩
  step with acc_row_spec hcpu L hL z zHat hzl hz (Ahat[i.val]!) (hAl _ hi) w1 s s1 (by rw [hsl]; omega)
    (fun m hm j hj => by
      rw [hs, List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩, hi1]
      exact heA i.val hi m hm j hj)
    (by rw [hs1, Std.Array.val_to_slice, List.slice, List.drop_zero, Nat.sub_zero]) (by rw [hs1l]) as ⟨w, hw⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨t1, ht1⟩
  have ht1' : t1 = e.val[K.val * L.val + i.val]! := by
    rw [ht1, ← getElem!_pos e.val _ (by omega), hi5, hi4]
  exact hk i2 w t1 hi2 (hw t1 _ (by rw [ht1']; exact (heT _ hi).1) (by rw [ht1']; exact (heT _ hi).2))

/-- `w1_packed` holds the first `t` rows of `w'₁`, packed. -/
def Packed (W1P OM γ B : ℕ) (pk hints : List U8) (Ahat : List (List Poly)) (zHat : List Poly) (cHat : Poly)
    (t : ℕ) (wp : Std.Array U8 1024#usize) : Prop :=
  bv (wp.val.take (t * W1P)) = (List.range t).flatMap fun i =>
    simpleBitPack (w1Row γ (hintVec (bv hints) OM i) (wApprox (Ahat[i]!) zHat cHat (t1Row pk i))) B

theorem Packed.zero {W1P OM γ B : ℕ} {pk hints : List U8} {Ahat : List (List Poly)} {zHat : List Poly}
    {cHat : Poly} (wp : Std.Array U8 1024#usize) : Packed W1P OM γ B pk hints Ahat zHat cHat 0 wp := by
  simp [Packed, bv]

theorem Packed.push {W1P OM γ B : ℕ} {pk hints : List U8} {Ahat : List (List Poly)} {zHat : List Poly}
    {cHat : Poly} {t : ℕ} {wp wp' : Std.Array U8 1024#usize}
    (h : Packed W1P OM γ B pk hints Ahat zHat cHat t wp)
    (hwp : bv (wp'.val.take ((t + 1) * W1P)) = bv (wp.val.take (t * W1P)) ++
      simpleBitPack (w1Row γ (hintVec (bv hints) OM t) (wApprox (Ahat[t]!) zHat cHat (t1Row pk t))) B) :
    Packed W1P OM γ B pk hints Ahat zHat cHat (t + 1) wp' := by
  rw [Packed, hwp, h, List.range_succ, List.flatMap_append]
  simp

/-- `verify_expanded`'s loop over a kept expansion writes each row of `w'₁`,
packed. -/
theorem kept_rows_spec (h : RunsSha3) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (K L : Usize)
    (OM W1P : Usize) (G2 : I32) (γ B : ℕ)
    (hO : P.OMEGA = ok OM) (hW1P : P.W1_PACKED = ok W1P) (hG : P.GAMMA2 = ok G2) (hγ : (γ : ℤ) = G2.val)
    (hγv : (γ = 95232 ∧ W1P.val = 192 ∧ B = 43) ∨ (γ = 261888 ∧ W1P.val = 128 ∧ B = 15))
    (hL : L.val = 4 ∨ L.val = 5 ∨ L.val = 7) (hKv : K.val ≤ 8) (hKW : K.val * W1P.val ≤ 1024)
    (pk : Slice U8)
    (z : Std.Array Coeffs 7#usize) (zHat : List Poly) (hzl : zHat.length = L.val)
    (hz : ∀ m < L.val, nttPoly (z.val[m]!) = zHat[m]! ∧ ∀ j < 256, |((z.val[m]!).val[j]!).val| ≤ 75423752)
    (c : Coeffs) (cHat : Poly) (hc : nttPoly c = cHat) (hcb : ∀ j < 256, |(c.val[j]!).val| ≤ 75423752)
    (hints : Slice U8) (hhl : hints.length = OM.val + K.val) (hh : HintsOk (bv hints.val) OM.val K.val)
    (Ahat : List (List Poly)) (hAl : ∀ i < K.val, (Ahat[i]!).length = L.val)
    (kept : Slice Coeffs) (hkept : Expansion pk K.val L.val Ahat kept)
    (wp0 : Std.Array U8 1024#usize) (w1 ct1 : Coeffs) :
    mid.mldsa.verify_expanded_loop0 P { start := 0#usize, «end» := K } kept z K L hints c wp0 w1 ct1
      ⦃ r => Packed W1P.val OM.val γ B pk.val hints.val Ahat zHat cHat K.val r ⦄ := by
  unfold mid.mldsa.verify_expanded_loop0
  apply range_loop' (σ := Std.Array U8 1024#usize × Coeffs × Coeffs) K.val
    (fun t g => Packed W1P.val OM.val γ B pk.val hints.val Ahat zHat cHat t g.1)
    _ _ _ { start := 0#usize, «end» := K } (wp0, w1, ct1) rfl (by simp) (Packed.zero wp0)
  rintro it ⟨wp, w1', ct1'⟩ he' hs' hinv
  simp only at hinv
  unfold mid.mldsa.verify_expanded_loop0.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hi : it.start.val < K.val := by omega
    simp only
    refine kept_row_spec h.mldsa K L hL hKv z zHat hzl hz pk Ahat hAl kept hkept it.start hi w1' _ _
      fun i2 w t1 hi2 hrow => ?_
    refine row_rest_spec h.mldsa P OM W1P G2 γ B hO hW1P hG hγ hγv K hKW hints hhl hh c cHat hc hcb
      it.start hi (Ahat[it.start.val]!) zHat (t1Row pk.val it.start.val) w ct1' t1 hrow wp i2 hi2
      (fun wp' w1'' ct1'' => ControlFlow.cont (it1, wp', w1'', ct1'')) _ fun wp' w1'' ct1'' hwp => ?_
    dsimp only
    exact ⟨by rw [he1]; exact he', hst, hi, by rw [hst]; exact hinv.push hwp⟩
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    rwa [show it.start.val = K.val by omega] at hinv

/-- `verify_expanded`'s loop that expands each row of `Â` writes each row of
`w'₁`, packed. -/
theorem fresh_rows_spec (h : RunsSha3) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (K L : Usize)
    (OM W1P : Usize) (G2 : I32) (γ B : ℕ)
    (hO : P.OMEGA = ok OM) (hW1P : P.W1_PACKED = ok W1P) (hG : P.GAMMA2 = ok G2) (hγ : (γ : ℤ) = G2.val)
    (hγv : (γ = 95232 ∧ W1P.val = 192 ∧ B = 43) ∨ (γ = 261888 ∧ W1P.val = 128 ∧ B = 15))
    (hK : P.K = ok K) (hPL : P.L = ok L)
    (hL : L.val = 4 ∨ L.val = 5 ∨ L.val = 7) (hKv : K.val ≤ 8) (hKW : K.val * W1P.val ≤ 1024)
    (pk : Slice U8) (hpk : 32 + 320 * K.val ≤ pk.length) (rho : Std.Array U8 32#usize)
    (z : Std.Array Coeffs 7#usize) (zHat : List Poly) (hzl : zHat.length = L.val)
    (hz : ∀ m < L.val, nttPoly (z.val[m]!) = zHat[m]! ∧ ∀ j < 256, |((z.val[m]!).val[j]!).val| ≤ 75423752)
    (c : Coeffs) (cHat : Poly) (hc : nttPoly c = cHat) (hcb : ∀ j < 256, |(c.val[j]!).val| ≤ 75423752)
    (hints : Slice U8) (hhl : hints.length = OM.val + K.val) (hh : HintsOk (bv hints.val) OM.val K.val)
    (p : Params) (b : Bounds) (hpk' : p.k = K.val) (hpl : p.ℓ = L.val) (Ahat : List (List Poly))
    (hA : expandA p b (bv rho.val) = some Ahat) (rows : Slice Coeffs) (hrows : rows.length = 7)
    (wp0 : Std.Array U8 1024#usize) (w1 ct1 : Coeffs) (buf0 : Batch) :
    mid.mldsa.verify_expanded_loop1 P { start := 0#usize, «end» := K } pk rho z L hints c wp0 rows buf0 w1 ct1
      ⦃ r => Packed W1P.val OM.val γ B pk.val hints.val Ahat zHat cHat K.val r.1 ⦄ := by
  have hAl : ∀ i < K.val, (Ahat[i]!).length = L.val := fun i hi => by
    rw [(expandA_shape p b _ Ahat hA).2 i (by omega), hpl]
  obtain ⟨Pf, hPe⟩ := expandA_entries p b _ K.val L.val hpk' hpl (by omega) Ahat hA
  unfold mid.mldsa.verify_expanded_loop1
  apply range_loop' (σ := Std.Array U8 1024#usize × Slice Coeffs × Batch × Coeffs × Coeffs) K.val
    (fun t g => g.2.1.length = 7 ∧ Window (bv rho.val) L.val (K.val * L.val) (t * L.val) g.2.2.1 ∧
      Packed W1P.val OM.val γ B pk.val hints.val Ahat zHat cHat t g.1)
    _ _ _ { start := 0#usize, «end» := K } (wp0, rows, buf0, w1, ct1) rfl (by simp)
    ⟨hrows, by simp [Window], Packed.zero wp0⟩
  rintro it ⟨wp, rows', buf, w1', ct1'⟩ he' hs' ⟨hr0, hw0, hinv⟩
  simp only at hr0 hw0 hinv
  unfold mid.mldsa.verify_expanded_loop1.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hi : it.start.val < K.val := by omega
    have hrowL : (it.start.val + 1) * L.val ≤ K.val * L.val := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at hrowL
    have hKL : K.val * L.val ≤ 56 := Nat.mul_le_mul hKv (show L.val ≤ 7 by omega)
    simp only
    step as ⟨i1, hi1⟩
    rw [← hi1] at hw0
    refine WP.spec_bind (fill_row_spec h P K L hK hPL hKv ⟨by omega, by omega⟩ rho b.rejNTT Pf
      (fun idx hidx => (hPe idx hidx).1) i1 rows' buf (by omega) hr0 hw0) ?_
    rintro ⟨rows2, buf2⟩ ⟨hrow2, hw2⟩
    dsimp only at hrow2 hw2 ⊢
    have hlen := hrow2.1
    refine fresh_row_spec h.mldsa L hL z zHat hzl hz pk it.start (by omega) w1' rows2 (by omega)
      (Ahat[it.start.val]!) (hAl _ hi) (fun m hm j hj =>
        Entry.eq hpk' hpl hA hi hm (by rw [← hi1]; exact hrow2.2 m hm) j hj) _ _ fun i5 w t1 hi5 hrow => ?_
    refine row_rest_spec h.mldsa P OM W1P G2 γ B hO hW1P hG hγ hγv K hKW hints hhl hh c cHat hc hcb
      it.start hi (Ahat[it.start.val]!) zHat (t1Row pk.val it.start.val) w ct1' t1 hrow wp i5 hi5
      (fun wp' w1'' ct1'' => ControlFlow.cont (it1, wp', rows2, buf2, w1'', ct1'')) _ fun wp' w1'' ct1'' hwp => ?_
    dsimp only
    refine ⟨by rw [he1]; exact he', hst, hi, hlen, ?_, by rw [hst]; exact hinv.push hwp⟩
    rw [hst, Nat.add_mul, one_mul, ← hi1]
    exact hw2
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    rwa [show it.start.val = K.val by omega] at hinv

/-- `ofInt` of a value below `q` keeps it. -/
theorem ofInt_val (v : ℤ) (h0 : 0 ≤ v) (hq : v < 8380417) : ((ofInt v : Zq).val : ℤ) = v := by
  rw [ofInt_eq_cast]
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  rw [Int.cast_natCast, Fin.val_natCast]
  exact_mod_cast Nat.mod_eq_of_lt (show m < 8380417 by omega)

/-- When the loop that expands `Â` returns, every entry of `Â` has 256
candidates within some bound. -/
theorem fresh_rows_dspec (h : RunsSha3) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (K L : Usize)
    (OM W1P : Usize) (G2 : I32) (γ B : ℕ)
    (hO : P.OMEGA = ok OM) (hW1P : P.W1_PACKED = ok W1P) (hG : P.GAMMA2 = ok G2) (hγ : (γ : ℤ) = G2.val)
    (hγv : (γ = 95232 ∧ W1P.val = 192 ∧ B = 43) ∨ (γ = 261888 ∧ W1P.val = 128 ∧ B = 15))
    (hK : P.K = ok K) (hPL : P.L = ok L)
    (hL : L.val = 4 ∨ L.val = 5 ∨ L.val = 7) (hKv : K.val ≤ 8) (hKW : K.val * W1P.val ≤ 1024)
    (pk : Slice U8) (hpk : 32 + 320 * K.val ≤ pk.length) (rho : Std.Array U8 32#usize)
    (z : Std.Array Coeffs 7#usize) (zHat : List Poly) (hzl : zHat.length = L.val)
    (hz : ∀ m < L.val, nttPoly (z.val[m]!) = zHat[m]! ∧ ∀ j < 256, |((z.val[m]!).val[j]!).val| ≤ 75423752)
    (c : Coeffs) (cHat : Poly) (hc : nttPoly c = cHat) (hcb : ∀ j < 256, |(c.val[j]!).val| ≤ 75423752)
    (hints : Slice U8) (hhl : hints.length = OM.val + K.val) (hh : HintsOk (bv hints.val) OM.val K.val)
    (rows : Slice Coeffs) (hrows : rows.length = 7) (wp0 : Std.Array U8 1024#usize) (w1 ct1 : Coeffs) (buf0 : Batch) :
    mid.mldsa.verify_expanded_loop1 P { start := 0#usize, «end» := K } pk rho z L hints c wp0 rows buf0 w1 ct1
      ⦃ _ => ∀ n < K.val * L.val, ∃ p, Entry (bv rho.val) L.val n p ⦄div := by
  unfold mid.mldsa.verify_expanded_loop1
  refine loop_dspec (fun (x : core.ops.range.Range Usize × Std.Array U8 1024#usize × Slice Coeffs × Batch ×
      Coeffs × Coeffs) => x.1.end.val = K.val ∧ x.1.start.val ≤ K.val ∧
      x.2.2.1.length = 7 ∧ Window (bv rho.val) L.val (K.val * L.val) (x.1.start.val * L.val) x.2.2.2.1 ∧
      ∀ n < x.1.start.val * L.val, ∃ p, Entry (bv rho.val) L.val n p)
    _ _ ?_ ({ start := 0#usize, «end» := K }, wp0, rows, buf0, w1, ct1)
    ⟨rfl, by simp, hrows, by simp [Window], fun n hn => by simp at hn⟩
  rintro ⟨it, wp, rows', buf, w1', ct1'⟩ ⟨he', hs', hr0, hw0, hprev⟩
  simp only at he' hs' hr0 hw0 hprev ⊢
  unfold mid.mldsa.verify_expanded_loop1.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hi : it.start.val < K.val := by omega
    have hrowL : (it.start.val + 1) * L.val ≤ K.val * L.val := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at hrowL
    have hKL : K.val * L.val ≤ 56 := Nat.mul_le_mul hKv (show L.val ≤ 7 by omega)
    simp only
    step as ⟨i1, hi1⟩
    rw [← hi1] at hw0
    refine WP.dspec_bind (fill_row_dspec h P K L hK hPL hKv ⟨by omega, by omega⟩ rho i1 rows' buf (by omega)
      hr0 hw0) ?_
    rintro ⟨rows2, buf2⟩ ⟨hrow2, hw2⟩
    dsimp only at hrow2 hw2 ⊢
    have hlen := hrow2.1
    let Arow := (List.range L.val).map fun m => nttPoly (rows2.val[m]!)
    refine WP.spec_dspec _ _ _ (fresh_row_spec h.mldsa L hL z zHat hzl hz pk it.start (by omega) w1' rows2 (by omega)
      Arow (by simp [Arow]) (fun m hm j hj => by
        have hb := Full.bound (hrow2.2 m hm) j hj
        rw [getElem!_pos Arow m (by simp [Arow]; omega)]
        simp only [Arow, List.getElem_map, List.getElem_range]
        rw [nttPoly_get _ _ hj, ofInt_val _ hb.1 hb.2]) _ _ fun i5 w t1 hi5 hrow => ?_)
    refine row_rest_spec h.mldsa P OM W1P G2 γ B hO hW1P hG hγ hγv K hKW hints hhl hh c cHat hc hcb
      it.start hi Arow zHat (t1Row pk.val it.start.val) w ct1' t1 hrow wp i5 hi5
      (fun wp' w1'' ct1'' => ControlFlow.cont (it1, wp', rows2, buf2, w1'', ct1'')) _ fun wp' w1'' ct1'' _ => ?_
    dsimp only
    refine ⟨by rw [he1]; exact he', by omega, ?_⟩
    rw [hst, Nat.add_mul, one_mul, ← hi1]
    refine ⟨hlen, hw2, fun n hn => ?_⟩
    by_cases hn' : n < i1.val
    · exact hprev _ (by omega)
    · have := hrow2.2 (n - i1.val) (by omega)
      rw [show i1.val + (n - i1.val) = n by omega] at this
      exact ⟨_, this⟩
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.dspec_ok]
    have e : it.start.val = K.val := by omega
    rw [e] at hprev
    exact hprev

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

/-- The end of `verify_expanded`: whether `c̃` is SHAKE256 of `μ` and the
packed `w'₁`. -/
theorem compare_spec (h : RunsSha3) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (K CT W1P : Usize) (hW1P : P.W1_PACKED = ok W1P) (hKW : K.val * W1P.val ≤ 1024) (hCTv : CT.val ≤ 64)
    (mu : Std.Array U8 64#usize) (sig : Slice U8) (hsig : CT.val ≤ sig.length)
    (w1p : Std.Array U8 1024#usize) (e : mid.mldsa.VerifyExpansion) :
    (do
      let h ← mid.sha3.Sponge.new 136#usize 31#u8
      let s1 ← lift (Std.Array.to_slice mu)
      let h1 ← mid.sha3.Sponge.absorb h s1
      let i4 ← P.W1_PACKED
      let i5 ← K * i4
      let s2 ←
        core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8)) w1p
          { «end» := i5 }
      let h2 ← mid.sha3.Sponge.absorb h1 s2
      let s3 ← mid.sha3.Shake.new h2
      let (s4, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice U8)) (Std.Array.repeat 64#usize 0#u8) { «end» := CT }
      let (_, s5) ← mid.sha3.Shake.read s3 s4
      let s6 ←
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) sig { «end» := CT }
      let c_tilde_prime1 := index_mut_back s5
      let s7 ←
        core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
          c_tilde_prime1 { «end» := CT }
      let b ← low.generic.ct_equal.ct_equal s6 s7
      if b then ok (core.result.Result.Ok (), e)
      else ok (core.result.Result.Err error.Error.BadSignature, e)) ⦃ r =>
      r.1 = if bv (sig.val.take CT.val) = shake256 (bv mu.val ++ bv (w1p.val.take (K.val * W1P.val))) CT.val
        then .Ok () else .Err .BadSignature ⦄ := by
  have hw1l : w1p.val.length = 1024 := by simp
  step with sponge_new_spec 136#usize (by decide) 31#u8 as ⟨sp, hsp⟩
  step as ⟨s1, hs1⟩
  subst hs1
  step with sponge_absorb_spec h (by decide) sp [] hsp mu.to_slice as ⟨sp1, hsp1⟩
  simp only [hW1P, bind_ok]
  step as ⟨i5, hi5⟩
  step as ⟨s5, hs5, hs5l⟩
  step with sponge_absorb_spec h (by decide) sp1 _ hsp1 s5 as ⟨sp2, hsp2⟩
  step with shake_new_spec (by decide) sp2 _ hsp2 as ⟨xof, hxof⟩
  step as ⟨s7, back, hs7, hs7l, hback⟩
  step with shake_read_spec h (by decide) xof _ 0 hxof s7 as ⟨xof1, s8, hs8l, hs8, hxof1⟩
  step as ⟨s9, hs9, hs9l'⟩
  step as ⟨s10, hs10, hs10l⟩
  have h6 : s9.val = sig.val.take CT.val := by rw [hs9, List.slice, List.drop_zero, Nat.sub_zero]
  have hs8v : s8.val.length = CT.val := by rw [show s8.val.length = s8.length from rfl, hs8l, hs7l]
  have h7 : s10.val = s8.val := by
    have e := take_setSlice! (Array.repeat 64#usize 0#u8).val s8.val 0 (by simp; omega)
    rw [Nat.zero_add] at e
    rw [hs10, Std.Array.val_to_slice, hback, List.slice, List.drop_zero, Nat.sub_zero, ← hs8v, e]
    simp
  have hm : bv s10.val = shake256 (bv mu.val ++ bv (w1p.val.take (K.val * W1P.val))) CT.val := by
    have hs5v : bv s5.val = bv (w1p.val.take (K.val * W1P.val)) := by
      rw [hs5, Std.Array.val_to_slice, List.slice, List.drop_zero, Nat.sub_zero, hi5]
    rw [h7, hs8, List.drop_zero, Nat.zero_add, hs7l, List.nil_append, hs5v, Std.Array.val_to_slice]
    rfl
  rw [← h6, ← hm]
  -- armv7: have hs9l : s9.length < 2 ^ 32 := by
  -- armv7:   show s9.val.length < _
  -- armv7:   rw [h6, List.length_take]
  -- armv7:   omega
  step with ct_equal_spec h.2.1 s9 s10 /- armv7: hs9l -/ as ⟨b, hb⟩
  subst hb
  simp only [bytes_inj]
  by_cases hc : s9.val = s10.val <;> simp [hc]

/-- What `verify_expanded` takes `Â` and `t₁` from is `pk`'s: its expansion, or
the `ρ` to expand each row of `Â` from. -/
def Source (pk : Slice U8) (K L : ℕ) (Ahat : List (List Poly)) : mid.mldsa.VerifyExpansion → Prop
  | .Kept kept => Expansion pk K L Ahat kept
  | .Streaming rho rows _ => bv rho.val = bv (pk.val.take 32) ∧ rows.length = 7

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
    (pk : Slice U8) (hpkl : 32 + 320 * K.val ≤ pk.length)
    (p : Params) (b : Bounds) (hpk' : p.k = K.val) (hpl : p.ℓ = L.val) (Ahat : List (List Poly))
    (hA : expandA p b (bv (pk.val.take 32)) = some Ahat) (e : mid.mldsa.VerifyExpansion)
    (he : Source pk K.val L.val Ahat e)
    (mu : Std.Array U8 64#usize) (sig : Slice U8)
    (hsig : sig.length = CT.val + L.val * ZP.val + OM.val + K.val)
    (hh : HintsOk (bv (sig.val.drop (CT.val + L.val * ZP.val))) OM.val K.val)
    (bound : ℕ) (c : IPoly) (hc : sampleInBall TAU.val bound (bv (sig.val.take CT.val)) = some c)
    (z : Std.Array Coeffs 7#usize) (zHat : List Poly) (hzl : zHat.length = L.val)
    (hz : ∀ m < L.val, nttPoly (z.val[m]!) = zHat[m]! ∧ ∀ j < 256, |((z.val[m]!).val[j]!).val| ≤ 75423752) :
    mid.mldsa.verify_expanded P pk e mu sig z ⦃ r =>
      r.1 = if bv (sig.val.take CT.val) = shake256 (bv mu.val ++ (List.range K.val).flatMap fun i =>
          simpleBitPack (w1Row γ (hintVec (bv (sig.val.drop (CT.val + L.val * ZP.val))) OM.val i)
            (wApprox (Ahat[i]!) zHat (ntt (toRq c)) (t1Row pk.val i))) B) CT.val
        then .Ok () else .Err .BadSignature ⦄ := by
  unfold mid.mldsa.verify_expanded
  simp only [hK, hL, hZ, hCT, bind_ok]
  have hLZ : L.val * ZP.val ≤ sig.length := by omega
  step as ⟨i1, hi1⟩
  step as ⟨i3, hi3⟩
  step as ⟨hints, hints_post, hhl'⟩
  step as ⟨s, hs, hsl⟩
  have hsv : s.val = sig.val.take CT.val := by rw [hs, List.slice, List.drop_zero, Nat.sub_zero]
  have hhv : hints.val = sig.val.drop (CT.val + L.val * ZP.val) := by rw [hints_post, hi3, hi1]
  have hhl : hints.length = OM.val + K.val := by rw [hhl', hi3, hi1]; omega
  step with sample_in_ball_spec h P TAU hT hTv s bound c (by rw [hsv]; exact hc) as ⟨cr, hcr⟩
  have hcb := sampleInBall_bound _ _ _ c hc
  step with mldsa_ntt_spec h.mldsa cr (fun k hk => by rw [hcr k hk]; exact le_trans (hcb k hk) (by norm_num))
    as ⟨a1, ha1, ha1b⟩
  rw [toPoly_toRq cr c hcr] at ha1
  rw [← hhv] at hh ⊢
  cases e with
  | Kept kept =>
    simp only
    refine WP.spec_bind (kept_rows_spec h P K L OM W1P G2 γ B hO hW1P hG hγ hγv hLv hKv hKW pk z zHat hzl hz a1
      (ntt (toRq c)) ha1 ha1b hints hhl hh Ahat (fun i hi => by
        rw [(expandA_shape p b _ Ahat hA).2 i (by omega), hpl]) kept he _ _ _) fun w1p hw1p => ?_
    rw [← show _ = _ from hw1p]
    exact compare_spec h P K CT W1P hW1P hKW hCTv mu sig (by omega) w1p _
  | Streaming rho rows buf =>
    simp only
    refine WP.spec_bind (fresh_rows_spec h P K L OM W1P G2 γ B hO hW1P hG hγ hγv hK hL hLv hKv hKW pk hpkl rho z
      zHat hzl hz a1 (ntt (toRq c)) ha1 ha1b hints hhl hh p b hpk' hpl Ahat (by rw [he.1]; exact hA) rows he.2
      _ _ _ _) ?_
    rintro ⟨w1p, rows1, buf1⟩ hw1p
    rw [← show _ = _ from hw1p]
    exact compare_spec h P K CT W1P hW1P hKW hCTv mu sig (by omega) w1p _

/-- `verify_streaming` is `verify_expanded` streaming from `pk`'s `ρ`. -/
theorem verify_streaming_eq {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (pk : Slice U8)
    (hpk : 32 ≤ pk.length) (mu : Std.Array U8 64#usize) (sig : Slice U8) (z : Std.Array Coeffs 7#usize) :
    ∃ rho rows buf, bv rho.val = bv (pk.val.take 32) ∧ rows.length = 7 ∧
      mid.mldsa.verify_streaming P pk mu sig z = (do
        let (r, _) ← mid.mldsa.verify_expanded P pk (.Streaming rho rows buf) mu sig z
        ok r) := by
  obtain ⟨s1, p1, hs1, hs1l⟩ := eq_ok_of_spec (m := core.slice.index.Slice.index
    (core.slice.index.SliceIndexRangeToUsizeSlice U8) pk { «end» := mid.mldsa.SEED_LEN })
    (p := fun r => r.val = pk.val.take 32 ∧ r.length = 32) (by
      simp only [mid.mldsa.SEED_LEN]
      step as ⟨s1, hs1, hs1l⟩
      exact ⟨by rw [hs1, List.slice, List.drop_zero, Nat.sub_zero], hs1l⟩)
  obtain ⟨s2, p2, hs2⟩ := eq_ok_of_spec (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8
    (Std.Array.repeat 32#usize 0#u8).to_slice s1 (by rw [hs1l]; simp))
  subst hs2
  refine ⟨(Std.Array.repeat 32#usize 0#u8).from_slice s2,
    (Std.Array.repeat 7#usize low.generic.mldsa_poly.MldsaPoly.ZERO).to_slice,
    Std.Array.repeat 8#usize (Std.Array.repeat 840#usize 0#u8), ?_, ?_, ?_⟩
  · rw [Std.Array.from_slice_val _ _ hs1l, hs1]
  · simp
  · unfold mid.mldsa.verify_streaming
    simp only [lift, bind_ok, Std.Array.to_slice_mut]
    exact (bind_of_ok p1 _).trans (bind_of_ok p2 _)

/-! ## `verify_internal` -/

/-- `expand_public`'s loop writes each `t̂₁[i]` after `Â`. -/
theorem expand_public_loop_spec (hcpu : MlDsaRoutines.Simd) (K : Usize) (hKv : K.val ≤ 8) (pk : Slice U8)
    (hpk : 32 + 320 * K.val ≤ pk.length) (kl : Usize) (hkl : kl.val ≤ 64) (e : Slice Coeffs)
    (he : e.length = kl.val + K.val) :
    mid.mldsa.expand_public_loop { start := 0#usize, «end» := K } pk kl e ⦃ r =>
      r.length = e.length ∧ (∀ i < kl.val, r.val[i]! = e.val[i]!) ∧
      ∀ i < K.val, nttPoly (r.val[kl.val + i]!) = t1Row pk.val i ∧
        ∀ j < 256, |((r.val[kl.val + i]!).val[j]!).val| ≤ 75423752 ⦄ := by
  unfold mid.mldsa.expand_public_loop
  apply range_loop' (σ := Slice Coeffs) K.val
    (fun t (g : Slice Coeffs) => g.length = e.length ∧ (∀ i < kl.val, g.val[i]! = e.val[i]!) ∧
      ∀ i < t, nttPoly (g.val[kl.val + i]!) = t1Row pk.val i ∧
        ∀ j < 256, |((g.val[kl.val + i]!).val[j]!).val| ≤ 75423752)
    _ _ _ { start := 0#usize, «end» := K } e rfl (by simp) ⟨rfl, fun _ _ => rfl, fun i hi => by simp at hi⟩
  rintro it g he' hs' ⟨hgl, hpre, hrows⟩
  unfold mid.mldsa.expand_public_loop.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    have hi : it.start.val < K.val := by omega
    simp only [mid.mldsa.T1_PACKED, mid.mldsa.SEED_LEN]
    step*
    have hs : s.val = (pk.val.drop (32 + 320 * it.start.val)).take 320 := by
      rw [s_post, List.slice, i2_post, i5_post, i1_post, i4_post, i3_post,
        show 32 + (it.start.val + 1) * 320 - (32 + it.start.val * 320) = 320 by omega,
        show 32 + it.start.val * 320 = 32 + 320 * it.start.val by omega]
    step with t1_hat_spec hcpu s (by rw [s_post1, i5_post, i4_post, i3_post, i2_post, i1_post]; omega)
      as ⟨mp, hmp, hmpb⟩
    step as ⟨i6, hi6⟩
    have hgl' : g.val.length = kl.val + K.val := by rw [show g.val.length = g.length from rfl, hgl, he]
    step as ⟨s1, hs1⟩
    have hget : ∀ j, s1.val[j]! = if i6.val = j then mp else g.val[j]! := fun j => by
      rw [hs1, Slice.set_val_eq, list_set_getElem! _ _ _ (by omega)]
    refine ⟨by rw [he1]; exact he', hst, hi, ?_, fun i hi' => ?_, fun i hi' => ?_⟩
    · rw [hs1, ← hgl]
      simp
    · rw [hget, ite_eq_right (by omega)]
      exact hpre i hi'
    · rw [hget]
      by_cases hie : i = it.start.val
      · subst hie
        rw [ite_eq_left (by omega), hmp, hs, t1Row]
        exact ⟨rfl, hmpb⟩
      · rw [ite_eq_right (by omega)]
        exact hrows i (by omega)
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = K.val := by omega
    rw [this] at hrows
    exact ⟨hgl, hpre, hrows⟩

/-- `expand_public`: `Â`, then each `t̂₁[i]` after it. -/
theorem expand_public_spec (h : RunsSha3) {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (K L : Usize) (hK : P.K = ok K) (hL : P.L = ok L) (hKv : K.val ≤ 8) (hLv : 0 < L.val ∧ L.val ≤ 8)
    (pk : Slice U8) (hpk : 32 + 320 * K.val ≤ pk.length)
    (p : Params) (b : Bounds) (hpk' : p.k = K.val) (hpl : p.ℓ = L.val) (Ahat : List (List Poly))
    (hA : expandA p b (bv (pk.val.take 32)) = some Ahat) :
    mid.mldsa.expand_public P pk ⦃ s => s.length = K.val * L.val + K.val ∧
      (∀ i < K.val, ∀ m < L.val, ∀ j < 256,
        ((s.val[i * L.val + m]!).val[layout j]!).val = ((((Ahat[i]!)[m]!)[j]!).val : ℤ)) ∧
      ∀ i < K.val, nttPoly (s.val[K.val * L.val + i]!) = t1Row pk.val i ∧
        ∀ j < 256, |((s.val[K.val * L.val + i]!).val[j]!).val| ≤ 75423752 ⦄ := by
  unfold mid.mldsa.expand_public mid.mldsa.public_expansion_len
  simp only [hK, hL, bind_ok]
  have hclone : low.generic.mldsa_poly.MldsaPoly.Insts.CoreCloneClone.clone
      low.generic.mldsa_poly.MldsaPoly.ZERO = ok low.generic.mldsa_poly.MldsaPoly.ZERO := rfl
  have hKL : K.val * L.val ≤ 64 := Nat.mul_le_mul hKv hLv.2
  step*
  simp only [alloc.vec.Vec.into_boxed_slice, lift, bind_ok, mid.mldsa.SEED_LEN, Std.Array.to_slice_mut]
  step as ⟨s1, hs1, hs1l⟩
  step as ⟨s2, hs2⟩
  have hvd : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
  have hvl : v.deref.length = K.val * L.val + K.val := by
    rw [show v.deref.length = v.deref.val.length from rfl, hvd, v_post, List.length_replicate, i3_post, x_post]
  step as ⟨s3, back, hs3, hs3l, hback⟩
  have hrho : bv ((Array.repeat 32#usize 0#u8).from_slice s2).val = bv (pk.val.take 32) := by
    rw [Std.Array.from_slice_val _ _ (by rw [hs2]; exact hs1l), hs2, hs1, List.slice, List.drop_zero,
      Nat.sub_zero]
  step with expand_a_spec h P K L hK hL hKv hLv _ s3 (by rw [hs3l, i2_post]) p b hpk' hpl Ahat
    (by rw [hrho]; exact hA) as ⟨s4, hs4l, hs4⟩
  have hbl : (back s4).length = K.val * L.val + K.val := by
    rw [show (back s4).length = (back s4).val.length from rfl, hback, List.length_setSlice!, ← hvl]
  apply WP.spec_mono (expand_public_loop_spec h.mldsa K hKv pk hpk i2 (by omega) (back s4) (by rw [hbl, i2_post]))
  rintro r ⟨hrl, hpre, hrows⟩
  rw [i2_post] at hpre hrows
  refine ⟨by rw [hrl, hbl], fun i hi m hm j hj => ?_, hrows⟩
  have hidx : i * L.val + m < K.val * L.val := by
    have := Nat.mul_le_mul_right L.val (show i + 1 ≤ K.val by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  rw [hpre _ hidx, hback, List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by
    rw [Nat.sub_zero, show s4.val.length = s4.length from rfl, hs4l, hs3l, i2_post]; exact hidx, by
    rw [show v.deref.val.length = v.deref.length from rfl, hvl]; omega⟩, Nat.sub_zero]
  exact hs4 i hi m hm j hj

/-- The one invariant of the cache in an ML-DSA public key whose encoding is
`pk`: what `expand_public` returns of it. -/
@[no_expose] def Owned {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (expanded : low.generic.reuse_cache.ReuseCache (Option (Slice Coeffs))) (pk : Slice U8) : Prop :=
  rind.reuseCache.Owns expanded
    (fun v => mid.mldsa.verify_internal.closure.Insts.CoreOpsFunctionFnOnceTupleOptionBoxSliceMldsaPoly.call_once
      P pk () = ok v)

/-- `ReuseCache::new` gives a new key it. -/
theorem Owned.new : ∃ c, low.generic.reuse_cache.ReuseCache.new
    (core.option.Option.Insts.CoreDefaultDefault (Slice low.generic.mldsa_poly.MldsaPoly)) = ok c ∧
    ∀ {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig) (pk : Slice U8), Owned P c pk :=
  have ⟨c, hc, h⟩ := rind.reuseCache.new_exists _ none rfl
  ⟨c, hc, fun _ _ => h _⟩

/-- A verifying key's kept expansion: `get_or_build` returns nothing, or
what its one build returned, so whatever every such build's value satisfies,
its value does. -/
def Kept {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (expanded : low.generic.reuse_cache.ReuseCache (Option (Slice Coeffs))) (pk : Slice U8) : Prop :=
  ∀ Q : Option (Slice Coeffs) → Prop,
    mid.mldsa.verify_internal.closure.Insts.CoreOpsFunctionFnOnceTupleOptionBoxSliceMldsaPoly.call_once
      P pk () ⦃ Q ⦄ →
    low.generic.reuse_cache.ReuseCache.get_or_build
      (core.option.Option.Insts.CoreDefaultDefault (Slice Coeffs))
      (mid.mldsa.verify_internal.closure.Insts.CoreOpsFunctionFnOnceTupleOptionBoxSliceMldsaPoly P)
      expanded pk ⦃ r => r = none ∨ ∃ m, r = some m ∧ Q m ⦄

/-- `Kept` for builds that may diverge, as where no bounds let ExpandA
finish. -/
def KeptDiv {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (expanded : low.generic.reuse_cache.ReuseCache (Option (Slice Coeffs))) (pk : Slice U8) : Prop :=
  ∀ Q : Option (Slice Coeffs) → Prop,
    mid.mldsa.verify_internal.closure.Insts.CoreOpsFunctionFnOnceTupleOptionBoxSliceMldsaPoly.call_once
      P pk () ⦃ Q ⦄div →
    low.generic.reuse_cache.ReuseCache.get_or_build
      (core.option.Option.Insts.CoreDefaultDefault (Slice Coeffs))
      (mid.mldsa.verify_internal.closure.Insts.CoreOpsFunctionFnOnceTupleOptionBoxSliceMldsaPoly P)
      expanded pk ⦃ r => r = none ∨ ∃ m, r = some m ∧ Q m ⦄div

/-- A cached expansion satisfies every postcondition of the build. -/
theorem kept_of_owned {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (expanded : low.generic.reuse_cache.ReuseCache (Option (Slice Coeffs))) (pk : Slice U8)
    (h : Owned P expanded pk) : Kept P expanded pk :=
  fun Q hq => rind.reuseCache.get_or_build_same_spec _ expanded pk Q h hq

/-- `kept_of_owned` for builds that may diverge. -/
theorem kept_div_of_owned {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (expanded : low.generic.reuse_cache.ReuseCache (Option (Slice Coeffs))) (pk : Slice U8)
    (h : Owned P expanded pk) : KeptDiv P expanded pk :=
  fun Q hq => rind.reuseCache.get_or_build_same_dspec _ expanded pk Q h hq

/-- `Ok` if `c` holds, else `BadSignature`. -/
def Verdict (c : Prop) (r : core.result.Result Unit error.Error) : Prop :=
  (c → r = .Ok ()) ∧ (¬c → r = .Err .BadSignature)

/-- `ẑ`, the NTT of `z` as `sigDecode` reads it. -/
def zHatOf (sig : List U8) (ct zp bits L : ℕ) : List Poly :=
  (List.range L).map fun k => ntt (rind.spec.s2n.mldsa.poly (zInts sig ct zp bits k))

theorem len_bne {α : Type} (s : Slice α) (n : Usize) :
    (Slice.len s != n) = true ↔ s.length ≠ n.val := by
  rw [bne_iff_ne, ne_eq, ne_eq, ← Slice.len_val]
  constructor
  · intro h e
    exact h (UScalar.eq_of_val_eq e)
  · intro h e
    exact h (by rw [e])

theorem verdict_if {a b c d E : Prop} [Decidable E] (r : core.result.Result Unit error.Error)
    (ha : a) (hb : b) (hc : c) (hd : d) (hr : r = if E then .Ok () else .Err .BadSignature) :
    Verdict (a ∧ b ∧ c ∧ d ∧ E) r := by
  subst hr
  exact ⟨fun h => by simp [h.2.2.2.2], fun h => by simp [show ¬E from fun e => h ⟨ha, hb, hc, hd, e⟩]⟩

/-- `verify_internal`: lengths, then `z`'s norm, then the hints' encoding,
then `c̃` against the hash of `μ ‖ w1Encode(w'₁)`, for `Â` and `c` sampled
within any bounds that finish. `Mcdt::enter`, Intel's MXCSR mitigation where the
target has it and nothing otherwise (`mcdt_none.rs`), is opaque in the translation. -/
theorem verify_internal_spec (h : RunsSha3) (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (K L ZP CT OM W1P TAU : Usize) (G2 G B : I32) (bits : U32) (γ Bw : ℕ)
    (hK : P.K = ok K) (hL : P.L = ok L) (hZ : P.Z_PACKED = ok ZP) (hCT : P.CTILDE_LEN = ok CT)
    (hO : P.OMEGA = ok OM) (hW1P : P.W1_PACKED = ok W1P) (hG2 : P.GAMMA2 = ok G2) (hT : P.TAU = ok TAU)
    (hG : P.GAMMA1 = ok G) (hB : P.BETA = ok B) (hbits : P.GAMMA1_BITS = ok bits)
    (hbv : bits.val = 17 ∨ bits.val = 19) (hZP : ZP.val = 32 * (bits.val + 1))
    (hGv : G.val = 2 ^ bits.val) (hBv : 0 ≤ B.val ∧ B.val < G.val)
    (hγ : (γ : ℤ) = G2.val)
    (hγv : (γ = 95232 ∧ W1P.val = 192 ∧ Bw = 43) ∨ (γ = 261888 ∧ W1P.val = 128 ∧ Bw = 15))
    (hLv : L.val = 4 ∨ L.val = 5 ∨ L.val = 7) (hKv : K.val ≤ 8) (hKW : K.val * W1P.val ≤ 1024)
    (hCTv : CT.val ≤ 64) (hTv : TAU.val ≤ 256) (hOv : OM.val ≤ 100)
    (pk : Slice U8) (expanded : low.generic.reuse_cache.ReuseCache (Option (Slice Coeffs)))
    (hown : Owned P expanded pk) (mu : Std.Array U8 64#usize) (sig : Slice U8)
    (p : Params) (b : Bounds) (hpk : p.k = K.val) (hpl : p.ℓ = L.val) (Ahat : List (List Poly))
    (c : IPoly)
    (hs : sig.length = CT.val + L.val * ZP.val + OM.val + K.val →
      (∀ k < L.val, ∀ i < 256, |zInts sig.val CT.val ZP.val bits.val k i| < G.val - B.val) →
      HintsOk (bv (sig.val.drop (CT.val + L.val * ZP.val))) OM.val K.val → expandA p b (bv (pk.val.take 32)) = some Ahat ∧
      sampleInBall TAU.val b.ball (bv (sig.val.take CT.val)) = some c) :
    mid.mldsa.verify_internal P pk expanded mu sig ⦃ r => Verdict
      (pk.length = 32 + 320 * K.val ∧ sig.length = CT.val + L.val * ZP.val + OM.val + K.val ∧
        (∀ k < L.val, ∀ i < 256, |zInts sig.val CT.val ZP.val bits.val k i| < G.val - B.val) ∧
        HintsOk (bv (sig.val.drop (CT.val + L.val * ZP.val))) OM.val K.val ∧
        bv (sig.val.take CT.val) = shake256 (bv mu.val ++ (List.range K.val).flatMap fun i =>
          simpleBitPack (w1Row γ (hintVec (bv (sig.val.drop (CT.val + L.val * ZP.val))) OM.val i)
            (wApprox (Ahat[i]!) (zHatOf sig.val CT.val ZP.val bits.val L.val) (ntt (toRq c))
              (t1Row pk.val i))) Bw) CT.val) r ⦄ := by
  unfold mid.mldsa.verify_internal
  obtain ⟨g, hg⟩ := hmcdt
  simp only [hg, bind_ok, mid.mldsa.public_key_len, mid.mldsa.signature_len, hK, hL, hZ, hCT, hO,
    mid.mldsa.T1_PACKED, mid.mldsa.SEED_LEN]
  have hZPv : ZP.val ≤ 640 := by omega
  have hL7 : L.val ≤ 7 := by omega
  have hLZ : L.val * ZP.val ≤ 4480 := Nat.mul_le_mul hL7 hZPv
  step as ⟨x1, hx1⟩
  step as ⟨i1, hi1⟩
  split
  · rename_i hne
    rw [len_bne] at hne
    simp only [WP.spec_ok]
    exact ⟨fun hc => absurd hc.1 (by omega), fun _ => rfl⟩
  rename_i hne
  rw [len_bne, not_not] at hne
  have hpkl : pk.length = 32 + 320 * K.val := by omega
  step as ⟨x2, hx2⟩
  step as ⟨x3, hx3⟩
  step as ⟨x4, hx4⟩
  step as ⟨i3, hi3⟩
  split
  · rename_i hne2
    rw [len_bne] at hne2
    simp only [WP.spec_ok]
    exact ⟨fun hc => absurd hc.2.1 (by omega), fun _ => rfl⟩
  rename_i hne2
  rw [len_bne, not_not] at hne2
  have hsigl : sig.length = CT.val + L.val * ZP.val + OM.val + K.val := by omega
  step as ⟨s, zback, hsz, hsl, hzback⟩
  step with unpack_signature_z_spec h.mldsa P L ZP CT G B bits hL hZ hCT hG hB hbits hbv hZP hGv hBv sig
    (by omega) s hsl as ⟨bz, s1, hbz, hz1⟩
  split
  swap
  · rename_i hbf
    simp only [WP.spec_ok]
    refine ⟨fun hc => absurd (hbz.2 hc.2.2.1) (by simp [hbf]), fun _ => rfl⟩
  rename_i hbt
  obtain ⟨hs1l, hs1⟩ := hz1 hbt
  have hzn := hbz.1 hbt
  step as ⟨i6, hi6⟩
  step as ⟨i8, hi8⟩
  step as ⟨s2, hs2, hs2l⟩
  have hs2v : s2.val = sig.val.drop (CT.val + L.val * ZP.val) := by rw [hs2, hi8, hi6]
  step with hints_valid_spec P K OM hK hO s2 (by rw [hs2l, hi8, hi6]; omega) as ⟨b1, hb1⟩
  rw [hs2v] at hb1
  split
  swap
  · rename_i hbf
    simp only [WP.spec_ok]
    refine ⟨fun hc => absurd (hb1.2 hc.2.2.2.1) (by simp [hbf]), fun _ => rfl⟩
  rename_i hbt1
  have hh := hb1.1 hbt1
  obtain ⟨hA, hc⟩ := hs hsigl hzn hh
  obtain ⟨hAk, hAl⟩ := expandA_shape p b _ Ahat hA
  rw [hpk, hpl] at hAl
  have hKL : K.val * L.val ≤ 56 := Nat.mul_le_mul hKv hL7
  -- What the cache keeps, if anything.
  let ExpOk : Slice Coeffs → Prop := Expansion pk K.val L.val Ahat
  have hcl : mid.mldsa.verify_internal.closure.Insts.CoreOpsFunctionFnOnceTupleOptionBoxSliceMldsaPoly.call_once
      P pk () ⦃ fun m => ∀ e, m = some e → ExpOk e ⦄ := by
    unfold mid.mldsa.verify_internal.closure.Insts.CoreOpsFunctionFnOnceTupleOptionBoxSliceMldsaPoly.call_once
    step with expand_public_spec h P K L hK hL hKv ⟨by omega, by omega⟩ pk (by omega) p b hpk hpl Ahat hA
      as ⟨e, he1, he2, he3⟩
    intro e' he'
    cases he'
    exact ⟨he1, he2, he3⟩
  step with kept_of_owned P expanded pk hown _ hcl as ⟨o, ho⟩
  -- `z`, and the rest of `verify_expanded`'s arguments.
  have hz : ∀ m < L.val, nttPoly ((zback s1).val[m]!) = (zHatOf sig.val CT.val ZP.val bits.val L.val)[m]! ∧
      ∀ j < 256, |(((zback s1).val[m]!).val[j]!).val| ≤ 75423752 := by
    intro m hm
    have e : (zback s1).val[m]! = s1.val[m]! := by
      rw [hzback, List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega,
        by rw [Nat.sub_zero, show s1.val.length = s1.length from rfl, hs1l]; exact hm, by simp; omega⟩,
        Nat.sub_zero]
    have hzget : (zHatOf sig.val CT.val ZP.val bits.val L.val)[m]! =
        ntt (rind.spec.s2n.mldsa.poly (zInts sig.val CT.val ZP.val bits.val m)) := by
      unfold zHatOf
      rw [getElem!_pos _ m (by simp; omega)]
      simp
    rw [e, hzget]
    exact hs1 m hm
  have hzl : (zHatOf sig.val CT.val ZP.val bits.val L.val).length = L.val := by simp [zHatOf]
  have hfin : ∀ e : mid.mldsa.VerifyExpansion, Source pk K.val L.val Ahat e →
      (do
        let (r, _) ← mid.mldsa.verify_expanded P pk e mu sig (zback s1)
        ok r) ⦃ r => Verdict
        (pk.length = 32 + 320 * K.val ∧ sig.length = CT.val + L.val * ZP.val + OM.val + K.val ∧
          (∀ k < L.val, ∀ i < 256, |zInts sig.val CT.val ZP.val bits.val k i| < G.val - B.val) ∧
          HintsOk (bv (sig.val.drop (CT.val + L.val * ZP.val))) OM.val K.val ∧
          bv (sig.val.take CT.val) = shake256 (bv mu.val ++ (List.range K.val).flatMap fun i =>
            simpleBitPack (w1Row γ (hintVec (bv (sig.val.drop (CT.val + L.val * ZP.val))) OM.val i)
              (wApprox (Ahat[i]!) (zHatOf sig.val CT.val ZP.val bits.val L.val) (ntt (toRq c))
                (t1Row pk.val i))) Bw) CT.val) r ⦄ := by
    intro e he
    step with verify_expanded_spec h P K L ZP CT OM W1P TAU G2 γ Bw hK hL hZ hCT hO hW1P hG2 hT hγ hγv hLv hKv hKW
      hCTv hTv pk (by omega) p b hpk hpl Ahat hA e he mu sig hsigl hh b.ball c hc (zback s1) _ hzl hz
      as ⟨r, rows1, hr⟩
    exact verdict_if r hpkl hsigl hzn hh hr
  obtain ⟨rho, rows, buf, hrho, hrows, hse⟩ := verify_streaming_eq P pk (by omega) mu sig (zback s1)
  have hstream := hfin (.Streaming rho rows buf) ⟨hrho, hrows⟩
  rw [← hse] at hstream
  rcases ho with rfl | ⟨m, rfl, hm⟩
  · exact hstream
  cases m with
  | none => exact hstream
  | some kept => exact hfin (.Kept kept) (hm kept rfl)

/-! ## `verify_internal`, without termination

The theorems above assume bounds within which `ExpandA` and `SampleInBall`
finish. Those below assume none: whenever `verify_internal` returns after its
samplers, some bounds make them finish and it returns their verdict. -/

/-- `ExpandA` finishes within some bounds on `ρ` when rind's sampler saw 256
candidates in each entry's first `B` bytes. -/
theorem expandA_of_dspec (p : Params) (K L : Usize) (hpk : p.k = K.val) (hpl : p.ℓ = L.val) (hL : 0 < L.val)
    (rho : List Byte) (B : ℕ)
    (hB : ∀ idx < K.val * L.val, 256 ≤ (accB (rind.spec.shake128 (seed rho L.val idx) B)).length) :
    ∃ (b : Bounds) (Ahat : List (List Poly)), expandA p b rho = some Ahat := by
  obtain ⟨Ahat, hA⟩ := MlDsaExpand.expandA_of_full p { sign := 0, rejBounded := 0, rejNTT := B, ball := 0 } rho
    (by omega) fun idx hidx => by
      rw [hpl]
      exact hB idx (by rw [← hpk, ← hpl]; exact hidx)
  exact ⟨_, Ahat, hA⟩

/-- `verify_expanded`, whenever it returns: `verify_expanded_spec`'s verdict,
for the `c` that `SampleInBall` returns within some bound. -/
theorem verify_expanded_dspec (h : RunsSha3) {X PK SK Sig : Type}
    (P : mid.mldsa.Params X PK SK Sig)
    (K L ZP CT OM W1P TAU : Usize) (G2 : I32) (γ B : ℕ)
    (hK : P.K = ok K) (hL : P.L = ok L) (hZ : P.Z_PACKED = ok ZP) (hCT : P.CTILDE_LEN = ok CT)
    (hO : P.OMEGA = ok OM) (hW1P : P.W1_PACKED = ok W1P) (hG : P.GAMMA2 = ok G2) (hT : P.TAU = ok TAU)
    (hγ : (γ : ℤ) = G2.val)
    (hγv : (γ = 95232 ∧ W1P.val = 192 ∧ B = 43) ∨ (γ = 261888 ∧ W1P.val = 128 ∧ B = 15))
    (hLv : L.val = 4 ∨ L.val = 5 ∨ L.val = 7) (hKv : K.val ≤ 8) (hKW : K.val * W1P.val ≤ 1024)
    (hCTv : CT.val ≤ 64) (hTv : TAU.val ≤ 256)
    (pk : Slice U8) (hpkl : 32 + 320 * K.val ≤ pk.length)
    (p : Params) (hpk' : p.k = K.val) (hpl : p.ℓ = L.val) (e : mid.mldsa.VerifyExpansion)
    (he : (∃ (b : Bounds) (Ahat : List (List Poly)),
      expandA p b (bv (pk.val.take 32)) = some Ahat ∧ Source pk K.val L.val Ahat e) ∨
      ∃ rho rows buf, e = .Streaming rho rows buf ∧ bv rho.val = bv (pk.val.take 32) ∧ rows.length = 7)
    (mu : Std.Array U8 64#usize) (sig : Slice U8)
    (hsig : sig.length = CT.val + L.val * ZP.val + OM.val + K.val)
    (hh : HintsOk (bv (sig.val.drop (CT.val + L.val * ZP.val))) OM.val K.val)
    (z : Std.Array Coeffs 7#usize) (zHat : List Poly) (hzl : zHat.length = L.val)
    (hz : ∀ m < L.val, nttPoly (z.val[m]!) = zHat[m]! ∧ ∀ j < 256, |((z.val[m]!).val[j]!).val| ≤ 75423752) :
    mid.mldsa.verify_expanded P pk e mu sig z ⦃ r =>
      ∃ (b : Bounds) (Ahat : List (List Poly)) (bound : ℕ) (c : IPoly),
      expandA p b (bv (pk.val.take 32)) = some Ahat ∧
      sampleInBall TAU.val bound (bv (sig.val.take CT.val)) = some c ∧
      r.1 = if bv (sig.val.take CT.val) = shake256 (bv mu.val ++ (List.range K.val).flatMap fun i =>
          simpleBitPack (w1Row γ (hintVec (bv (sig.val.drop (CT.val + L.val * ZP.val))) OM.val i)
            (wApprox (Ahat[i]!) zHat (ntt (toRq c)) (t1Row pk.val i))) B) CT.val
        then .Ok () else .Err .BadSignature ⦄div := by
  rcases Classical.em (∃ bound c, sampleInBall TAU.val bound (bv (sig.val.take CT.val)) = some c) with hex | hex
  swap
  · unfold mid.mldsa.verify_expanded
    simp only [hK, hL, hZ, hCT, bind_ok]
    have hLZ : L.val * ZP.val ≤ sig.length := by omega
    step*
    have hsv : s.val = sig.val.take CT.val := by rw [s_post, List.slice, List.drop_zero, Nat.sub_zero]
    refine WP.dspec_bind (sample_in_ball_dspec h P TAU hT hTv s) fun cr hcr => ?_
    obtain ⟨bound, c, hc, -⟩ := hcr
    exact absurd ⟨bound, c, by rw [← hsv]; exact hc⟩ hex
  obtain ⟨bound, c, hc⟩ := hex
  have hsrc : (∃ (b : Bounds) (Ahat : List (List Poly)), expandA p b (bv (pk.val.take 32)) = some Ahat ∧
      Source pk K.val L.val Ahat e) ∨ (∃ rho rows buf, e = .Streaming rho rows buf ∧
        bv rho.val = bv (pk.val.take 32) ∧ rows.length = 7) ∧
        ¬∃ (b : Bounds) (Ahat : List (List Poly)), expandA p b (bv (pk.val.take 32)) = some Ahat := by
    rcases he with he | ⟨rho, rows, buf, rfl, hrho, hrows⟩
    · exact Or.inl he
    rcases Classical.em (∃ (b : Bounds) (Ahat : List (List Poly)),
      expandA p b (bv (pk.val.take 32)) = some Ahat) with ⟨b, Ahat, hA⟩ | hno
    · exact Or.inl ⟨b, Ahat, hA, hrho, hrows⟩
    · exact Or.inr ⟨⟨rho, rows, buf, rfl, hrho, hrows⟩, hno⟩
  rcases hsrc with ⟨b, Ahat, hA, hke⟩ | ⟨⟨rho, rows, buf, rfl, hrho, hrows⟩, hno⟩
  · exact WP.dspec_mono (WP.spec_dspec _ _ _ (verify_expanded_spec h P K L ZP CT OM W1P TAU G2 γ B hK hL hZ
      hCT hO hW1P hG hT hγ hγv hLv hKv hKW hCTv hTv pk hpkl p b hpk' hpl Ahat hA e hke mu sig hsig hh
      bound c hc z zHat hzl hz)) fun r hr => ⟨b, Ahat, bound, c, hA, hc, hr⟩
  unfold mid.mldsa.verify_expanded
  simp only [hK, hL, hZ, hCT, bind_ok]
  have hLZ : L.val * ZP.val ≤ sig.length := by omega
  step as ⟨i1, hi1⟩
  step as ⟨i3, hi3⟩
  step as ⟨hints, hints_post, hhl'⟩
  step as ⟨s, hs, hsl⟩
  have hsv : s.val = sig.val.take CT.val := by rw [hs, List.slice, List.drop_zero, Nat.sub_zero]
  have hhv : hints.val = sig.val.drop (CT.val + L.val * ZP.val) := by rw [hints_post, hi3, hi1]
  have hhl : hints.length = OM.val + K.val := by rw [hhl', hi3, hi1]; omega
  step with sample_in_ball_spec h P TAU hT hTv s bound c (by rw [hsv]; exact hc) as ⟨cr, hcr⟩
  have hcb := sampleInBall_bound _ _ _ c hc
  step with mldsa_ntt_spec h.mldsa cr (fun k hk => by rw [hcr k hk]; exact le_trans (hcb k hk) (by norm_num))
    as ⟨a1, ha1, ha1b⟩
  refine WP.dspec_bind (fresh_rows_dspec h P K L OM W1P G2 γ B hO hW1P hG hγ hγv hK hL hLv hKv hKW pk hpkl rho z
    zHat hzl hz a1 _ ha1 ha1b hints hhl (by rw [hhv]; exact hh) rows hrows _ _ _ _) fun r hr => ?_
  obtain ⟨Bn, -, hB⟩ := entries_bound _ _ _ hr
  rw [hrho] at hB
  exact absurd (expandA_of_dspec p K L hpk' hpl (by omega) _ Bn hB) hno

/-- `expand_public`, whenever it returns: `expand_public_spec`'s expansion, of
the `Â` that `ExpandA` returns within some bounds. -/
theorem expand_public_dspec (h : RunsSha3) {X PK SK Sig : Type}
    (P : mid.mldsa.Params X PK SK Sig)
    (K L : Usize) (hK : P.K = ok K) (hL : P.L = ok L) (hKv : K.val ≤ 8) (hLv : 0 < L.val ∧ L.val ≤ 8)
    (pk : Slice U8) (hpk : 32 + 320 * K.val ≤ pk.length) (p : Params) (hpk' : p.k = K.val) (hpl : p.ℓ = L.val) :
    mid.mldsa.expand_public P pk ⦃ s => ∃ (b : Bounds) (Ahat : List (List Poly)), expandA p b (bv (pk.val.take 32)) = some Ahat ∧
      s.length = K.val * L.val + K.val ∧
      (∀ i < K.val, ∀ m < L.val, ∀ j < 256,
        ((s.val[i * L.val + m]!).val[layout j]!).val = ((((Ahat[i]!)[m]!)[j]!).val : ℤ)) ∧
      ∀ i < K.val, nttPoly (s.val[K.val * L.val + i]!) = t1Row pk.val i ∧
        ∀ j < 256, |((s.val[K.val * L.val + i]!).val[j]!).val| ≤ 75423752 ⦄div := by
  rcases Classical.em (∃ (b : Bounds) (Ahat : List (List Poly)), expandA p b (bv (pk.val.take 32)) = some Ahat)
    with hex | hex
  · obtain ⟨b, Ahat, hA⟩ := hex
    exact WP.dspec_mono (WP.spec_dspec _ _ _ (expand_public_spec h P K L hK hL hKv hLv pk hpk p b hpk' hpl
      Ahat hA)) fun s hs => ⟨b, Ahat, hA, hs⟩
  unfold mid.mldsa.expand_public mid.mldsa.public_expansion_len
  simp only [hK, hL, bind_ok]
  have hclone : low.generic.mldsa_poly.MldsaPoly.Insts.CoreCloneClone.clone
      low.generic.mldsa_poly.MldsaPoly.ZERO = ok low.generic.mldsa_poly.MldsaPoly.ZERO := rfl
  have hKL : K.val * L.val ≤ 64 := Nat.mul_le_mul hKv hLv.2
  step*
  simp only [alloc.vec.Vec.into_boxed_slice, lift, bind_ok, mid.mldsa.SEED_LEN, Std.Array.to_slice_mut]
  step as ⟨s1, hs1, hs1l⟩
  step as ⟨s2, hs2⟩
  have hvd : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
  have hvl : v.deref.length = K.val * L.val + K.val := by
    rw [show v.deref.length = v.deref.val.length from rfl, hvd, v_post, List.length_replicate, i3_post, x_post]
  step as ⟨s3, back, hs3, hs3l, hback⟩
  have hrho : bv ((Array.repeat 32#usize 0#u8).from_slice s2).val = bv (pk.val.take 32) := by
    rw [Std.Array.from_slice_val _ _ (by rw [hs2]; exact hs1l), hs2, hs1, List.slice, List.drop_zero,
      Nat.sub_zero]
  refine WP.dspec_bind (expand_a_dspec h P K L hK hL hKv hLv _ s3 (by rw [hs3l, i2_post])) fun s4 hs4 => ?_
  obtain ⟨-, Bn, hB⟩ := hs4
  rw [hrho] at hB
  exact absurd (expandA_of_dspec p K L hpk' hpl hLv.1 _ Bn hB) hex

/-- What `verify_internal` checks before it samples: the lengths, `z`'s norm,
and the hints' encoding. -/
def Checks (pk sig : Slice U8) (K L ZP CT OM bits : ℕ) (N : ℤ) : Prop :=
  pk.length = 32 + 320 * K ∧ sig.length = CT + L * ZP + OM + K ∧
    (∀ k < L, ∀ i < 256, |zInts sig.val CT ZP bits k i| < N) ∧ HintsOk (bv (sig.val.drop (CT + L * ZP))) OM K

/-- `verify_internal`, whenever it returns: it refuses what fails its checks
before sampling (`Checks`), and otherwise returns `verify_internal_spec`'s
verdict for the `Â` and `c` that `ExpandA` and `SampleInBall` return within
some bounds. It assumes no bounds. -/
theorem verify_internal_returns (h : RunsSha3)
    (hmcdt : ∃ g, low.mcdt.Mcdt.enter = ok g)
    {X PK SK Sig : Type} (P : mid.mldsa.Params X PK SK Sig)
    (K L ZP CT OM W1P TAU : Usize) (G2 G B : I32) (bits : U32) (γ Bw : ℕ)
    (hK : P.K = ok K) (hL : P.L = ok L) (hZ : P.Z_PACKED = ok ZP) (hCT : P.CTILDE_LEN = ok CT)
    (hO : P.OMEGA = ok OM) (hW1P : P.W1_PACKED = ok W1P) (hG2 : P.GAMMA2 = ok G2) (hT : P.TAU = ok TAU)
    (hG : P.GAMMA1 = ok G) (hB : P.BETA = ok B) (hbits : P.GAMMA1_BITS = ok bits)
    (hbv : bits.val = 17 ∨ bits.val = 19) (hZP : ZP.val = 32 * (bits.val + 1))
    (hGv : G.val = 2 ^ bits.val) (hBv : 0 ≤ B.val ∧ B.val < G.val)
    (hγ : (γ : ℤ) = G2.val)
    (hγv : (γ = 95232 ∧ W1P.val = 192 ∧ Bw = 43) ∨ (γ = 261888 ∧ W1P.val = 128 ∧ Bw = 15))
    (hLv : L.val = 4 ∨ L.val = 5 ∨ L.val = 7) (hKv : K.val ≤ 8) (hKW : K.val * W1P.val ≤ 1024)
    (hCTv : CT.val ≤ 64) (hTv : TAU.val ≤ 256) (hOv : OM.val ≤ 100)
    (pk : Slice U8) (expanded : low.generic.reuse_cache.ReuseCache (Option (Slice Coeffs)))
    (hown : Owned P expanded pk) (mu : Std.Array U8 64#usize) (sig : Slice U8)
    (p : Params) (hpk : p.k = K.val) (hpl : p.ℓ = L.val) :
    mid.mldsa.verify_internal P pk expanded mu sig ⦃ r =>
      (¬Checks pk sig K.val L.val ZP.val CT.val OM.val bits.val (G.val - B.val) → r = .Err .BadSignature) ∧
      (Checks pk sig K.val L.val ZP.val CT.val OM.val bits.val (G.val - B.val) →
        ∃ (b : Bounds) (Ahat : List (List Poly)) (c : IPoly), expandA p b (bv (pk.val.take 32)) = some Ahat ∧
          sampleInBall TAU.val b.ball (bv (sig.val.take CT.val)) = some c ∧
          r = if bv (sig.val.take CT.val) = shake256 (bv mu.val ++ (List.range K.val).flatMap fun i =>
            simpleBitPack (w1Row γ (hintVec (bv (sig.val.drop (CT.val + L.val * ZP.val))) OM.val i)
              (wApprox (Ahat[i]!) (zHatOf sig.val CT.val ZP.val bits.val L.val) (ntt (toRq c))
                (t1Row pk.val i))) Bw) CT.val then .Ok () else .Err .BadSignature) ⦄div := by
  unfold mid.mldsa.verify_internal
  obtain ⟨g, hg⟩ := hmcdt
  simp only [hg, bind_ok, mid.mldsa.public_key_len, mid.mldsa.signature_len, hK, hL, hZ, hCT, hO,
    mid.mldsa.T1_PACKED, mid.mldsa.SEED_LEN]
  have hZPv : ZP.val ≤ 640 := by omega
  have hL7 : L.val ≤ 7 := by omega
  have hLZ : L.val * ZP.val ≤ 4480 := Nat.mul_le_mul hL7 hZPv
  step as ⟨x1, hx1⟩
  step as ⟨i1, hi1⟩
  split
  · rename_i hne
    rw [len_bne] at hne
    exact (WP.dspec_ok _).mpr ⟨fun _ => rfl, fun hc => absurd hc.1 (by omega)⟩
  rename_i hne
  rw [len_bne, not_not] at hne
  have hpkl : pk.length = 32 + 320 * K.val := by omega
  step as ⟨x2, hx2⟩
  step as ⟨x3, hx3⟩
  step as ⟨x4, hx4⟩
  step as ⟨i3, hi3⟩
  split
  · rename_i hne2
    rw [len_bne] at hne2
    exact (WP.dspec_ok _).mpr ⟨fun _ => rfl, fun hc => absurd hc.2.1 (by omega)⟩
  rename_i hne2
  rw [len_bne, not_not] at hne2
  have hsigl : sig.length = CT.val + L.val * ZP.val + OM.val + K.val := by omega
  step as ⟨s, zback, hsz, hsl, hzback⟩
  step with unpack_signature_z_spec h.mldsa P L ZP CT G B bits hL hZ hCT hG hB hbits hbv hZP hGv hBv sig
    (by omega) s hsl as ⟨bz, s1, hbz, hz1⟩
  split
  swap
  · rename_i hbf
    exact (WP.dspec_ok _).mpr ⟨fun _ => rfl, fun hc => absurd (hbz.2 hc.2.2.1) (by simp [hbf])⟩
  rename_i hbt
  obtain ⟨hs1l, hs1⟩ := hz1 hbt
  have hzn := hbz.1 hbt
  step as ⟨i6, hi6⟩
  step as ⟨i8, hi8⟩
  step as ⟨s2, hs2, hs2l⟩
  have hs2v : s2.val = sig.val.drop (CT.val + L.val * ZP.val) := by rw [hs2, hi8, hi6]
  step with hints_valid_spec P K OM hK hO s2 (by rw [hs2l, hi8, hi6]; omega) as ⟨b1, hb1⟩
  rw [hs2v] at hb1
  split
  swap
  · rename_i hbf
    exact (WP.dspec_ok _).mpr ⟨fun _ => rfl, fun hc => absurd (hb1.2 hc.2.2.2) (by simp [hbf])⟩
  rename_i hbt1
  have hh := hb1.1 hbt1
  have hpre : Checks pk sig K.val L.val ZP.val CT.val OM.val bits.val (G.val - B.val) := ⟨hpkl, hsigl, hzn, hh⟩
  have hKL : K.val * L.val ≤ 56 := Nat.mul_le_mul hKv hL7
  -- What the cache keeps, if anything.
  let ExpOk : Slice Coeffs → Prop := fun e => ∃ (b : Bounds) (Ahat : List (List Poly)),
    expandA p b (bv (pk.val.take 32)) = some Ahat ∧ Expansion pk K.val L.val Ahat e
  have hcl : mid.mldsa.verify_internal.closure.Insts.CoreOpsFunctionFnOnceTupleOptionBoxSliceMldsaPoly.call_once
      P pk () ⦃ fun m => ∀ e, m = some e → ExpOk e ⦄div := by
    unfold mid.mldsa.verify_internal.closure.Insts.CoreOpsFunctionFnOnceTupleOptionBoxSliceMldsaPoly.call_once
    step with expand_public_dspec h P K L hK hL hKv ⟨by omega, by omega⟩ pk (by omega) p hpk hpl
      as ⟨e, b, Ahat, hA, he1, he2, he3⟩
    refine (WP.dspec_ok _).mpr fun e' he' => ?_
    cases he'
    exact ⟨b, Ahat, hA, he1, he2, he3⟩
  step with kept_div_of_owned P expanded pk hown _ hcl as ⟨o, ho⟩
  -- `z`, and the rest of `verify_expanded`'s arguments.
  have hz : ∀ m < L.val, nttPoly ((zback s1).val[m]!) = (zHatOf sig.val CT.val ZP.val bits.val L.val)[m]! ∧
      ∀ j < 256, |(((zback s1).val[m]!).val[j]!).val| ≤ 75423752 := by
    intro m hm
    have e : (zback s1).val[m]! = s1.val[m]! := by
      rw [hzback, List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega,
        by rw [Nat.sub_zero, show s1.val.length = s1.length from rfl, hs1l]; exact hm, by simp; omega⟩,
        Nat.sub_zero]
    have hzget : (zHatOf sig.val CT.val ZP.val bits.val L.val)[m]! =
        ntt (rind.spec.s2n.mldsa.poly (zInts sig.val CT.val ZP.val bits.val m)) := by
      unfold zHatOf
      rw [getElem!_pos _ m (by simp; omega)]
      simp
    rw [e, hzget]
    exact hs1 m hm
  have hzl : (zHatOf sig.val CT.val ZP.val bits.val L.val).length = L.val := by simp [zHatOf]
  have hfin : ∀ e : mid.mldsa.VerifyExpansion, ((∃ (b : Bounds) (Ahat : List (List Poly)),
      expandA p b (bv (pk.val.take 32)) = some Ahat ∧ Source pk K.val L.val Ahat e) ∨
      ∃ rho rows buf, e = .Streaming rho rows buf ∧ bv rho.val = bv (pk.val.take 32) ∧ rows.length = 7) →
      (do
        let (r, _) ← mid.mldsa.verify_expanded P pk e mu sig (zback s1)
        ok r) ⦃ r =>
      (¬Checks pk sig K.val L.val ZP.val CT.val OM.val bits.val (G.val - B.val) → r = .Err .BadSignature) ∧
      (Checks pk sig K.val L.val ZP.val CT.val OM.val bits.val (G.val - B.val) →
        ∃ (b : Bounds) (Ahat : List (List Poly)) (c : IPoly), expandA p b (bv (pk.val.take 32)) = some Ahat ∧
          sampleInBall TAU.val b.ball (bv (sig.val.take CT.val)) = some c ∧
          r = if bv (sig.val.take CT.val) = shake256 (bv mu.val ++ (List.range K.val).flatMap fun i =>
            simpleBitPack (w1Row γ (hintVec (bv (sig.val.drop (CT.val + L.val * ZP.val))) OM.val i)
              (wApprox (Ahat[i]!) (zHatOf sig.val CT.val ZP.val bits.val L.val) (ntt (toRq c))
                (t1Row pk.val i))) Bw) CT.val then .Ok () else .Err .BadSignature) ⦄div := by
    intro e he
    refine WP.dspec_bind (verify_expanded_dspec h P K L ZP CT OM W1P TAU G2 γ Bw hK hL hZ hCT hO hW1P hG2 hT hγ hγv
      hLv hKv hKW hCTv hTv pk (by omega) p hpk hpl e he mu sig hsigl hh (zback s1) _ hzl hz) ?_
    rintro ⟨r, rows1⟩ ⟨b, Ahat, bound, c, hA, hc, hr⟩
    exact (WP.dspec_ok _).mpr
      ⟨fun hn => absurd hpre hn, fun _ => ⟨{ b with ball := bound }, Ahat, c, hA, hc, hr⟩⟩
  obtain ⟨rho, rows, buf, hrho, hrows, hse⟩ := verify_streaming_eq P pk (by omega) mu sig (zback s1)
  have hstream := hfin (.Streaming rho rows buf) (Or.inr ⟨rho, rows, buf, rfl, hrho, hrows⟩)
  rw [← hse] at hstream
  rcases ho with rfl | ⟨m, rfl, hm⟩
  · exact hstream
  cases m with
  | none => exact hstream
  | some kept => exact hfin (.Kept kept) (Or.inl (hm kept rfl))

end MlDsaVerify
