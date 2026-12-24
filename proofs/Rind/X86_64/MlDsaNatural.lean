module
public import Rind.X86_64.MlDsaPortableNtt
@[expose] public section

/-! # Portable ML-DSA in the representation used by the API proofs

The Rust port operates on signed words. The wrapper contracts read canonical
coefficients, hints and high parts as unsigned, and products in the NTT ring.
These conversions apply both to the x86_64 fallback and to portable builds. -/

open Aeneas Aeneas.Std Result rind.spec.mldsa rind.x86_64.mldsa
open rind.spec.s2n.mldsa Fin.CommRing

namespace rind.x86_64.MlDsaRoutines

/-- The array of signed polynomial coefficients. -/
abbrev Coeffs := Std.Array I32 256#usize

/-- HOL Light's unsigned reading of the coefficient at index `i`. -/
def unsigned (x : Coeffs) (i : Fin 256) : Nat := (x.val[i.val]!).bv.toNat

/-- Every coefficient has its representative in `[0, q)`. -/
def Canonical (x : Coeffs) : Prop := ∀ i, unsigned x i < q

/-- The polynomial as read by FIPS 204, for a canonical input. -/
def coeff (x : Coeffs) (hx : Canonical x) (i : Fin 256) : Zq := ⟨unsigned x i, hx i⟩

/-- HOL Light reads the high array unsigned and the low array signed. -/
def parts (out : Coeffs × Coeffs) (i : Fin 256) : Nat × Int :=
  (unsigned out.1 i, (out.2.val[i.val]!).val)

private theorem canonical_val {a : Coeffs} (ha : Canonical a) (i : Fin 256) :
    (a.val[i.val]!).val = (unsigned a i : ℤ) :=
  MlDsaPortable.i32_val_of_lt _ (lt_trans (ha i) (by decide : q < 2 ^ 31))

private theorem canonical_bounds {a : Coeffs} (ha : Canonical a) :
    ∀ i < 256, 0 ≤ (a.val[i]!).val ∧ (a.val[i]!).val < 8380417 := by
  intro i hi
  have hv := canonical_val ha ⟨i, hi⟩
  have hb : unsigned a ⟨i, hi⟩ < 8380417 := ha _
  simp only at hv
  omega

private theorem hint_val {h : Coeffs} {b : Fin 256 → Bool}
    (hh : ∀ i, unsigned h i = (b i).toNat) (i : Fin 256) :
    (h.val[i.val]!).val = ((b i).toNat : ℤ) := by
  rw [← hh]
  apply MlDsaPortable.i32_val_of_lt
  change unsigned h i < _
  rw [hh]
  cases b i <;> decide

private theorem hint_bounds {h : Coeffs} {b : Fin 256 → Bool}
    (hh : ∀ i, unsigned h i = (b i).toNat) :
    ∀ i < 256, (h.val[i]!).val = 0 ∨ (h.val[i]!).val = 1 := by
  intro i hi
  have hv := hint_val hh ⟨i, hi⟩
  cases e : b ⟨i, hi⟩ <;> simp [e] at hv <;> simp [hv]

theorem natural_decompose32_spec (dst a : Coeffs) (ha : Canonical a) :
    low.generic.mldsa_poly.mldsa_decompose_32 dst a ⦃ out => ∀ i,
      (((parts out i).1 : Int), (parts out i).2) = decompose 261888 (coeff a ha i) ⦄ := by
  apply WP.spec_mono (MlDsaPortable.mldsa_decompose_32_spec dst a (canonical_bounds ha))
  intro out hout i
  have he := hout i.val i.isLt
  rw [canonical_val ha i, Int.toNat_natCast] at he
  have hp : 0 ≤ (out.1.val[i.val]!).val := by
    have h₁ := congrArg Prod.fst he
    simp only at h₁
    rw [h₁]
    exact Int.natCast_nonneg _
  change (((out.1.val[i.val]!).bv.toNat : ℤ), (out.2.val[i.val]!).val) = _
  rw [← (MlDsaPortable.nonneg_toNat _ hp).1, he]
  exact decompose_eq (coeff a ha i) 261888

theorem natural_useHint32_spec (a h : Coeffs) (ha : Canonical a) (b : Fin 256 → Bool)
    (hh : ∀ i, unsigned h i = (b i).toNat) :
    low.generic.mldsa_poly.mldsa_poly_use_hint_32 a h ⦃ out => ∀ i : Fin 256,
      (out.val[i.val]!).bv = BitVec.ofInt 32 (useHint 261888 (b i) (coeff a ha i)) ⦄ := by
  apply WP.spec_mono (MlDsaPortable.mldsa_poly_use_hint_32_spec a h (canonical_bounds ha) (hint_bounds hh))
  intro out hout i
  have he := hout i.val i.isLt
  rw [canonical_val ha i, hint_val hh i, Int.toNat_natCast, Int.toNat_natCast] at he
  rw [← useHint32_eq]
  change _ = BitVec.ofInt 32 (holUseHint32 (b i).toNat (unsigned a i) : ℤ)
  rw [← he, ← IScalar.bv_toInt_eq, BitVec.ofInt_toInt]

theorem natural_decompose88_spec (dst a : Coeffs) (ha : Canonical a) :
    low.generic.mldsa_poly.mldsa_decompose_88 dst a ⦃ out => ∀ i,
      (((parts out i).1 : Int), (parts out i).2) = decompose 95232 (coeff a ha i) ⦄ := by
  apply WP.spec_mono (MlDsaPortable.mldsa_decompose_88_spec dst a (canonical_bounds ha))
  intro out hout i
  have he := hout i.val i.isLt
  rw [canonical_val ha i, Int.toNat_natCast] at he
  have hp : 0 ≤ (out.1.val[i.val]!).val := by
    have h₁ := congrArg Prod.fst he
    simp only at h₁
    rw [h₁]
    exact Int.natCast_nonneg _
  change (((out.1.val[i.val]!).bv.toNat : ℤ), (out.2.val[i.val]!).val) = _
  rw [← (MlDsaPortable.nonneg_toNat _ hp).1, he]
  exact decompose_eq (coeff a ha i) 95232

theorem natural_useHint88_spec (a h : Coeffs) (ha : Canonical a) (b : Fin 256 → Bool)
    (hh : ∀ i, unsigned h i = (b i).toNat) :
    low.generic.mldsa_poly.mldsa_poly_use_hint_88 a h ⦃ out => ∀ i : Fin 256,
      (out.val[i.val]!).bv = BitVec.ofInt 32 (useHint 95232 (b i) (coeff a ha i)) ⦄ := by
  apply WP.spec_mono (MlDsaPortable.mldsa_poly_use_hint_88_spec a h (canonical_bounds ha) (hint_bounds hh))
  intro out hout i
  have he := hout i.val i.isLt
  rw [canonical_val ha i, hint_val hh i, Int.toNat_natCast, Int.toNat_natCast] at he
  rw [← useHint88_eq]
  change _ = BitVec.ofInt 32 (holUseHint88 (b i).toNat (unsigned a i) : ℤ)
  rw [← he, ← IScalar.bv_toInt_eq, BitVec.ofInt_toInt]

theorem ofInt_of_modEq {x y : ℤ} (h : x ≡ y [ZMOD 8380417]) : ofInt x = ofInt y :=
  (ofInt_eq_iff x y).2 h

theorem natural_pointwise_spec (c a b : Coeffs)
    (ha : ∀ i < 256, |(a.val[i]!).val| ≤ 75423752) (hb : ∀ i < 256, |(b.val[i]!).val| ≤ 75423752) :
    low.generic.mldsa_poly.mldsa_pointwise c a b ⦃ r => (∀ i < 256,
      (MlDsaPortable.natural r)[i]! * (2 : Zq) ^ 32 = (MlDsaPortable.natural a)[i]! * (MlDsaPortable.natural b)[i]!) ∧
      ∀ i < 256, |(r.val[i]!).val| ≤ 8380416 ⦄ := by
  apply WP.spec_mono (MlDsaPortable.mldsa_pointwise_spec c a b ha hb)
  intro r hr
  refine ⟨fun i hi => ?_, fun i hi => (hr i hi).2⟩
  have he := ofInt_of_modEq (hr i hi).1
  simpa only [MlDsaPortable.natural_get _ i hi, ofInt_eq_cast, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat] using he

end rind.x86_64.MlDsaRoutines
