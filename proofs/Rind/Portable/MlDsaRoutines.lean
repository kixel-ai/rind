module
public import Rind.Portable.MlDsaNatural
public import Rind.MlKemPacking
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec.mldsa rind.spec.s2n.mldsa rind.portable.mldsa

/-! # ML-DSA in FIPS order

The portable target calls the same translated arithmetic as the x86_64
fallback directly. Keep the layout opaque to the shared API proofs. -/

namespace rind.portable.MlDsaRoutines

@[irreducible] def layout (i : ℕ) : ℕ := i

theorem layout_lt (i : ℕ) (hi : i < 256) : layout i < 256 := by
  unfold layout
  exact hi

theorem layout_layout (i : ℕ) (_hi : i < 256) : layout (layout i) = i := by
  unfold layout
  rfl

def ints (a : Coeffs) : ℕ → ℤ := fun i => (a.val[i]!).val

def toPoly (a : Coeffs) : Poly := poly (ints a)

theorem toPoly_get (a : Coeffs) (i : ℕ) (hi : i < 256) :
    (toPoly a)[i]! = ofInt (a.val[i]!).val := poly_get _ _ hi

def nttPoly (a : Coeffs) : Poly := poly fun i => (a.val[layout i]!).val

theorem nttPoly_get (a : Coeffs) (i : ℕ) (hi : i < 256) :
    (nttPoly a)[i]! = ofInt (a.val[layout i]!).val := poly_get _ _ hi

private theorem nttPoly_eq (a : Coeffs) : nttPoly a = MlDsaPortable.natural a := by
  unfold nttPoly layout
  rfl

theorem mldsa_ntt_spec (a : Coeffs) (hb : ∀ i < 256, |(a.val[i]!).val| ≤ 8380416) :
    low.generic.mldsa_poly.mldsa_ntt a ⦃ r => nttPoly r = ntt (toPoly a) ∧
      ∀ i < 256, |(r.val[i]!).val| ≤ 75423752 ⦄ := by
  simp only [nttPoly_eq]
  exact MlDsaPortable.mldsa_ntt_spec a hb

theorem mldsa_intt_spec (a : Coeffs) (hb : ∀ i < 256, |(a.val[i]!).val| ≤ 8380416) :
    low.generic.mldsa_poly.mldsa_intt a ⦃ r =>
      (∀ i < 256, (toPoly r)[i]! = (2 : Zq) ^ 32 * (nttInv (nttPoly a))[i]!) ∧
      ∀ i < 256, |(r.val[i]!).val| ≤ 8380416 ⦄ := by
  simp only [nttPoly_eq]
  exact MlDsaPortable.mldsa_intt_spec a hb

theorem mldsa_pointwise_spec (c a b : Coeffs)
    (ha : ∀ i < 256, |(a.val[i]!).val| ≤ 75423752) (hb : ∀ i < 256, |(b.val[i]!).val| ≤ 75423752) :
    low.generic.mldsa_poly.mldsa_pointwise c a b ⦃ r => (∀ i < 256,
      (nttPoly r)[i]! * (2 : Zq) ^ 32 = (nttPoly a)[i]! * (nttPoly b)[i]!) ∧
      ∀ i < 256, |(r.val[i]!).val| ≤ 8380416 ⦄ := by
  simp only [nttPoly_eq]
  exact natural_pointwise_spec c a b ha hb

theorem mldsa_nttunpack_spec (a : Coeffs) :
    low.generic.mldsa_poly.mldsa_nttunpack a ⦃ r => ∀ j < 256, r.val[layout j]! = a.val[j]! ⦄ := by
  apply WP.spec_mono (MlDsaPortable.mldsa_nttunpack_spec a)
  intro r hr j _
  unfold layout
  rw [hr]

theorem mldsa_reduce_spec (a : Coeffs) (ha : ∀ i < 256, |(a.val[i]!).val| ≤ 2 ^ 24) :
    low.generic.mldsa_poly.mldsa_reduce a ⦃ r => ∀ i < 256,
      (r.val[i]!).val ≡ (a.val[i]!).val [ZMOD 8380417] ∧ |(r.val[i]!).val| ≤ 6283009 ⦄ := by
  apply WP.spec_mono (MlDsaPortable.mldsa_reduce_spec a ha)
  intro r hr i hi
  exact ⟨(hr i hi).1, le_trans (hr i hi).2 (by decide)⟩

alias decompose32_spec := natural_decompose32_spec
alias decompose88_spec := natural_decompose88_spec
alias useHint32_spec := natural_useHint32_spec
alias useHint88_spec := natural_useHint88_spec
alias pointwiseAcc_spec := MlDsaPortable.mldsa_pointwise_acc_spec
alias chknorm_spec := MlDsaPortable.mldsa_chknorm_spec
export MlDsaPortable (mldsa_caddq_spec mldsa_polyz_unpack_17_spec mldsa_polyz_unpack_19_spec)

end rind.portable.MlDsaRoutines
