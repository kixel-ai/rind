import Rind.Aarch64.Funs
import Rind.MlDsaRounding

/-!
# NEON ML-DSA decomposition and hint use

The assembly takes canonical inputs. Each output has an exclusive mutable
reference, so it cannot overlap the code or either input. The two immutable
inputs to hint use may overlap. The wrapper passes a copy of the input
polynomial beside the destination. Aeneas gives both the same initial value.
`admin/prove bytes` checks each assembly block against its HOL Light object.
-/

open Aeneas Aeneas.Std Result VG.Spec.MlDsa rind.spec.mldsa

namespace rind.aarch64.MlDsaRoutines

/-- The array passed by reference to the assembly. -/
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

/-- `MLDSA_DECOMPOSE_32_SUBROUTINE_CORRECT`.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/mldsa_decompose_32.ml#L525 -/
axiom decompose32_axiom (dst a : Coeffs) (ha : Canonical a) :
  low.aarch64.mldsa_decompose_32.mldsa_decompose_32 dst a
    ⦃ out => ∀ i, parts out i = holDecompose 523776 (unsigned a i) ⦄

/-- `MLDSA_DECOMPOSE_88_SUBROUTINE_CORRECT`.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/mldsa_decompose_88.ml#L525 -/
axiom decompose88_axiom (dst a : Coeffs) (ha : Canonical a) :
  low.aarch64.mldsa_decompose_88.mldsa_decompose_88 dst a
    ⦃ out => ∀ i, parts out i = holDecompose 190464 (unsigned a i) ⦄

/-- `MLDSA_USE_HINT_32_SUBROUTINE_CORRECT`.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/mldsa_poly_use_hint_32.ml#L850 -/
axiom useHint32_axiom (dst a h : Coeffs) (ha : Canonical a) (hh : ∀ i, unsigned h i ≤ 1) :
  low.aarch64.mldsa_poly_use_hint_32.mldsa_poly_use_hint_32 dst a h
    ⦃ out => ∀ i, (out.val[i.val]!).bv =
      BitVec.ofNat 32 (holUseHint32 (unsigned h i) (unsigned a i)) ⦄

/-- `MLDSA_USE_HINT_88_SUBROUTINE_CORRECT`.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/mldsa_poly_use_hint_88.ml#L899 -/
axiom useHint88_axiom (dst a h : Coeffs) (ha : Canonical a) (hh : ∀ i, unsigned h i ≤ 1) :
  low.aarch64.mldsa_poly_use_hint_88.mldsa_poly_use_hint_88 dst a h
    ⦃ out => ∀ i, (out.val[i.val]!).bv =
      BitVec.ofNat 32 (holUseHint88 (unsigned h i) (unsigned a i)) ⦄

/-- Both mutable outputs of the ML-DSA-65/87 wrapper are Algorithm 36's parts. -/
theorem decompose32_spec (dst a : Coeffs) (ha : Canonical a) :
    low.aarch64.mldsa.mldsa_decompose_32 dst a ⦃ out => ∀ i,
      (((parts out i).1 : Int), (parts out i).2) = decompose 261888 (coeff a ha i) ⦄ := by
  apply WP.spec_mono (decompose32_axiom dst a ha)
  intro out hout i
  rw [hout i]
  exact decompose_eq (coeff a ha i) 261888

/-- Both mutable outputs of the ML-DSA-44 wrapper are Algorithm 36's parts. -/
theorem decompose88_spec (dst a : Coeffs) (ha : Canonical a) :
    low.aarch64.mldsa.mldsa_decompose_88 dst a ⦃ out => ∀ i,
      (((parts out i).1 : Int), (parts out i).2) = decompose 95232 (coeff a ha i) ⦄ := by
  apply WP.spec_mono (decompose88_axiom dst a ha)
  intro out hout i
  rw [hout i]
  exact decompose_eq (coeff a ha i) 95232

/-- The in-place ML-DSA-65/87 wrapper applies Algorithm 40 to each coefficient. -/
theorem useHint32_spec (a h : Coeffs) (ha : Canonical a) (b : Fin 256 → Bool)
    (hh : ∀ i, unsigned h i = (b i).toNat) :
    low.aarch64.mldsa.mldsa_poly_use_hint_32 a h ⦃ out => ∀ i : Fin 256,
      (out.val[i.val]!).bv = BitVec.ofInt 32 (useHint 261888 (b i) (coeff a ha i)) ⦄ := by
  apply WP.spec_mono (useHint32_axiom a a h ha (fun i => by rw [hh]; cases b i <;> decide))
  intro out hout i
  rw [hout i, hh i, ← useHint32_eq]
  rfl

/-- The in-place ML-DSA-44 wrapper applies Algorithm 40 to each coefficient. -/
theorem useHint88_spec (a h : Coeffs) (ha : Canonical a) (b : Fin 256 → Bool)
    (hh : ∀ i, unsigned h i = (b i).toNat) :
    low.aarch64.mldsa.mldsa_poly_use_hint_88 a h ⦃ out => ∀ i : Fin 256,
      (out.val[i.val]!).bv = BitVec.ofInt 32 (useHint 95232 (b i) (coeff a ha i)) ⦄ := by
  apply WP.spec_mono (useHint88_axiom a a h ha (fun i => by rw [hh]; cases b i <;> decide))
  intro out hout i
  rw [hout i, hh i, ← useHint88_eq]
  rfl

end rind.aarch64.MlDsaRoutines
