module
public import Rind.HypothesisWitness
public import Rind.X86_64.MlDsaRoutines
public import Rind.X86_64.MlDsaPortableNtt
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec
namespace rind.x86_64.witness
open rind.x86_64.mldsa

/-! ## x86_64 ML-DSA AVX2 routines

Zero polynomials are canonical and meet every coefficient bound. -/

namespace mlDsa

open MlDsaRoutines

private abbrev zero : Coeffs := Array.repeat 256#usize 0#i32

private theorem zero_at (i : Nat) (hi : i < 256) : zero.val[i]! = 0#i32 := by
  rw [Array.repeat_val, List.getElem!_replicate _ (show i < (256#usize).val from hi)]

private theorem unsigned_zero (i : Fin 256) : unsigned zero i = 0 := by
  simp only [unsigned]; rw [zero_at i.val i.isLt]; rfl

private theorem zeroCanonical : Canonical zero := fun i => by
  rw [unsigned_zero]; decide

private abbrev polys : Slice low.generic.mldsa_poly.MldsaPoly :=
  Slice.from (List.replicate 4 zero) (by simp; scalar_tac)

private theorem polysBound (B : Int) (hB : 0 ≤ B) :
    ∀ k < polys.length, ∀ j < 256, |((polys.val[k]!).val[j]!).val| ≤ B := by
  intro k hk j hj
  have hk' : k < 4 := by simpa [polys] using hk
  rw [Slice.from_val, List.getElem!_replicate _ hk', zero_at j hj]
  simpa using hB

theorem decompose32 (havx : HasAvx2) : hypotheses_of% MlDsaRoutines.decompose32_spec :=
  ⟨havx, zero, zero, zeroCanonical, trivial⟩

theorem decompose88 (havx : HasAvx2) : hypotheses_of% MlDsaRoutines.decompose88_spec :=
  ⟨havx, zero, zero, zeroCanonical, trivial⟩

theorem useHint32 (havx : HasAvx2) : hypotheses_of% MlDsaRoutines.useHint32_spec :=
  ⟨havx, zero, zero, zeroCanonical, fun _ => false, fun i => by rw [unsigned_zero]; rfl, trivial⟩

theorem useHint88 (havx : HasAvx2) : hypotheses_of% MlDsaRoutines.useHint88_spec :=
  ⟨havx, zero, zero, zeroCanonical, fun _ => false, fun i => by rw [unsigned_zero]; rfl, trivial⟩

theorem pointwiseAcc (havx : HasAvx2) : hypotheses_of% MlDsaRoutines.pointwiseAcc_spec :=
  ⟨havx, zero, polys, polys, rfl, Or.inl (by simp [polys]), polysBound _ (by norm_num),
    polysBound _ (by norm_num), trivial⟩

theorem rejUniformTable : hypotheses_of% MlDsaRoutines.rej_uniform_table_spec := trivial

/-! The portable routines use the same zero polynomials without an AVX2 premise. -/

private theorem portableCanonical :
    ∀ i < 256, 0 ≤ (zero.val[i]!).val ∧ (zero.val[i]!).val < 8380417 := by
  intro i hi
  rw [zero_at i hi]
  decide

private theorem zeroHint : ∀ i < 256, (zero.val[i]!).val = 0 ∨ (zero.val[i]!).val = 1 := by
  intro i hi
  rw [zero_at i hi]
  exact Or.inl rfl

theorem portableMontgomery : hypotheses_of% MlDsaPortable.montgomery_reduce_spec :=
  ⟨0#i64, by norm_num, trivial⟩

theorem portableCaddq : hypotheses_of% MlDsaPortable.mldsa_caddq_spec :=
  ⟨zero, fun i hi => by rw [zero_at i hi]; norm_num, trivial⟩

theorem portableReduce : hypotheses_of% MlDsaPortable.mldsa_reduce_spec :=
  ⟨zero, fun i hi => by rw [zero_at i hi]; norm_num, trivial⟩

theorem portableCheckNorm : hypotheses_of% MlDsaPortable.mldsa_chknorm_spec :=
  ⟨zero, 1#u64, by decide, fun i hi => by rw [zero_at i hi]; norm_num, trivial⟩

theorem portableDecompose32 : hypotheses_of% MlDsaPortable.mldsa_decompose_32_spec :=
  ⟨zero, zero, portableCanonical, trivial⟩

theorem portableUseHint32 : hypotheses_of% MlDsaPortable.mldsa_poly_use_hint_32_spec :=
  ⟨zero, zero, portableCanonical, zeroHint, trivial⟩

theorem portableDecompose88 : hypotheses_of% MlDsaPortable.mldsa_decompose_88_spec :=
  ⟨zero, zero, portableCanonical, trivial⟩

theorem portableUseHint88 : hypotheses_of% MlDsaPortable.mldsa_poly_use_hint_88_spec :=
  ⟨zero, zero, portableCanonical, zeroHint, trivial⟩

theorem portableUnpack17 : hypotheses_of% MlDsaPortable.mldsa_polyz_unpack_17_spec :=
  ⟨zero, Array.repeat 576#usize 0#u8, trivial⟩

theorem portableUnpack19 : hypotheses_of% MlDsaPortable.mldsa_polyz_unpack_19_spec :=
  ⟨zero, Array.repeat 640#usize 0#u8, trivial⟩

theorem portableNtt : hypotheses_of% MlDsaPortable.mldsa_ntt_spec :=
  ⟨zero, fun i hi => by rw [zero_at i hi]; norm_num, trivial⟩

theorem portableIntt : hypotheses_of% MlDsaPortable.mldsa_intt_spec :=
  ⟨zero, fun i hi => by rw [zero_at i hi]; norm_num, trivial⟩

theorem portableNttUnpack : hypotheses_of% MlDsaPortable.mldsa_nttunpack_spec :=
  ⟨zero, trivial⟩

theorem portablePointwise : hypotheses_of% MlDsaPortable.mldsa_pointwise_spec :=
  ⟨zero, zero, zero,
    fun i hi => by rw [zero_at i hi]; norm_num,
    fun i hi => by rw [zero_at i hi]; norm_num, trivial⟩

theorem portablePointwiseAcc : hypotheses_of% MlDsaPortable.mldsa_pointwise_acc_spec :=
  ⟨zero, polys, polys, rfl, Or.inl (by simp [polys]),
    polysBound _ (by norm_num), polysBound _ (by norm_num), trivial⟩

end mlDsa

end rind.x86_64.witness
