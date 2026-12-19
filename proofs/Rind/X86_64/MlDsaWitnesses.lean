module
public import Rind.HypothesisWitness
public import Rind.X86_64.MlDsaRoutines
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

end mlDsa

end rind.x86_64.witness
