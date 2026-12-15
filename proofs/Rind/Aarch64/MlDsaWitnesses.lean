module
public import Rind.HypothesisWitness
public import Rind.Aarch64.MlDsaRoutines
@[expose] public section

open Aeneas Aeneas.Std rind.aarch64.MlDsaRoutines
namespace rind.aarch64.witness
open rind.aarch64.mldsa

private abbrev zero := Array.repeat 256#usize 0#i32

private theorem mlDsaUnsignedZero (i : Fin 256) : unsigned zero i = 0 := by
  unfold unsigned
  rw [Array.repeat_val, List.getElem!_replicate _ (show i.val < (256#usize).val from i.isLt)]
  rfl

private theorem mlDsaCanonical : Canonical zero := by
  intro i
  rw [mlDsaUnsignedZero]
  decide

theorem mlDsaDecompose32 : hypotheses_of% decompose32_spec :=
  ⟨zero, zero, mlDsaCanonical, trivial⟩

theorem mlDsaDecompose88 : hypotheses_of% decompose88_spec := mlDsaDecompose32

theorem mlDsaUseHint32 : hypotheses_of% useHint32_spec :=
  ⟨zero, zero, mlDsaCanonical, fun _ => false, mlDsaUnsignedZero, trivial⟩

theorem mlDsaUseHint88 : hypotheses_of% useHint88_spec := mlDsaUseHint32

theorem mlDsaPointwiseAcc : hypotheses_of% pointwiseAcc_spec := by
  let v := (Array.repeat 4#usize zero).to_slice
  have coeffZero (k : Nat) (hk : k < v.length) (i : Nat) (hi : i < 256) :
      ((v.val[k]!).val[i]!).val = 0 := by
    have hk' : k < (4#usize).val := by simpa [v, Slice.length] using hk
    have hv : v.val[k]! = zero := by
      change (List.replicate (4#usize).val zero)[k]! = zero
      exact List.getElem!_replicate _ hk'
    have hz : zero.val[i]! = 0#i32 := by
      rw [Array.repeat_val, List.getElem!_replicate _ (show i < (256#usize).val from hi)]
    rw [hv, hz]
    rfl
  exact ⟨zero, v, v, rfl, Or.inl rfl, fun k hk i hi => by rw [coeffZero k hk i hi]; decide,
    fun k hk i hi => by rw [coeffZero k hk i hi]; decide, trivial⟩

end rind.aarch64.witness
