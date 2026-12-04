import Rind.Aarch64.MlDsaVerify
import Rind.Aarch64.MlDsaMask
import Rind.Aarch64.MlDsaPackZ

/-!
# ML-DSA signing on aarch64

`attempt`, one turn of signing's rejection-sampling loop, step by step
against FIPS 204's Algorithm 7 (VG's `signIteration`), and `sign_internal`'s
loop over the turns against `signLoop`.
-/

open Aeneas Aeneas.Std Result VG.Spec.MlDsa rind.spec rind.spec.mldsa

namespace rind.aarch64

namespace MlDsaSign

open MlKemCoding MlDsaRoutines MlDsaPack MlDsaW1 MlDsaVerify MlDsaMask MlDsaPackZ

/-! ## `ŷ = NTT(y)` -/

/-- The first loop copies each of `y`'s `L` polynomials after them and moves
the copy into the NTT domain. -/
theorem ntt_y_spec (L : Usize) (scratch : Slice Coeffs) (hl : 2 * L.val ≤ scratch.length)
    (hb : ∀ m < L.val, ∀ j < 256, |((scratch.val[m]!).val[j]!).val| ≤ 8380416) :
    mid.mldsa.attempt_loop0 { start := 0#usize, «end» := L } scratch L ⦃ r => r.length = scratch.length ∧
      (∀ m < L.val, r.val[m]! = scratch.val[m]!) ∧
      ∀ m < L.val, toPoly (r.val[L.val + m]!) = ntt (toPoly (scratch.val[m]!)) ∧
        ∀ j < 256, |((r.val[L.val + m]!).val[j]!).val| ≤ 75423752 ⦄ := by
  unfold mid.mldsa.attempt_loop0
  apply range_loop' (σ := Slice Coeffs) L.val
    (fun t (g : Slice Coeffs) => g.length = scratch.length ∧ (∀ m < L.val, g.val[m]! = scratch.val[m]!) ∧
      ∀ m < t, toPoly (g.val[L.val + m]!) = ntt (toPoly (scratch.val[m]!)) ∧
        ∀ j < 256, |((g.val[L.val + m]!).val[j]!).val| ≤ 75423752) _ _ _
    { start := 0#usize, «end» := L } scratch rfl (by simp) ⟨rfl, fun _ _ => rfl, fun m hm => by simp at hm⟩
  rintro it g he' hs' ⟨hgl, hlo, hinv⟩
  unfold mid.mldsa.attempt_loop0.body
  step as ⟨o', it1, ho, he1⟩
  split_ifs at ho with hlt
  · obtain ⟨rfl, hst⟩ := ho
    step*
    have hgl' : g.val.length = scratch.length := hgl
    have hs0 : it.start.val < L.val := by omega
    have hmp1 : mp1 = scratch.val[it.start.val]! := by
      rw [mp1_post, ← getElem!_pos _ _ (by rw [scratch1_post, Slice.set_val_eq, List.length_set]; omega),
        scratch1_post, Slice.set_val_eq, list_set_getElem! _ _ _ (by omega), ite_eq_left rfl, mp_post,
        ← getElem!_pos g.val _ (by omega), hlo _ hs0]
    step with mldsa_ntt_spec mp1 (by rw [hmp1]; exact hb _ hs0) as ⟨a, ha, hab⟩
    have hset : ∀ m, (index_mut_back a).val[m]! = if i1.val = m then a else g.val[m]! := by
      intro m
      rw [index_mut_back_post, Slice.set_val_eq, list_set_getElem! _ _ _ (by
        rw [scratch1_post, Slice.set_val_eq, List.length_set]; omega), scratch1_post, Slice.set_val_eq]
      by_cases hm : i1.val = m
      · rw [ite_eq_left hm, ite_eq_left hm]
      · rw [ite_eq_right hm, ite_eq_right hm, list_set_getElem! _ _ _ (by omega), ite_eq_right hm]
    refine ⟨by rw [he1]; exact he', hst, by omega, by rw [index_mut_back_post, scratch1_post]; simp [hgl],
      fun m hm => ?_, fun m hm => ?_⟩
    · rw [hset m, ite_eq_right (by omega)]
      exact hlo m hm
    · rw [hset]
      by_cases hme : m = it.start.val
      · subst hme
        rw [ite_eq_left (by omega)]
        exact ⟨by rw [ha, hmp1], hab⟩
      · rw [ite_eq_right (by omega)]
        exact hinv m (by omega)
  · obtain ⟨rfl, hst⟩ := ho
    simp only [WP.spec_ok]
    have : it.start.val = L.val := by omega
    rw [this] at hinv
    exact ⟨hgl, hlo, hinv⟩

end MlDsaSign

end rind.aarch64
