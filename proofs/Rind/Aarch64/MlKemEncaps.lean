import Rind.Aarch64.MlKemDecapKey
open Aeneas Aeneas.Std Result rind.spec Spec Spec.MLKEM rind.spec.mlkem rind.spec.s2n

/-!
# ML-KEM-768's encapsulation through rind's arithmetic on aarch64

aarch64 never runs pyca/verified-garbage's key generation or decapsulation
(`vg_key_pair_none`), and runs its encapsulation only on the SHA-3
instructions, so the encapsulation theorems here, which aarch64, where VG's
encapsulation always runs, has no counterpart of, assume
`low::aarch64::mlkem768_vg::Encaps::check` finds none (`NoVgEncaps`). Each
theorem that samples a matrix assumes `SampleNTT` finishes on its inputs
(`Halts`), which no proof shows for every input.
-/

namespace rind.aarch64

namespace MlKemKem

open MlKemCoding MlKemLayout MlKemPoly MlKemPke MlKemEncrypt MlKemSample MlKemKeygen
open MlKemCbd (toVec_toList)
open scoped Spec.Notations

theorem vg_key_pair_none {X : Type} (P : mid.mlkem.Params X Vec Mat EkBytes CtBytes DkBytes Cache Enc)
    (hP : Is768 P) : mid.mlkem.vg_key_pair P = ok none := by
  unfold mid.mlkem.vg_key_pair
  simp only [hP.K, bind_ok]
  rfl

/-- pyca/verified-garbage's encapsulation does not run here: the CPU lacks the
SHA-3 instructions it needs, so its check finds no token. -/
def NoVgEncaps : Prop := low.aarch64.mlkem768_vg.Encaps.check = ok none

theorem vg_encaps_none (hvg : NoVgEncaps) {X : Type}
    (P : mid.mlkem.Params X Vec Mat EkBytes CtBytes DkBytes Cache Enc) (hP : Is768 P) :
    mid.mlkem.vg_encaps P = ok none := by
  unfold mid.mlkem.vg_encaps
  simp only [hP.K, bind_ok]
  exact hvg

/-- `encaps_mitigated`, which `Params::encaps` runs, is FIPS 203's
`ML-KEM.Encaps_internal` for ML-KEM-768 on aarch64 without the SHA-3
instructions, where rind's arithmetic runs, for an encapsulation key whose
bytes are `E`: through its decoded form and hash, if it holds them, and
otherwise through `Decoded::new`, given that `SampleNTT` finishes on each of
the matrix's inputs. -/
theorem encaps_mitigated_fips (hv : Simd) (h : RunsSha3) (hvg : NoVgEncaps) {X : Type}
    (P : mid.mlkem.Params X Vec Mat EkBytes CtBytes DkBytes Cache Enc) (hP : Is768 P)
    (ek : mid.mlkem.EncapKey X Vec Mat EkBytes CtBytes DkBytes Cache Enc) (E : 𝔹 1184)
    (hE : toVec 1184 ek.bytes.val ek.bytes.property = E)
    (hdec : ∀ D, ek.decoded = some D → EkDecoded D E ∧ toVec 32 ek.h_ek.val ek.h_ek.property = H E)
    (hH : ek.decoded = none → ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
      Halts (slice E 1152 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList)
    (m : mid.mlkem.Message) :
    mid.mlkem.EncapKey.encaps_mitigated P ek m ⦃ r =>
      toVec 32 r.1.val r.1.property = (Encaps_internal .ML_KEM_768 E (toVec 32 m.val m.property)).1 ∧
        toVec 1088 r.2.val r.2.property = (Encaps_internal .ML_KEM_768 E (toVec 32 m.val m.property)).2 ⦄ := by
  unfold mid.mlkem.EncapKey.encaps_mitigated
  simp only [low.ct.secret_slice, Array.to_slice_mut,
    uncurry_apply_pair, Array.from_slice_self, lift, bind_ok]
  cases hd : ek.decoded with
  | some D =>
    obtain ⟨hD, hh⟩ := hdec D hd
    exact encaps_rind_fips hv h P hP ek E hh D hD m
  | none =>
    simp only [vg_encaps_none hvg P hP, hP.ek.clone, bind_ok]
    subst hE
    step with decoded_new_spec hv h P hP ek.bytes (hH hd) as ⟨D, hD⟩
    simp only [decoded_clone P hP, bind_ok]
    step with encap_key_new_spec h P hP ek.bytes _ as ⟨ek', hb', hh', hs', hd'⟩
    exact encaps_rind_fips hv h P hP ek' _ (h_eq _ _ _ (by rw [toVec_toList]; exact hh')) _ hD m

/-- `parse_mitigated`, which `Params::parse` runs, is FIPS 203's encapsulation
key check for ML-KEM-768 on aarch64 without the SHA-3 instructions, where
rind's arithmetic runs: it accepts the key exactly when `Encaps.KeyCheck` does,
and the key it returns holds its bytes, their hash, and its decoded form
(`EkHolds`), given that `SampleNTT` finishes on each of the matrix's inputs,
which it samples before the check. -/
theorem parse_mitigated_fips (hv : Simd) (h : RunsSha3) (hvg : NoVgEncaps) {X : Type}
    (P : mid.mlkem.Params X Vec Mat EkBytes CtBytes DkBytes Cache Enc) (hP : Is768 P) (input : EkBytes)
    (hH : ∀ i : ℕ, i < 3 → ∀ j : ℕ, j < 3 →
      Halts (slice (toVec 1184 input.val input.property) 1152 32 ‖ #v[(i : Byte)] ‖ #v[(j : Byte)]).toList) :
    mid.mlkem.EncapKey.parse_mitigated P input ⦃ r => match r with
      | .Ok ek => Encaps.KeyCheck .ML_KEM_768 (toVec 1184 input.val input.property) = true ∧
          EkHolds ek (toVec 1184 input.val input.property)
      | .Err _ => Encaps.KeyCheck .ML_KEM_768 (toVec 1184 input.val input.property) = false ⦄ := by
  have hil : input.val.length = 1184 := input.property
  unfold mid.mlkem.EncapKey.parse_mitigated
  simp only [vg_encaps_none hvg P hP, hP.K, hP.ek.as_ref, hP.enc.as_ref, hP.ek.clone, bind_ok]
  step with decoded_new_spec hv h P hP input hH as ⟨D, hD⟩
  obtain ⟨⟨th, ⟨⟩⟩, ta⟩ := D
  step as ⟨s, hs⟩
  step as ⟨i1, hi1⟩
  step as ⟨t_hat, ht1, ht2⟩
  refine WP.spec_bind (to_bytes_spec hv P.VectorInst hP.vec hP.enc th _ hD.t_hat) ?_
  intro enc henc
  step as ⟨s1, hs1⟩
  step with as_flattened_spec s1 (by rw [array_length s1 enc hs1]; scalar_tac) as ⟨s2, hs2⟩
  step with slice_ne_spec t_hat s2 as ⟨b, hb⟩
  have hts : bv t_hat.val = (slice (toVec 1184 input.val input.property) 0 1152).toList := by
    rw [slice_toVec, toVec_toList, ht1, hi1, hs]
    simp [List.slice, sub]
  have hencb : bv s2.val = enc3 (fun j =>
      (PolyVector.ByteDecode (k := k .ML_KEM_768) 12 (slice (toVec 1184 input.val input.property) 0 1152))[j]!) := by
    rw [hs2, hs1]
    exact bv_flat3 enc.val enc.property _ (fun j hj => henc j hj)
  have hkc : b = true ↔ Encaps.KeyCheck .ML_KEM_768 (toVec 1184 input.val input.property) = false := by
    rw [hb, ← Bool.not_eq_true, keycheck_iff, ← hts, ← hencb, ne_eq, bv_inj, eq_comm]
  split
  · rename_i hbt
    have hk := hkc.mp hbt
    unfold error.Error.Insts.CoreConvertFromKeyFormatError.from
    simp only [bind_ok, WP.spec_ok]
    exact hk
  · rename_i hbf
    have hk : Encaps.KeyCheck .ML_KEM_768 (toVec 1184 input.val input.property) = true := by
      cases hc : Encaps.KeyCheck .ML_KEM_768 (toVec 1184 input.val input.property)
      · exact absurd (hkc.mpr hc) hbf
      · rfl
    step with encap_key_new_spec h P hP input _ as ⟨ek, hb', hh', hs', hd'⟩
    have hh2 : bv ek.h_ek.val = sha3_256 (toVec 1184 ek.bytes.val ek.bytes.property).toList := by
      rw [toVec_toList, hb']; exact hh'
    refine ⟨hk, ⟨by rw [hb'], ?_, hs', _, hd', hD⟩⟩
    rw [h_eq _ _ _ hh2]
    congr 1
    rw [hb']

end MlKemKem

namespace MlKemDecapKey

open MlKemPke MlKemKem

/-- `DecapKey::encapsulation_key`, where pyca/verified-garbage's encapsulation
does not run, returns the key's encapsulation key, so it keeps what that key
holds, such as `EkHolds`. -/
theorem encapsulation_key_spec (h : Runs) (hvg : NoVgEncaps) {X : Type}
    (P : mid.mlkem.Params X Vec Mat EkBytes CtBytes DkBytes Cache Enc) (hP : Is768 P)
    (key : mid.mlkem.DecapKey X Vec Mat EkBytes CtBytes DkBytes Cache Enc) :
    mid.mlkem.DecapKey.encapsulation_key P key ⦃ ek => ek = key.ek_pke ⦄ := by
  unfold mid.mlkem.DecapKey.encapsulation_key
  step with new_public_spec h
  simp only [vg_encaps_none hvg P hP, mid.mlkem.EncapKey.Insts.CoreCloneClone.clone, hP.ek.clone, bind_ok]
  cases hd : key.ek_pke.decoded with
  | none =>
    simp only [core.option.Option.Insts.CoreCloneClone.clone, bind_ok]
    apply (WP.spec_ok _).2
    rw [← hd]
  | some D =>
    simp only [core.option.Option.Insts.CoreCloneClone.clone, alloc.boxed.CloneBox.clone, decoded_clone P hP,
      bind_ok]
    apply (WP.spec_ok _).2
    rw [← hd]

end MlKemDecapKey

end rind.aarch64
