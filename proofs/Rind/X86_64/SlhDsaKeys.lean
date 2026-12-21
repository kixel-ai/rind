module
public import Rind.X86_64.SlhDsaSign
public import Rind.Der.Keys
public import Rind.PanicFree
import all Aeneas.Std.Core.Cmp
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec.slhdsa

namespace rind.x86_64.SlhDsaSign

open rind.x86_64.slhdsa SlhDsaApi SlhDsaGlue high.signature.slh_dsa

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual core.convert.FromSame
  error.Error.Insts.CoreConvertFromKeyFormatError.from

private theorem new_spec {X SK : Type} {mp : Usize}
    (inst : ParameterSet X (Std.Array U8 mp) SK)
    (hpk : IsBytes inst.midslhdsaParamsInst.utilByteArrayPublicKeyInst) (bytes : Slice U8) :
    PublicKey.new inst bytes ⦃ _ => True ⦄ := by
  unfold PublicKey.new
  simp only [show inst.midslhdsaParamsInst.utilByteArrayInst (T := Std.Array U8 mp) =
      inst.midslhdsaParamsInst.utilByteArrayPublicKeyInst from rfl, hpk.zeroed, hpk.as_mut, hpk.as_ref,
    Array.Insts.CoreConvertAsRefSlice, Array.Insts.CoreConvertAsRefSlice.as_ref,
    Array.Insts.CoreConvertAsMutSlice, Array.Insts.CoreConvertAsMutSlice.as_mut, bind_ok]
  split
  · simp
  · rename_i hl
    rw [bne_usize, len_val, len_val, not_not] at hl
    step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8
      (Slice.from (Std.Array.repeat mp 0#u8).val (by scalar_tac)) bytes
      (by simpa [Slice.length] using hl.symm)

theorem new_panic_free {X SK : Type} {mp : Usize}
    (inst : ParameterSet X (Std.Array U8 mp) SK)
    (hpk : IsBytes inst.midslhdsaParamsInst.utilByteArrayPublicKeyInst) (bytes : Slice U8) :
    PanicFree (PublicKey.new inst bytes) :=
  .of_spec (new_spec inst hpk bytes)

theorem spki_panic_free {X SK : Type} {mp : Usize}
    (inst : ParameterSet X (Std.Array U8 mp) SK)
    (hpk : IsBytes inst.midslhdsaParamsInst.utilByteArrayPublicKeyInst)
    (ho : ∃ a, inst.ALGORITHM = ok a) (der : Slice U8) :
    PanicFree (PublicKey.from_spki inst der) := by
  obtain ⟨a, ha⟩ := ho
  apply PanicFree.of_spec (P := fun _ => True)
  unfold PublicKey.from_spki high.spki.decode
  simp only [ha, bind_ok, lift]
  step with rind.der.spki_decode_spec der _ none as ⟨r, _⟩
  rcases r with b | e
  · simp only [resultOfDer, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    exact new_spec inst hpk b
  · simp [resultOfDer]

theorem pkcs8_panic_free (hb : Sha256Blocks) (h512 : RunsSha512) (h3 : RunsSha3)
    (hent : ∃ e, low.entry.Entry.new_secret = ok e)
    {X : Type} {mp m : Usize} (inst : ParameterSet X (Std.Array U8 mp) (Std.Array U8 m))
    (P : Params) (hP : P ∈ all) (hc : Consts inst.midslhdsaParamsInst P) (hg : Glue)
    (hpk : IsBytes inst.midslhdsaParamsInst.utilByteArrayPublicKeyInst) (hmp : mp.val = 2 * P.n)
    (hsk : IsBytes inst.midslhdsaParamsInst.utilByteArraySecretKeyInst) (hm : m.val = 4 * P.n)
    (ho : ∃ a, inst.ALGORITHM = ok a) (der : Slice U8) :
    PanicFree (KeyPair.from_pkcs8 inst der) := by
  obtain ⟨a, ha⟩ := ho
  obtain ⟨e, he⟩ := hent
  apply PanicFree.of_spec (P := fun _ => True)
  unfold KeyPair.from_pkcs8 high.pkcs8.Key.decode
  simp only [he, ha, bind_ok, lift]
  step with rind.der.pkcs8_decode_spec der _ none as ⟨r, _⟩
  rcases r with key | err
  · have parts : high.pkcs8.Key.into_parts key ⦃ _ => True ⦄ := by
      unfold high.pkcs8.Key.into_parts rind.der.high.pkcs8.Key.into_parts
      obtain ⟨_, _, _, _, ⟨pub, _⟩⟩ := key
      cases pub <;> simp [rind.der.high.asn1.OctetString.as_octets, rind.der.high.asn1.BitString.as_octets]
    simp only [resultOfDer, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    refine WP.spec_bind parts ?_
    rintro ⟨sk, pub⟩ _
    step with from_secret_key_spec hb h512 h3 ⟨e, he⟩ _ P hP hc hg hsk hm sk as ⟨r, _⟩
    rcases r with pair | err
    · simp only [bind_ok]
      step with from_pair_spec inst P hc hpk hmp hsk hm pair as ⟨kp, _⟩
      cases pub with
      | none => simp
      | some pk =>
        simp only [PublicKey.Insts.CoreConvertAsRefSliceU8.as_ref,
          show inst.midslhdsaParamsInst.utilByteArrayInst (T := Std.Array U8 mp) =
            inst.midslhdsaParamsInst.utilByteArrayPublicKeyInst from rfl, hpk.as_ref,
          Array.Insts.CoreConvertAsRefSlice, Array.Insts.CoreConvertAsRefSlice.as_ref, bind_ok]
        step with public_bytes_ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) rfl rfl pk _ as ⟨b, _⟩
        cases b <;> simp
    · simp
  · simp [resultOfDer]

end rind.x86_64.SlhDsaSign
