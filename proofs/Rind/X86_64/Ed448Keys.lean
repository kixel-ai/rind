module
public import Rind.X86_64.Curve448Points
public import Rind.Der.Keys
public import Rind.PanicFree
import all Aeneas.Std.Core.Cmp
@[expose] public section

open Aeneas Aeneas.Std Result
namespace rind.x86_64.curve448
open Points

attribute [local simp] core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual core.convert.FromSame
  error.Error.Insts.CoreConvertFromKeyFormatError.from low.entry.Entry.new_secret low.entry.Entry.new_public

private theorem seed_spec (hd : IfmaDispatchValid) (seed : Slice U8) :
    high.ed448.Ed448SigningKey.from_bytes seed ⦃ _ => True ⦄ := by
  unfold high.ed448.Ed448SigningKey.from_bytes
  simp only [low.entry.Entry.new_secret, bind_ok]
  step with core.array.TryFromArrayCopySlice.try_from.step 57#usize core.marker.CopyU8 seed as ⟨r, _⟩
  rcases r with a | e
  · simp only [core.result.Result.map,
      high.ed448.Ed448SigningKey.from_bytes.closure.Insts.CoreOpsFunctionFnOnceTupleArrayU857Ed448SigningKey.call_once]
    step with SigningKey.from_seed_spec hd a as ⟨k, _⟩
    simp [core.result.Result.map_err]
  · simp [core.result.Result.map, core.result.Result.map_err,
      high.ed448.Ed448SigningKey.from_bytes.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once,
      core.convert.IntoFrom.into]

private theorem public_spec (k : high.ed448.Ed448SigningKey) :
    high.ed448.Ed448SigningKey.public_key k ⦃ _ => True ⦄ := by
  unfold high.ed448.Ed448SigningKey.public_key mid.ed448.SigningKey.impl.verifying_key
    mid.ed448.VerifyingKey.Insts.CoreCloneClone.clone low.generic.curve448.TwistedPoint.Insts.CoreCloneClone.clone
  simp only [low.entry.Entry.new_public, bind_ok]
  step*

theorem ed448_pkcs8_panic_free (hd : IfmaDispatchValid) (der : Slice U8) :
    PanicFree (high.signature.ed448.KeyPair.from_pkcs8 der) := by
  have load : high.ed448.Ed448SigningKey.from_pkcs8_der der ⦃ _ => True ⦄ := by
    unfold high.ed448.Ed448SigningKey.from_pkcs8_der high.asn1.oid.id_ed448 high.pkcs8.decode_curve
    simp only [low.entry.Entry.new_secret, bind_ok, Std.bind_assoc]
    step with rind.der.id_ed448_spec as ⟨o, _⟩
    step with rind.der.decode_curve_spec der _ as ⟨r⟩
    rcases r with ⟨seed, pub⟩ | e
    · simp only [resultOfDer, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, uncurry_apply_pair]
      step with seed_spec hd seed as ⟨r⟩
      rcases r with k | e
      · cases pub with
        | none => simp
        | some pk =>
          simp only [bind_ok]
          step with public_spec k as ⟨v⟩
          simp only [high.ed448.Ed448VerifyingKey.as_bytes, mid.ed448.VerifyingKey.as_bytes, bind_ok, lift]
          step with public_bytes_ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) rfl rfl pk _ as ⟨b, _⟩
          cases b <;> simp
      · simp
    · simp [resultOfDer]
  apply PanicFree.of_spec (P := fun _ => True)
  unfold high.signature.ed448.KeyPair.from_pkcs8 high.signature.ed448.KeyPair.new
  step with load as ⟨r⟩
  rcases r with k | e
  · simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with public_spec k
  · simp

end rind.x86_64.curve448
