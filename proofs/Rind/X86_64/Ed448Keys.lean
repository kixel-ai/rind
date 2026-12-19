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

private theorem eq_array_spec (s : Slice U8) (a : Array U8 56#usize) :
    Shared0Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU8 s a ⦃ _ => True ⦄ :=
  WP.spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 s a.to_slice
    (fun x y => by simp [liftFun2])) fun _ _ => trivial

-- The sign byte and the three constant comparisons are reached only after
-- conversion to a 57-byte array.
private theorem small_order_spec (bytes : Slice U8) :
    high.ed448.has_small_order bytes ⦃ _ => True ⦄ := by
  unfold high.ed448.has_small_order
  step with core.array.TryFromArrayCopySlice.try_from.step 57#usize core.marker.CopyU8 bytes as ⟨r, _⟩
  rcases r with a | e
  · step as ⟨i, _⟩
    split_ifs <;> try simp only [WP.spec_ok]
    all_goals
      step with Scalar.slice_index_range_to_spec a 56#usize (by scalar_tac)
      step with eq_array_spec
      step
      step with eq_array_spec
      step
      step
      step with eq_array_spec
      split_ifs <;> simp
  · simp

/-- A length mismatch rejects before verification, even without a point invariant. -/
theorem ed448_verify_wrong_length (pk : high.signature.ed448.PublicKey) (msg sig : Slice U8)
    (h : sig.len ≠ 114#usize) :
    high.signature.ed448.PublicKey.verify pk msg sig = ok (.Err .BadSignature) := by
  simp [high.signature.ed448.PublicKey.verify, high.ed448.Ed448VerifyingKey.verify,
    core.array.TryFromSharedArraySlice.try_from, h, core.result.Result.map_err,
    high.ed448.Ed448VerifyingKey.verify.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorError.call_once]

/-- Every accepted encoding supplies the point representation needed by
verification. The signature slice is checked before the 114-byte read. -/
theorem ed448_verify_panic_free (hd : IfmaDispatchValid) (bytes : Slice U8) :
    high.signature.ed448.PublicKey.new bytes ⦃ r =>
      ∀ pk, r = .Ok pk → ∀ msg sig : Slice U8,
        PanicFree (high.signature.ed448.PublicKey.verify pk msg sig) ⦄ := by
  unfold high.signature.ed448.PublicKey.new high.ed448.Ed448VerifyingKey.from_bytes
  simp only [low.entry.Entry.new_public, bind_ok, Std.bind_assoc]
  step with small_order_spec bytes as ⟨b⟩
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step with VerifyingKey.from_bytes_spec bytes as ⟨r, hr, _⟩
    rcases r with vk | e
    · obtain ⟨_, A, hA, _⟩ := hr vk rfl
      simp only [core.result.Result.map, P.Insts.CoreOpsFunctionFnOnceTupleVerifyingKeyEd448VerifyingKey.call_once,
        P.Insts.CoreOpsFunctionFnOnceTupleEd448VerifyingKeyPublicKey.call_once,
        high.ed448.Ed448VerifyingKey.constructor, high.signature.ed448.PublicKey.constructor, bind_ok, WP.spec_ok]
      intro pk eq msg sig
      injection eq with hpk
      subst pk
      by_cases h : sig.len = 114#usize
      · simp only [high.signature.ed448.PublicKey.verify, high.ed448.Ed448VerifyingKey.verify,
          low.entry.Entry.new_public, bind_ok, core.array.TryFromSharedArraySlice.try_from, dite_eq_left h,
          core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch]
        exact .of_spec (VerifyingKey.verify_spec hd vk A hA _ msg)
      · rw [ed448_verify_wrong_length _ _ _ h]
        intro e
        simp
    · simp [core.result.Result.map]
  · simp [core.result.Result.map]

theorem ed448_spki_panic_free (hd : IfmaDispatchValid) (der : Slice U8) :
    PanicFree (high.signature.ed448.PublicKey.from_spki der) := by
  apply PanicFree.of_spec (P := fun _ => True)
  unfold high.signature.ed448.PublicKey.from_spki high.asn1.oid.id_ed448 high.spki.decode
  step with rind.der.id_ed448_spec as ⟨o, _⟩
  simp only [bind_ok, lift]
  step with rind.der.spki_decode_spec der _ none as ⟨r, _⟩
  rcases r with b | e
  · simp only [resultOfDer, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    exact WP.spec_mono (ed448_verify_panic_free hd b) fun _ _ => trivial
  · simp [resultOfDer]

end rind.x86_64.curve448
