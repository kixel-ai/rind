module
public import Rind.Aarch64.VgPbkdf2Audit
public import Rind.Aarch64.Pbkdf2Witnesses
public section

open Aeneas Aeneas.Std Result rind.spec
namespace rind.aarch64

/-! `VgPbkdf2Audit` supplies the runs of VG's PBKDF2 routines that
`Rind.Aarch64.Pbkdf2Vg` takes as `RunsPbkdf2`. -/

/-- `Secret::derive` writes RFC 8018's PBKDF2, for an output of at least one
and at most `u32::MAX` blocks, and refuses any other, on either branch. -/
theorem kdf.secret_derive_spec (a : high.hmac.Algorithm) (hr : RunsHmac a) (P : List Byte)
    (s : high.pbkdf2.Secret) (hs : SecretOf a P s)
    (iterations : core.num.nonzero.NonZero U32 core.num.niche_types.NonZeroU32Inner)
    (hi : 0 < iterations.val) (salt out : Slice U8)
    (hm : hmacBlock a + salt.length + 4 ≤ maxInput) :
    high.pbkdf2.Secret.derive s iterations salt out ⦃ r =>
      if 0 < out.length ∧ (out.length + tagLen a - 1) / tagLen a ≤ U32.max then
        r.1 = .Ok () ∧ r.2.length = out.length ∧
          bv r.2.val = pbkdf2 (hmacOf a) (tagLen a) P (bv salt.val) iterations.val out.length
      else r = (.Err .WrongLength, out) ⦄ :=
  secret_derive_spec_of_runs pbkdf2Runs a hr P s hs iterations hi salt out hm

/-- `Secret::verify` accepts exactly PBKDF2's output, of at least the tag's
length and at most `u32::MAX` blocks, on either branch. -/
theorem kdf.secret_verify_spec (a : high.hmac.Algorithm) (hr : RunsHmac a) (P : List Byte)
    (s : high.pbkdf2.Secret) (hs : SecretOf a P s)
    (iterations : core.num.nonzero.NonZero U32 core.num.niche_types.NonZeroU32Inner)
    (hi : 0 < iterations.val) (salt prev : Slice U8)
    (hm : hmacBlock a + salt.length + 4 ≤ maxInput) :
    high.pbkdf2.Secret.verify s iterations salt prev ⦃ r =>
      r = if prev.length < tagLen a ∨ ¬ (prev.length + tagLen a - 1) / tagLen a ≤ U32.max then
        .Err .WrongLength
      else if bv prev.val = pbkdf2 (hmacOf a) (tagLen a) P (bv salt.val) iterations.val
          prev.length then .Ok ()
      else .Err .BadSignature ⦄ :=
  secret_verify_spec_of_runs pbkdf2Runs a hr P s hs iterations hi salt prev hm

namespace witness

theorem pbkdf2SecretDerive (h : RunsSha512) : hypotheses_of% kdf.secret_derive_spec := by
  obtain ⟨k, hk⟩ := key h
  exact ⟨.HMAC_SHA512, ⟨h.1, h⟩, [], .Rind k, hk, ⟨1#u32⟩, by decide,
    emptyBytes, (Array.repeat 64#usize 0#u8).to_slice, pbkdf2InputBound, trivial⟩

theorem pbkdf2SecretVerify (h : RunsSha512) : hypotheses_of% kdf.secret_verify_spec := by
  obtain ⟨k, hk⟩ := key h
  exact ⟨.HMAC_SHA512, ⟨h.1, h⟩, [], .Rind k, hk, ⟨1#u32⟩, by decide,
    emptyBytes, (Array.repeat 64#usize 0#u8).to_slice, pbkdf2InputBound, trivial⟩

end witness

end rind.aarch64
