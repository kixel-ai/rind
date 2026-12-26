module
public import Rind.PanicFree
public import Rind.Armv7.Mont -- So `admin/lean-modules` sees this edge.
public import Rind.Armv7.RsaApi
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa rind.armv7.rsa

namespace rind.armv7

/-- The signature API with PKCS#1 v1.5 and SHA-256, on every CPU tier. -/
theorem pkcs1_sha256_verify (h : Runs) (hb : Sha256Blocks) (pk : high.signature.rsa.PublicKey)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (message signature : Slice U8) (hm : message.length ≤ maxInput)
    (hm32 : message.length < 2 ^ 32) :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA256 message signature ⦃ r =>
      if N.size < 2048 then r = .Err (.KeyRejected .RsaModulus)
      else (r = .Ok () ↔ rsassaPkcs1v15Verify N E sha256.hash digestInfoSha256 (bv message.val)
        (bv signature.val)) ⦄ :=
  rsa_pkcs1_sha256_verify_spec h hb pk N E hk message signature hm hm32

/-- The signature API with PSS, SHA-256, MGF1-SHA256 and a 32-byte salt. -/
theorem pss_sha256_verify (h : Runs) (hb : Sha256Blocks) (pk : high.signature.rsa.PublicKey)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (message signature : Slice U8) (hm : message.length ≤ maxInput)
    (hm32 : message.length < 2 ^ 32) :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA256 message signature ⦃ r =>
      if N.size < 2048 then r = .Err (.KeyRejected .RsaModulus)
      else (r = .Ok () ↔ RsassaPss N E sha256.hash 32 (bv message.val) (bv signature.val) (some 32)) ⦄ :=
  rsa_pss_sha256_verify_spec h hb pk N E hk message signature hm hm32

/-! ## RSA key loading and verification never panic -/

theorem rsa_signature_from_pkcs1_panic_free (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (der : Slice U8) : PanicFree (high.signature.rsa.PublicKey.from_pkcs1 der) :=
  .of_spec (rsa_signature_from_pkcs1_load_spec h hheld der)

theorem rsa_signature_from_spki_panic_free (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (der : Slice U8) : PanicFree (high.signature.rsa.PublicKey.from_spki der) :=
  .of_spec (rsa_signature_from_spki_load_spec h hheld der)

theorem rsa_sha256_verify_panic_free (h : Runs) (hb : Sha256Blocks)
    (pk : high.signature.rsa.PublicKey) (N E : Nat) (hk : KeyLoaded pk.key N E)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) (hm32 : message.length < 2 ^ 32) :
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA256 message signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA256 message signature) :=
  ⟨.of_spec (pkcs1_sha256_verify h hb pk N E hk message signature hm hm32),
    .of_spec (pss_sha256_verify h hb pk N E hk message signature hm hm32)⟩

theorem rsa_sha256_any_salt_1024_verify_panic_free (h : Runs) (hb : Sha256Blocks)
    (pk : high.signature.rsa.PublicKey) (N E : Nat) (hk : KeyLoaded pk.key N E)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) (hm32 : message.length < 2 ^ 32) :
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA256_ANY_SALT message
      signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.legacy.PKCS1_1024_SHA256 message
      signature) :=
  ⟨.of_spec (rsa_pss_sha256_any_salt_verify_spec h hb pk N E hk message signature hm hm32),
    .of_spec (rsa_pkcs1_1024_sha256_verify_spec h hb pk N E hk message signature hm hm32)⟩

theorem rsa_sha1_verify_panic_free (h : Runs) (hb : Sha1Blocks)
    (pk : high.signature.rsa.PublicKey) (N E : Nat) (hk : KeyLoaded pk.key N E)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) (hm32 : message.length < 2 ^ 32) :
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.legacy.PKCS1_SHA1 message
      signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.legacy.PKCS1_1024_SHA1 message
      signature) :=
  ⟨.of_spec (rsa_pkcs1_sha1_verify_spec h hb _ (by simp [global_simps]) pk N E hk message signature hm hm32),
    .of_spec (rsa_pkcs1_sha1_verify_spec h hb _ (by simp [global_simps]) pk N E hk message signature hm hm32)⟩

theorem rsa_sha512_verify_panic_free (h : Runs) (hs : RunsSha512)
    (pk : high.signature.rsa.PublicKey) (N E : Nat) (hk : KeyLoaded pk.key N E)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) (hm32 : message.length < 2 ^ 32) :
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA384_ANY_SALT message
      signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA512_ANY_SALT message
      signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.legacy.PKCS1_1024_SHA512 message
      signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.legacy.PKCS1_3072_SHA384 message
      signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA384 message signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA384 message signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA512 message signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA512 message signature) :=
  ⟨.of_spec (rsa_pss_sha384_any_salt_verify_spec h hs pk N E hk message signature hm hm32),
    .of_spec (rsa_pss_sha512_any_salt_verify_spec h hs pk N E hk message signature hm hm32),
    .of_spec (rsa_pkcs1_1024_sha512_verify_spec h hs pk N E hk message signature hm hm32),
    .of_spec (rsa_pkcs1_3072_sha384_verify_spec h hs pk N E hk message signature hm hm32),
    .of_spec (rsa_pkcs1_sha384_verify_spec h hs pk N E hk message signature hm hm32),
    .of_spec (rsa_pss_sha384_verify_spec h hs pk N E hk message signature hm hm32),
    .of_spec (rsa_pkcs1_sha512_verify_spec h hs pk N E hk message signature hm hm32),
    .of_spec (rsa_pss_sha512_verify_spec h hs pk N E hk message signature hm hm32)⟩

end rind.armv7
