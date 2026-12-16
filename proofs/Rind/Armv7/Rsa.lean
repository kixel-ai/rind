module
public import Rind.PanicFree
public import Rind.Armv7.Mont
public import Rind.Armv7.RsaDispatch
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa rind.armv7.rsa

namespace rind.armv7

/-- Every key accepted by the shared RSA loader meets the bound on the
products in `RsaVerify` and `RsaPss`, for every digest and salt policy. -/
theorem PubKeyInv.products {key : mid.rsa_pub.RsaPublicKey} (h : PubKeyInv key)
    (hc : ∃ t, low.arm.cpu.HaveNeon.check = ok t) : MontProducts key.nInt.used.val :=
  mont_products hc h.2.1

private theorem loaded_products {pk : high.signature.rsa.PublicKey} {N E : Nat}
    (hk : KeyLoaded pk.key N E) (hb : Sha256Blocks) : MontProducts ((N.size + 63) / 64) := by
  rw [← hk.2.2.2]
  exact hk.1.products hb.neon

/-- The signature API with PKCS#1 v1.5 and SHA-256, on every CPU tier. -/
theorem pkcs1_sha256_verify (h : Runs) (hb : Sha256Blocks) (pk : high.signature.rsa.PublicKey)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (message signature : Slice U8) (hm : message.length ≤ maxInput)
    (hm32 : message.length < 2 ^ 32) :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA256 message signature ⦃ r =>
      if N.size < 2048 then r = .Err (.KeyRejected .RsaModulus)
      else (r = .Ok () ↔ rsassaPkcs1v15Verify N E sha256.hash digestInfoSha256 (bv message.val)
        (bv signature.val)) ⦄ :=
  rsa_pkcs1_sha256_verify_spec h hb pk N E hk (loaded_products hk hb) message signature hm hm32

/-- The signature API with PSS, SHA-256, MGF1-SHA256 and a 32-byte salt. -/
theorem pss_sha256_verify (h : Runs) (hb : Sha256Blocks) (pk : high.signature.rsa.PublicKey)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (message signature : Slice U8) (hm : message.length ≤ maxInput)
    (hm32 : message.length < 2 ^ 32) :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA256 message signature ⦃ r =>
      if N.size < 2048 then r = .Err (.KeyRejected .RsaModulus)
      else (r = .Ok () ↔ RsassaPss N E sha256.hash 32 (bv message.val) (bv signature.val) (some 32)) ⦄ :=
  rsa_pss_sha256_verify_spec h hb pk N E hk (loaded_products hk hb) message signature hm hm32

/-! ## Verification never panics

As `Rind/X86_64/PanicFree.lean` states x86_64's, for the any-salt and legacy
algorithms, on a loaded key and any signature. -/

theorem rsa_sha256_any_salt_1024_verify_panic_free (h : Runs) (hb : Sha256Blocks)
    (pk : high.signature.rsa.PublicKey) (N E : Nat) (hk : KeyLoaded pk.key N E)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) (hm32 : message.length < 2 ^ 32) :
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA256_ANY_SALT message
      signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.legacy.PKCS1_1024_SHA256 message
      signature) :=
  have hP := loaded_products hk hb
  ⟨.of_spec (rsa_pss_sha256_any_salt_verify_spec h hb pk N E hk hP message signature hm hm32),
    .of_spec (rsa_pkcs1_1024_sha256_verify_spec h hb pk N E hk hP message signature hm hm32)⟩

theorem rsa_sha1_verify_panic_free (h : Runs) (hb : Sha1Blocks)
    (pk : high.signature.rsa.PublicKey) (N E : Nat) (hk : KeyLoaded pk.key N E)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) (hm32 : message.length < 2 ^ 32) :
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.legacy.PKCS1_SHA1 message
      signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.legacy.PKCS1_1024_SHA1 message
      signature) :=
  have hP := loaded_products hk hb
  ⟨.of_spec (rsa_pkcs1_sha1_verify_spec h hb 2048#usize pk N E hk hP message signature hm hm32),
    .of_spec (rsa_pkcs1_sha1_verify_spec h hb 1024#usize pk N E hk hP message signature hm hm32)⟩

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
      signature) :=
  have hP : MontProducts ((N.size + 63) / 64) := by
    rw [← hk.2.2.2]
    exact hk.1.products hs.2.2
  ⟨.of_spec (rsa_pss_sha384_any_salt_verify_spec h hs pk N E hk hP message signature hm hm32),
    .of_spec (rsa_pss_sha512_any_salt_verify_spec h hs pk N E hk hP message signature hm hm32),
    .of_spec (rsa_pkcs1_1024_sha512_verify_spec h hs pk N E hk hP message signature hm hm32),
    .of_spec (rsa_pkcs1_3072_sha384_verify_spec h hs pk N E hk hP message signature hm hm32)⟩

end rind.armv7
