module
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

end rind.armv7
