module
public import Rind.PanicFree
public import Rind.Armv7.Mont
public import Rind.Armv7.RsaDispatch
public import Rind.Armv7.RsaLoad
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

/-! ## Signing -/

/-- A 2048-bit modulus whose factors have at most 1024 bits has factors of
16 words, a width the private operation is proven at. -/
private theorem rsa2048_factor_words {kp : high.signature.rsa.KeyPair} {N E D P Q DP DQ QINV : Nat}
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV) (hN : N.size = 2048) (hP : P.size ≤ 1024) (hQ : Q.size ≤ 1024) :
    kp.key.p.used.val = 16 ∨ kp.key.p.used.val = 32 := by
  have hw := (rsa2048_widths N P Q hkp.crt.1 hN hP hQ).2
  obtain ⟨-, -, -, -, -, -, -, -, -, hpw, -⟩ := hkp
  exact .inl (hpw.trans hw)

/-- As `rsa2048_factor_words`, for a 4096-bit modulus. -/
private theorem rsa4096_factor_words {kp : high.signature.rsa.KeyPair} {N E D P Q DP DQ QINV : Nat}
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV) (hN : N.size = 4096) (hP : P.size ≤ 2048) (hQ : Q.size ≤ 2048) :
    kp.key.p.used.val = 16 ∨ kp.key.p.used.val = 32 := by
  have hlt : N < 2 ^ (P.size + Q.size) := by
    rw [hkp.crt.1, pow_add]
    exact Nat.mul_lt_mul'' (Nat.lt_size_self P) (Nat.lt_size_self Q)
  have := Nat.size_le.mpr hlt
  have hw : keyWords P Q = 32 := by unfold keyWords; omega
  obtain ⟨-, -, -, -, -, -, -, -, -, hpw, -⟩ := hkp
  exact .inr (hpw.trans hw)

/-- RSA-2048 signing with `sign::PKCS1_SHA256`, for a message AArch32 can
address. -/
theorem rsa2048_pkcs1_sha256_sign_spec (h : Runs) (hb : Sha256Blocks)
    (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hN : N.size = 2048) (hP : P.size ≤ 1024) (hQ : Q.size ≤ 1024)
    (message : Slice U8) (hm : message.length ≤ maxInput) (hm32 : message.length < 2 ^ 32) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PKCS1_SHA256 message ⦃ r =>
      Pkcs1SignedValid .sha256 N D message r ⦄ :=
  rsa_pkcs1_sha256_sign_spec h hb hb.neon kp N E D P Q DP DQ QINV hkp hPp hQp
    (rsa2048_factor_words hkp hN hP hQ) message hm hm32

/-- RSA-2048 signing with `sign::PSS_SHA256`, for a message AArch32 can
address. -/
theorem rsa2048_pss_sha256_sign_spec (h : Runs) (hb : Sha256Blocks) (hfill : getrandom.Returns 32#usize)
    (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hN : N.size = 2048) (hP : P.size ≤ 1024) (hQ : Q.size ≤ 1024)
    (message : Slice U8) (hm : message.length ≤ maxInput) (hm32 : message.length < 2 ^ 32) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PSS_SHA256 message ⦃ r =>
      PssSignedValid .sha256 N E D message r ⦄ :=
  rsa_pss_sha256_sign_spec h hb hfill hb.neon kp N E D P Q DP DQ QINV hkp hPp hQp
    (rsa2048_factor_words hkp hN hP hQ) message hm hm32

/-- RSA-4096 signing with `sign::PKCS1_SHA256`, for a message AArch32 can
address. -/
theorem rsa4096_pkcs1_sha256_sign_spec (h : Runs) (hb : Sha256Blocks)
    (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hN : N.size = 4096) (hP : P.size ≤ 2048) (hQ : Q.size ≤ 2048)
    (message : Slice U8) (hm : message.length ≤ maxInput) (hm32 : message.length < 2 ^ 32) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PKCS1_SHA256 message ⦃ r =>
      Pkcs1SignedValid .sha256 N D message r ⦄ :=
  rsa_pkcs1_sha256_sign_spec h hb hb.neon kp N E D P Q DP DQ QINV hkp hPp hQp
    (rsa4096_factor_words hkp hN hP hQ) message hm hm32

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
      signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA384 message signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA384 message signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA512 message signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA512 message signature) :=
  have hP : MontProducts ((N.size + 63) / 64) := by
    rw [← hk.2.2.2]
    exact hk.1.products hs.2.2
  ⟨.of_spec (rsa_pss_sha384_any_salt_verify_spec h hs pk N E hk hP message signature hm hm32),
    .of_spec (rsa_pss_sha512_any_salt_verify_spec h hs pk N E hk hP message signature hm hm32),
    .of_spec (rsa_pkcs1_1024_sha512_verify_spec h hs pk N E hk hP message signature hm hm32),
    .of_spec (rsa_pkcs1_3072_sha384_verify_spec h hs pk N E hk hP message signature hm hm32),
    .of_spec (rsa_pkcs1_sha384_verify_spec h hs pk N E hk hP message signature hm hm32),
    .of_spec (rsa_pss_sha384_verify_spec h hs pk N E hk hP message signature hm hm32),
    .of_spec (rsa_pkcs1_sha512_verify_spec h hs pk N E hk hP message signature hm hm32),
    .of_spec (rsa_pss_sha512_verify_spec h hs pk N E hk hP message signature hm hm32)⟩

end rind.armv7
