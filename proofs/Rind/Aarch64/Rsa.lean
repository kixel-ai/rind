module
public import Rind.PanicFree
public import Rind.Aarch64.OaepApi
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa rind.aarch64.rsa

/-!
# RSA verification, loading, signing and OAEP on aarch64

The signature API's RSA verification, key-pair loading and SHA-2 signing, and
OAEP's encryption and decryption with SHA-256, which
`admin/prove` writes from x86_64's proofs: `posint` over aws-lc's
`bn_mul_mont`, whose Montgomery products `mont_products` proves at every
width from the Lean dispatch proof, with `R² mod n` from
pyca/verified-garbage's `vg_rsa_public_precompute`, which every aarch64 CPU
runs, by `Rind.Aarch64.VgRsa`'s generated bridge.
-/

namespace rind.aarch64

/-- The signature API with PKCS#1 v1.5 and SHA-256. -/
theorem pkcs1_sha256_verify (h : Runs) (hb : Sha256Blocks) (pk : high.signature.rsa.PublicKey)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (message signature : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA256 message signature ⦃ r =>
      if N.size < 2048 then r = .Err (.KeyRejected .RsaModulus)
      else (r = .Ok () ↔ rsassaPkcs1v15Verify N E sha256.hash digestInfoSha256 (bv message.val)
        (bv signature.val)) ⦄ :=
  rsa_pkcs1_sha256_verify_spec h hb pk N E hk (mont_products _) message signature hm

/-- The signature API with PSS, SHA-256, MGF1-SHA256 and a 32-byte salt. -/
theorem pss_sha256_verify (h : Runs) (hb : Sha256Blocks) (pk : high.signature.rsa.PublicKey)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (message signature : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA256 message signature ⦃ r =>
      if N.size < 2048 then r = .Err (.KeyRejected .RsaModulus)
      else (r = .Ok () ↔ RsassaPss N E sha256.hash 32 (bv message.val) (bv signature.val) (some 32)) ⦄ :=
  rsa_pss_sha256_verify_spec h hb pk N E hk (mont_products _) message signature hm

/-! ## RSA-2048 signing -/

/-- A 2048-bit modulus whose factors have at most 1024 bits has factors of
16 words, a width the private operation is proven at. -/
private theorem rsa2048_factor_words {key : high.rsa.SigningKey} {pub : high.rsa.VerifyingKey}
    {N E D P Q DP DQ QINV : Nat} (hkp : RsaKeysOf key pub N E D P Q DP DQ QINV)
    (hN : N.size = 2048) (hP : P.size ≤ 1024) (hQ : Q.size ≤ 1024) :
    key.p.used.val = 16 ∨ key.p.used.val = 32 := by
  have hw := (rsa2048_widths N P Q hkp.crt.1 hN hP hQ).2
  obtain ⟨-, -, -, -, -, -, -, -, -, hpw, -⟩ := hkp
  exact .inl (hpw.trans hw)

/-- RSA-2048 signing with `sign::PKCS1_SHA256`. -/
theorem rsa2048_pkcs1_sha256_sign_spec (h : Runs) (hb : Sha256Blocks)
    (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hN : N.size = 2048) (hP : P.size ≤ 1024) (hQ : Q.size ≤ 1024)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PKCS1_SHA256 message ⦃ r =>
      Pkcs1SignedValid .sha256 N D message r ⦄ :=
  rsa_pkcs1_sha256_sign_spec h hb kp N E D P Q DP DQ QINV hkp hPp hQp
    (rsa2048_factor_words hkp hN hP hQ) message hm

/-- RSA-2048 signing with `sign::PSS_SHA256`. -/
theorem rsa2048_pss_sha256_sign_spec (h : Runs) (hb : Sha256Blocks) (hfill : getrandom.Returns 32#usize)
    (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hN : N.size = 2048) (hP : P.size ≤ 1024) (hQ : Q.size ≤ 1024)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PSS_SHA256 message ⦃ r =>
      PssSignedValid .sha256 N E D message r ⦄ :=
  rsa_pss_sha256_sign_spec h hb hfill kp N E D P Q DP DQ QINV hkp hPp hQp
    (rsa2048_factor_words hkp hN hP hQ) message hm

/-! ## RSA-4096 signing -/

/-- A 4096-bit modulus whose factors have at most 2048 bits has factors of
32 words, a width the private operation is proven at. -/
private theorem rsa4096_factor_words {kp : high.signature.rsa.KeyPair} {N E D P Q DP DQ QINV : Nat}
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV) (hN : N.size = 4096) (hP : P.size ≤ 2048) (hQ : Q.size ≤ 2048) :
    kp.key.p.used.val = 16 ∨ kp.key.p.used.val = 32 := by
  have hw := rsa4096_key_words N P Q hkp.crt.1 hN hP hQ
  obtain ⟨-, -, -, -, -, -, -, -, -, hpw, -⟩ := hkp
  exact .inr (hpw.trans hw)

/-- RSA-4096 signing with `sign::PKCS1_SHA256`. -/
theorem rsa4096_pkcs1_sha256_sign_spec (h : Runs) (hb : Sha256Blocks)
    (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hN : N.size = 4096) (hP : P.size ≤ 2048) (hQ : Q.size ≤ 2048)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PKCS1_SHA256 message ⦃ r =>
      Pkcs1SignedValid .sha256 N D message r ⦄ :=
  rsa_pkcs1_sha256_sign_spec h hb kp N E D P Q DP DQ QINV hkp hPp hQp
    (rsa4096_factor_words hkp hN hP hQ) message hm

/-! ## OAEP with SHA-256 -/

/-- `EncryptingKey::encrypt` with any loaded key bound to `OAEP_SHA256`: RFC
8017's ciphertext for the seed drawn, or the length or randomness error. -/
theorem rsa_oaep_sha256_encrypt_spec (h : Runs) (hb : Sha256Blocks) (hfill : getrandom.Returns 32#usize)
    (pk : high.oaep.EncryptingKey) (ha : pk.algorithm = some high.oaep.OAEP_SHA256)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (message label : Slice U8) (hl : label.length ≤ maxInput) :
    pk.encrypt message label ⦃ r =>
      match r with
      | .Ok c => high.oaep.Ciphertext.Insts.CoreConvertAsRefSliceU8.as_ref c ⦃ s =>
          OaepEncrypted N E sha256.hash 32#usize (bv label.val) (bv message.val) (.Ok (bv s.val)) ⦄
      | .Err e => OaepEncrypted N E sha256.hash 32#usize (bv label.val) (bv message.val) (.Err e) ⦄ :=
  rsa_oaep_encrypt_spec h (L := 32#usize) (sha256_hashSpec hb) sha256_ctx_new_spec sha256_zeroed_output_spec
    (by decide) maxInput_ge hfill pk ⟨.Sha256, by simp [ha, global_simps], .sha256⟩ N E hk message label hl

/-- `DecryptingKey::decrypt` with an RSA-2048 key bound to `OAEP_SHA256`: RFC
8017's decryption with `c^d mod n`, or `DecryptFailed` where it refuses. -/
theorem rsa2048_oaep_sha256_decrypt_spec (h : Runs) (hb : Sha256Blocks)
    (dk : high.oaep.DecryptingKey) (ha : dk.public.algorithm = some high.oaep.OAEP_SHA256)
    (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeysOf dk.key dk.public.key N E D P Q DP DQ QINV)
    (hPp : P.Prime) (hQp : Q.Prime) (hN : N.size = 2048) (hP : P.size ≤ 1024) (hQ : Q.size ≤ 1024)
    (ciphertext label : Slice U8) (hl : label.length ≤ maxInput) :
    dk.decrypt ciphertext label ⦃ r =>
      match r with
      | .Ok m => high.oaep.Plaintext.Insts.CoreConvertAsRefSliceU8.as_ref m ⦃ s =>
          OaepDecryptedValid N D sha256.hash 32 (bv label.val) (bv ciphertext.val) (.Ok (bv s.val)) ⦄
      | .Err e => OaepDecryptedValid N D sha256.hash 32 (bv label.val) (bv ciphertext.val) (.Err e) ⦄ :=
  rsa_oaep_decrypt_valid_spec h (sha256_hashSpec hb) sha256_ctx_new_spec sha256_zeroed_output_spec
    (by decide) maxInput_ge hb.held dk ⟨.Sha256, by simp [ha, global_simps], .sha256⟩
    N E D P Q DP DQ QINV hkp hPp hQp (rsa2048_factor_words hkp hN hP hQ) ciphertext label hl

/-! ## RSA key loading and verification never panic -/

theorem rsa_signature_from_pkcs1_panic_free (h : Runs) (hheld : RsaLoadChecks)
    (der : Slice U8) : PanicFree (high.signature.rsa.PublicKey.from_pkcs1 der) :=
  .of_spec (rsa_signature_from_pkcs1_load_spec h hheld der)

theorem rsa_signature_from_spki_panic_free (h : Runs) (hheld : RsaLoadChecks)
    (der : Slice U8) : PanicFree (high.signature.rsa.PublicKey.from_spki der) :=
  .of_spec (rsa_signature_from_spki_load_spec h hheld der)

theorem rsa_sha256_verify_panic_free (h : Runs) (hb : Sha256Blocks)
    (pk : high.signature.rsa.PublicKey) (N E : Nat) (hk : KeyLoaded pk.key N E)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) :
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA256 message signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA256 message signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA256_ANY_SALT message
      signature) ∧
    (∀ salt, PanicFree (high.signature.rsa.VerificationAlgorithm.pss_sha256 salt) ∧
      high.signature.rsa.VerificationAlgorithm.pss_sha256 salt ⦃ algorithm =>
        PanicFree (high.signature.rsa.PublicKey.verify pk algorithm message signature) ⦄) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.legacy.PKCS1_1024_SHA256 message
      signature) :=
  ⟨.of_spec (pkcs1_sha256_verify h hb pk N E hk message signature hm),
    .of_spec (pss_sha256_verify h hb pk N E hk message signature hm),
    .of_spec (rsa_pss_sha256_any_salt_verify_spec h hb pk N E hk (mont_products _) message signature hm),
    fun salt => PanicFree.of_bind_spec (verify_pss_sha256_algorithm salt)
      (rsa_pss_sha256_salt_verify_spec h hb pk N E hk (mont_products _) salt message signature hm),
    .of_spec (rsa_pkcs1_1024_sha256_verify_spec h hb pk N E hk (mont_products _) message signature hm)⟩

theorem rsa_sha1_verify_panic_free (h : Runs) (hb : Sha1Blocks)
    (pk : high.signature.rsa.PublicKey) (N E : Nat) (hk : KeyLoaded pk.key N E)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) :
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.legacy.PKCS1_SHA1 message
      signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.legacy.PKCS1_1024_SHA1 message
      signature) :=
  ⟨.of_spec (rsa_pkcs1_sha1_verify_spec h hb _ (by simp [global_simps]) pk N E hk (mont_products _) message signature hm),
    .of_spec (rsa_pkcs1_sha1_verify_spec h hb _ (by simp [global_simps]) pk N E hk (mont_products _) message signature hm)⟩

theorem rsa_sha512_verify_panic_free (h : Runs) (hs : RunsSha512)
    (pk : high.signature.rsa.PublicKey) (N E : Nat) (hk : KeyLoaded pk.key N E)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) :
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA384_ANY_SALT message
      signature) ∧
    (∀ salt, PanicFree (high.signature.rsa.VerificationAlgorithm.pss_sha384 salt) ∧
      high.signature.rsa.VerificationAlgorithm.pss_sha384 salt ⦃ algorithm =>
        PanicFree (high.signature.rsa.PublicKey.verify pk algorithm message signature) ⦄) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA512_ANY_SALT message
      signature) ∧
    (∀ salt, PanicFree (high.signature.rsa.VerificationAlgorithm.pss_sha512 salt) ∧
      high.signature.rsa.VerificationAlgorithm.pss_sha512 salt ⦃ algorithm =>
        PanicFree (high.signature.rsa.PublicKey.verify pk algorithm message signature) ⦄) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.legacy.PKCS1_1024_SHA512 message
      signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.legacy.PKCS1_3072_SHA384 message
      signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA384 message signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA384 message signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA512 message signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA512 message signature) :=
  have hP := mont_products ((N.size + 63) / 64)
  ⟨.of_spec (rsa_pss_sha384_any_salt_verify_spec h hs pk N E hk hP message signature hm),
    fun salt => PanicFree.of_bind_spec (verify_pss_sha384_algorithm salt)
      (rsa_pss_sha384_salt_verify_spec h hs pk N E hk hP salt message signature hm),
    .of_spec (rsa_pss_sha512_any_salt_verify_spec h hs pk N E hk hP message signature hm),
    fun salt => PanicFree.of_bind_spec (verify_pss_sha512_algorithm salt)
      (rsa_pss_sha512_salt_verify_spec h hs pk N E hk hP salt message signature hm),
    .of_spec (rsa_pkcs1_1024_sha512_verify_spec h hs pk N E hk hP message signature hm),
    .of_spec (rsa_pkcs1_3072_sha384_verify_spec h hs pk N E hk hP message signature hm),
    .of_spec (rsa_pkcs1_sha384_verify_spec h hs pk N E hk hP message signature hm),
    .of_spec (rsa_pss_sha384_verify_spec h hs pk N E hk hP message signature hm),
    .of_spec (rsa_pkcs1_sha512_verify_spec h hs pk N E hk hP message signature hm),
    .of_spec (rsa_pss_sha512_verify_spec h hs pk N E hk hP message signature hm)⟩

/-- RSA component loading and public-key dispatch do not panic. -/
theorem rsa_key_pair_from_components_panic_free (h : Runs) (hheld : RsaLoadChecks)
    {T : Type} (inst : core.convert.AsRef T (Slice U8)) (c : high.signature.rsa.KeyPairComponents T)
    (b : high.rsa.Components) (hb : ComponentBytes inst c b) :
    PanicFree (high.signature.rsa.KeyPair.from_components inst c) :=
  .of_spec (rsa_key_pair_from_components_spec h hheld inst c b hb)

/-- RSA PKCS#8 key loading and public-key dispatch do not panic. -/
theorem rsa_key_pair_from_pkcs8_panic_free (h : Runs) (hheld : RsaLoadChecks)
    (der : Slice U8) :
    PanicFree (high.signature.rsa.KeyPair.from_pkcs8 der) :=
  .of_spec (rsa_key_pair_from_pkcs8_spec h hheld der)

/-- RSA PKCS#1 key loading and public-key dispatch do not panic. -/
theorem rsa_key_pair_from_pkcs1_panic_free (h : Runs) (hheld : RsaLoadChecks)
    (der : Slice U8) :
    PanicFree (high.signature.rsa.KeyPair.from_pkcs1 der) :=
  .of_spec (rsa_key_pair_from_pkcs1_spec h hheld der)

/-- Each static RSA signer is panic-free for an accepted key and bounded message. -/
theorem rsa_pkcs1_sha256_sign_panic_free (h : Runs) (hb : Sha256Blocks)
    (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hcrt : kp.key.p.used.val = 16 ∨ kp.key.p.used.val = 32)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    PanicFree (high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PKCS1_SHA256 message) :=
  sign_pkcs1_sha256 ▸ .of_spec (rsa_pkcs1_sign_spec h .sha256 (RsaHash.pkcs1Spec256 hb) kp N E D P Q DP DQ QINV hkp hcrt message hm)

theorem rsa_pkcs1_sha384_sign_panic_free (h : Runs) (hb : RunsSha512)
    (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hcrt : kp.key.p.used.val = 16 ∨ kp.key.p.used.val = 32)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    PanicFree (high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PKCS1_SHA384 message) :=
  sign_pkcs1_sha384 ▸ .of_spec (rsa_pkcs1_sign_spec h .sha384 (RsaHash.pkcs1Spec384 hb) kp N E D P Q DP DQ QINV hkp hcrt message hm)

theorem rsa_pkcs1_sha512_sign_panic_free (h : Runs) (hb : RunsSha512)
    (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hcrt : kp.key.p.used.val = 16 ∨ kp.key.p.used.val = 32)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    PanicFree (high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PKCS1_SHA512 message) :=
  sign_pkcs1_sha512 ▸ .of_spec (rsa_pkcs1_sign_spec h .sha512 (RsaHash.pkcs1Spec512 hb) kp N E D P Q DP DQ QINV hkp hcrt message hm)

theorem rsa_pss_sha256_sign_panic_free (h : Runs) (hb : Sha256Blocks) (hfill : getrandom.Returns 32#usize)
    (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hcrt : kp.key.p.used.val = 16 ∨ kp.key.p.used.val = 32)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    PanicFree (high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PSS_SHA256 message) :=
  sign_pss_sha256 ▸ .of_spec (rsa_pss_sign_spec h .sha256 (RsaHash.pssSpec256 hb) hfill kp N E D P Q DP DQ QINV hkp hcrt message hm)

theorem rsa_pss_sha384_sign_panic_free (h : Runs) (hb : RunsSha512) (hfill : getrandom.Returns 48#usize)
    (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hcrt : kp.key.p.used.val = 16 ∨ kp.key.p.used.val = 32)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    PanicFree (high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PSS_SHA384 message) :=
  sign_pss_sha384 ▸ .of_spec (rsa_pss_sign_spec h .sha384 (RsaHash.pssSpec384 hb) hfill kp N E D P Q DP DQ QINV hkp hcrt message hm)

theorem rsa_pss_sha512_sign_panic_free (h : Runs) (hb : RunsSha512) (hfill : getrandom.Returns 64#usize)
    (kp : high.signature.rsa.KeyPair) (N E D P Q DP DQ QINV : Nat)
    (hkp : RsaKeyPairOf kp N E D P Q DP DQ QINV)
    (hcrt : kp.key.p.used.val = 16 ∨ kp.key.p.used.val = 32)
    (message : Slice U8) (hm : message.length ≤ maxInput) :
    PanicFree (high.signature.rsa.KeyPair.sign kp high.signature.rsa.sign.PSS_SHA512 message) :=
  sign_pss_sha512 ▸ .of_spec (rsa_pss_sign_spec h .sha512 (RsaHash.pssSpec512 hb) hfill kp N E D P Q DP DQ QINV hkp hcrt message hm)

end rind.aarch64
