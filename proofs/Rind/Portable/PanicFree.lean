module
public import Rind.PanicFree
public import Rind.Portable.RsaApi
public import Rind.Portable.X25519Agreement
public import Rind.Portable.XWing
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa rind.portable.mlkem rind.portable.rsa

/-!
# Hostile-input entry points never panic on the portable backend

As `Rind/X86_64/PanicFree.lean` states x86_64's: RSA public-key loading for
every DER input, and verification with any key it loads, of any signature and
any message within `maxInput`. The loaders' bound of 8192 bits
is what `mont_products` needs of the modulus.
-/

namespace rind.portable

-- `impl Algorithm for X25519`, which the API's generic functions call.
open rind.portable.high.agreement.X25519.Insts renaming RindHighAgreementAlgorithmPrivateKeyArrayU832ArrayU832ArrayU832 → x25519Algorithm

theorem x25519_public_key_new_panic_free (h : Runs) (b : Slice U8) :
    PanicFree (high.agreement.PublicKey.new x25519Algorithm b) :=
  .of_spec (x25519_public_key_new h b)

theorem x25519_agree_panic_free (h : Runs) (key) (peer) :
    PanicFree (high.agreement.PrivateKey.agree x25519Algorithm key peer) :=
  .of_spec (x25519_agree h key peer)

theorem xwing_ciphertext_new_panic_free (s : Slice U8) : PanicFree (high.kem.Ciphertext.new XWing.inst s) :=
  .of_spec (XWing.ciphertext_new s)

theorem rsa_signature_from_pkcs1_panic_free (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (der : Slice U8) : PanicFree (high.signature.rsa.PublicKey.from_pkcs1 der) :=
  .of_spec (rsa_signature_from_pkcs1_load_spec h hheld der)

theorem rsa_signature_from_spki_panic_free (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (der : Slice U8) : PanicFree (high.signature.rsa.PublicKey.from_spki der) :=
  .of_spec (rsa_signature_from_spki_load_spec h hheld der)

/-- PKCS#1 v1.5 and PSS verification with SHA-256 never panic on a loaded key
of at most 8192 bits, whatever the signature. -/
theorem rsa_sha256_verify_panic_free (h : Runs) (hb : Sha256Blocks) (pk : high.signature.rsa.PublicKey)
    (N E : Nat) (hk : KeyLoaded pk.key N E) (hN : N.size ≤ 8192) (message signature : Slice U8)
    (hm : message.length ≤ maxInput) :
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA256 message signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA256 message signature) :=
  have hP : MontProducts ((N.size + 63) / 64) := mont_products (by omega)
  ⟨.of_spec (rsa_pkcs1_sha256_verify_spec h hb pk N E hk hP message signature hm),
    .of_spec (rsa_pss_sha256_verify_spec h hb pk N E hk hP message signature hm)⟩

/-- As `rsa_sha256_verify_panic_free`, for PSS with a salt of any length or
of a chosen one, and for PKCS#1 v1.5 down to 1024 bits. -/
theorem rsa_sha256_any_salt_1024_verify_panic_free (h : Runs) (hb : Sha256Blocks)
    (pk : high.signature.rsa.PublicKey) (N E : Nat) (hk : KeyLoaded pk.key N E) (hN : N.size ≤ 8192)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) :
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA256_ANY_SALT message
      signature) ∧
    (∀ salt, PanicFree (high.signature.rsa.VerificationAlgorithm.pss_sha256 salt) ∧
      high.signature.rsa.VerificationAlgorithm.pss_sha256 salt ⦃ algorithm =>
        PanicFree (high.signature.rsa.PublicKey.verify pk algorithm message signature) ⦄) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.legacy.PKCS1_1024_SHA256 message
      signature) :=
  have hP : MontProducts ((N.size + 63) / 64) := mont_products (by omega)
  ⟨.of_spec (rsa_pss_sha256_any_salt_verify_spec h hb pk N E hk hP message signature hm),
    fun salt => PanicFree.of_bind_spec (verify_pss_sha256_algorithm salt)
      (rsa_pss_sha256_salt_verify_spec h hb pk N E hk hP salt message signature hm),
    .of_spec (rsa_pkcs1_1024_sha256_verify_spec h hb pk N E hk hP message signature hm)⟩

/-- PKCS#1 v1.5 verification with SHA-1 never panics on a loaded key of at
most 8192 bits, whatever the signature. -/
theorem rsa_sha1_verify_panic_free (h : Runs) (hb : Sha1Blocks)
    (pk : high.signature.rsa.PublicKey) (N E : Nat) (hk : KeyLoaded pk.key N E) (hN : N.size ≤ 8192)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) :
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.legacy.PKCS1_SHA1 message
      signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.legacy.PKCS1_1024_SHA1 message
      signature) :=
  have hP : MontProducts ((N.size + 63) / 64) := mont_products (by omega)
  ⟨.of_spec (rsa_pkcs1_sha1_verify_spec h hb _ (by simp [global_simps]) pk N E hk hP message signature hm),
    .of_spec (rsa_pkcs1_sha1_verify_spec h hb _ (by simp [global_simps]) pk N E hk hP message signature hm)⟩

/-- SHA-384 and SHA-512 verification, including any-salt and
chosen-salt PSS and the legacy minimum modulus sizes for PKCS#1 v1.5, never
panic on a loaded key of at most 8192 bits, whatever the signature. -/
theorem rsa_sha512_verify_panic_free (h : Runs) (hs : RunsSha512)
    (pk : high.signature.rsa.PublicKey) (N E : Nat) (hk : KeyLoaded pk.key N E) (hN : N.size ≤ 8192)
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
  have hP : MontProducts ((N.size + 63) / 64) := mont_products (by omega)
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

/-- `PublicKey::from_spki` never panics, and neither does SHA-256 verification
with any key it returns. -/
theorem rsa_spki_verify_panic_free (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (hb : Sha256Blocks) (der : Slice U8) :
    high.signature.rsa.PublicKey.from_spki der ⦃ r =>
      ∀ pk, r = .Ok pk → ∀ message signature : Slice U8, message.length ≤ maxInput →
        PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA256 message
          signature) ∧
        PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA256 message
          signature) ⦄ := by
  apply WP.spec_mono (rsa_signature_from_spki_load_spec h hheld der)
  rintro r hr pk rfl message signature hm
  unfold rsaLoadDer at hr
  split at hr
  · simp at hr
  · exact rsa_sha256_verify_panic_free h hb pk _ _ hr.1 hr.2.2.1 message signature hm

/-- As `rsa_spki_verify_panic_free`, for `PublicKey::from_pkcs1`'s PKCS#1 DER. -/
theorem rsa_pkcs1_verify_panic_free (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (hb : Sha256Blocks) (der : Slice U8) :
    high.signature.rsa.PublicKey.from_pkcs1 der ⦃ r =>
      ∀ pk, r = .Ok pk → ∀ message signature : Slice U8, message.length ≤ maxInput →
        PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA256 message
          signature) ∧
        PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA256 message
          signature) ⦄ := by
  apply WP.spec_mono (rsa_signature_from_pkcs1_load_spec h hheld der)
  rintro r hr pk rfl message signature hm
  unfold rsaLoadDer at hr
  split at hr
  · simp at hr
  · exact rsa_sha256_verify_panic_free h hb pk _ _ hr.1 hr.2.2.1 message signature hm

end rind.portable
