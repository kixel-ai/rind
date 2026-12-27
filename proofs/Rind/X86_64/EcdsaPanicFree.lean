module
public import Rind.X86_64.P256AgreementKeyLoad
public import Rind.X86_64.P384AgreementKeyLoad
public import Rind.X86_64.P521AgreementKeyLoad
public import Rind.X86_64.P521Signature
public import Rind.PanicFree
public import Rind.X86_64.EcdsaPublicKey
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.nist rind.x86_64.curves

/-!
# NIST key loading, agreement and ECDSA verification never panic

`VerifyPanicFree` follows from each curve's `public_key_new_fixed` and
`public_key_new_asn1` for cross-digest verification. SPKI decoding feeds
the extracted bytes to the same point parser. `admin/prove` writes the
aarch64 and armv7 copies. The armv7 proofs bound messages by the 32-bit
slice length and use the P-384 multiplier's scalar bound.
-/

namespace rind.x86_64

/-- `PublicKey::new` with `alg` never panics on `bytes`, and neither does
`verify` with a key it returns. -/
def VerifyPanicFree (alg : high.signature.ecdsa.VerificationAlgorithm) (bytes : Slice U8) : Prop :=
  high.signature.ecdsa.PublicKey.new alg bytes ⦃ r =>
    ∀ pk, r = .Ok pk → ∀ msg sig : Slice U8, msg.length ≤ maxInput →
      PanicFree (high.signature.ecdsa.PublicKey.verify pk msg sig) ⦄

theorem P256.sec1Outcome_ok {α : Type} {bytes : List U8} {good : nist.Point → α → Prop} {a : α}
    (h : P256.sec1Outcome bytes good (.Ok a)) : ∃ Q, good Q a := by
  unfold P256.sec1Outcome at h
  repeat' split at h
  all_goals try (unfold x962Outcome at h; repeat' split at h)
  all_goals simp_all
  all_goals exact ⟨_, h⟩

theorem P384.sec1Outcome_ok {α : Type} {bytes : List U8} {good : nist.Point → α → Prop} {a : α}
    (h : P384.sec1Outcome bytes good (.Ok a)) : ∃ Q, good Q a := by
  unfold P384.sec1Outcome at h
  repeat' split at h
  all_goals try (unfold P384.x962Outcome at h; repeat' split at h)
  all_goals simp_all
  all_goals exact ⟨_, h⟩

theorem P521.sec1Outcome_ok {α : Type} {bytes : List U8} {good : nist.Point → α → Prop} {a : α}
    (h : P521.sec1Outcome bytes good (.Ok a)) : ∃ Q, good Q a := by
  unfold P521.sec1Outcome at h
  repeat' split at h
  all_goals try (unfold P521.x962Outcome at h; repeat' split at h)
  all_goals simp_all
  all_goals exact ⟨_, h⟩

/-- What `PublicKey::new` states of each key it returns gives
`VerifyPanicFree`, whichever curve's `sec1Outcome` it states it in. -/
theorem VerifyPanicFree.of_outcome {alg : high.signature.ecdsa.VerificationAlgorithm} {bytes : Slice U8}
    {outcome : (nist.Point → high.signature.ecdsa.PublicKey → Prop) →
      core.result.Result high.signature.ecdsa.PublicKey error.Error → Prop}
    (hok : ∀ {good pk}, outcome good (.Ok pk) → ∃ Q, good Q pk)
    {good : nist.Point → Slice U8 → Slice U8 → core.result.Result Unit error.Error → Prop}
    (h : high.signature.ecdsa.PublicKey.new alg bytes ⦃ r =>
      outcome (fun Q pk => ∀ msg sig : Slice U8, msg.length ≤ maxInput →
        high.signature.ecdsa.PublicKey.verify pk msg sig ⦃ v => good Q msg sig v ⦄) r ⦄) :
    VerifyPanicFree alg bytes := by
  apply WP.spec_mono h
  rintro r hr pk rfl msg sig hm
  obtain ⟨_, hv⟩ := hok hr
  exact .of_spec (hv msg sig hm)

/-- P-256 with SHA-384 and SHA-512. -/
theorem p256_ecdsa_sha512_verify_panic_free (h : Runs) (hvg : RunsP256) (hheld : Held)
    (hsha : RunsSha512) (bytes : Slice U8) :
    VerifyPanicFree high.signature.ecdsa.verify.P256_SHA384_FIXED bytes ∧
    VerifyPanicFree high.signature.ecdsa.verify.P256_SHA384_ASN1 bytes ∧
    VerifyPanicFree high.signature.ecdsa.verify.P256_SHA512_FIXED bytes ∧
    VerifyPanicFree high.signature.ecdsa.verify.P256_SHA512_ASN1 bytes :=
  ⟨.of_outcome P256.sec1Outcome_ok
      (P256.public_key_new_fixed h hvg hheld (hinst := Sha384Sig) high.signature.ecdsa.verify.P256_SHA384_FIXED
        (by simp [high.signature.ecdsa.verify.P256_SHA384_FIXED])
        (by intros; simp [high.signature.ecdsa.PublicKey.verify, high.signature.ecdsa.PublicKey.impl.algorithm,
          high.signature.ecdsa.zeroable_get, high.signature.ecdsa.verify.P256_SHA384_FIXED])
        (sha384_hashSpec hsha) (by decide) bytes),
    .of_outcome P256.sec1Outcome_ok
      (P256.public_key_new_asn1 h hvg hheld (hinst := Sha384Sig) high.signature.ecdsa.verify.P256_SHA384_ASN1
        (by simp [high.signature.ecdsa.verify.P256_SHA384_ASN1])
        (by intros; simp [high.signature.ecdsa.PublicKey.verify, high.signature.ecdsa.PublicKey.impl.algorithm,
          high.signature.ecdsa.zeroable_get, high.signature.ecdsa.verify.P256_SHA384_ASN1])
        (sha384_hashSpec hsha) (by decide) bytes),
    .of_outcome P256.sec1Outcome_ok
      (P256.public_key_new_fixed h hvg hheld (hinst := Sha512Sig) high.signature.ecdsa.verify.P256_SHA512_FIXED
        (by simp [high.signature.ecdsa.verify.P256_SHA512_FIXED])
        (by intros; simp [high.signature.ecdsa.PublicKey.verify, high.signature.ecdsa.PublicKey.impl.algorithm,
          high.signature.ecdsa.zeroable_get, high.signature.ecdsa.verify.P256_SHA512_FIXED])
        (sha512_hashSpec hsha) (by decide) bytes),
    .of_outcome P256.sec1Outcome_ok
      (P256.public_key_new_asn1 h hvg hheld (hinst := Sha512Sig) high.signature.ecdsa.verify.P256_SHA512_ASN1
        (by simp [high.signature.ecdsa.verify.P256_SHA512_ASN1])
        (by intros; simp [high.signature.ecdsa.PublicKey.verify, high.signature.ecdsa.PublicKey.impl.algorithm,
          high.signature.ecdsa.zeroable_get, high.signature.ecdsa.verify.P256_SHA512_ASN1])
        (sha512_hashSpec hsha) (by decide) bytes)⟩

/-- P-384 with SHA-256. -/
theorem p384_ecdsa_sha256_verify_panic_free (h : Runs) (hvg : RunsP384) (hheld : Held)
    (hsha : Sha256Blocks) (bytes : Slice U8) :
    VerifyPanicFree high.signature.ecdsa.verify.P384_SHA256_FIXED bytes ∧
    VerifyPanicFree high.signature.ecdsa.verify.P384_SHA256_ASN1 bytes :=
  ⟨.of_outcome P384.sec1Outcome_ok
      (P384.public_key_new_fixed h hvg hheld (hinst := Sha256Sig) high.signature.ecdsa.verify.P384_SHA256_FIXED
        (by simp [high.signature.ecdsa.verify.P384_SHA256_FIXED])
        (by intros; simp [high.signature.ecdsa.PublicKey.verify, high.signature.ecdsa.PublicKey.impl.algorithm,
          high.signature.ecdsa.zeroable_get, high.signature.ecdsa.verify.P384_SHA256_FIXED])
        (sha256_hashSpec hsha) bytes),
    .of_outcome P384.sec1Outcome_ok
      (P384.public_key_new_asn1 h hvg hheld (hinst := Sha256Sig) high.signature.ecdsa.verify.P384_SHA256_ASN1
        (by simp [high.signature.ecdsa.verify.P384_SHA256_ASN1])
        (by intros; simp [high.signature.ecdsa.PublicKey.verify, high.signature.ecdsa.PublicKey.impl.algorithm,
          high.signature.ecdsa.zeroable_get, high.signature.ecdsa.verify.P384_SHA256_ASN1])
        (sha256_hashSpec hsha) bytes)⟩

/-- P-384 with SHA-512. -/
theorem p384_ecdsa_sha512_verify_panic_free (h : Runs) (hvg : RunsP384) (hheld : Held)
    (hsha : RunsSha512) (bytes : Slice U8) :
    VerifyPanicFree high.signature.ecdsa.verify.P384_SHA512_FIXED bytes ∧
    VerifyPanicFree high.signature.ecdsa.verify.P384_SHA512_ASN1 bytes :=
  ⟨.of_outcome P384.sec1Outcome_ok
      (P384.public_key_new_fixed h hvg hheld (hinst := Sha512Sig) high.signature.ecdsa.verify.P384_SHA512_FIXED
        (by simp [high.signature.ecdsa.verify.P384_SHA512_FIXED])
        (by intros; simp [high.signature.ecdsa.PublicKey.verify, high.signature.ecdsa.PublicKey.impl.algorithm,
          high.signature.ecdsa.zeroable_get, high.signature.ecdsa.verify.P384_SHA512_FIXED])
        (sha512_hashSpec hsha) bytes),
    .of_outcome P384.sec1Outcome_ok
      (P384.public_key_new_asn1 h hvg hheld (hinst := Sha512Sig) high.signature.ecdsa.verify.P384_SHA512_ASN1
        (by simp [high.signature.ecdsa.verify.P384_SHA512_ASN1])
        (by intros; simp [high.signature.ecdsa.PublicKey.verify, high.signature.ecdsa.PublicKey.impl.algorithm,
          high.signature.ecdsa.zeroable_get, high.signature.ecdsa.verify.P384_SHA512_ASN1])
        (sha512_hashSpec hsha) bytes)⟩

/-- P-521 with SHA-256. -/
theorem p521_ecdsa_sha256_verify_panic_free (h : Runs) (hheld : Held)
    (hsha : Sha256Blocks) (bytes : Slice U8) :
    VerifyPanicFree high.signature.ecdsa.verify.P521_SHA256_FIXED bytes ∧
    VerifyPanicFree high.signature.ecdsa.verify.P521_SHA256_ASN1 bytes :=
  ⟨.of_outcome P521.sec1Outcome_ok
      (P521.public_key_new_fixed h hheld (hinst := Sha256Sig) high.signature.ecdsa.verify.P521_SHA256_FIXED
        (by simp [high.signature.ecdsa.verify.P521_SHA256_FIXED])
        (by intros; simp [high.signature.ecdsa.PublicKey.verify, high.signature.ecdsa.PublicKey.impl.algorithm,
          high.signature.ecdsa.zeroable_get, high.signature.ecdsa.verify.P521_SHA256_FIXED])
        (sha256_hashSpec hsha) bytes),
    .of_outcome P521.sec1Outcome_ok
      (P521.public_key_new_asn1 h hheld (hinst := Sha256Sig) high.signature.ecdsa.verify.P521_SHA256_ASN1
        (by simp [high.signature.ecdsa.verify.P521_SHA256_ASN1])
        (by intros; simp [high.signature.ecdsa.PublicKey.verify, high.signature.ecdsa.PublicKey.impl.algorithm,
          high.signature.ecdsa.zeroable_get, high.signature.ecdsa.verify.P521_SHA256_ASN1])
        (sha256_hashSpec hsha) bytes)⟩

/-- P-521 with SHA-384. -/
theorem p521_ecdsa_sha384_verify_panic_free (h : Runs) (hheld : Held)
    (hsha : RunsSha512) (bytes : Slice U8) :
    VerifyPanicFree high.signature.ecdsa.verify.P521_SHA384_FIXED bytes ∧
    VerifyPanicFree high.signature.ecdsa.verify.P521_SHA384_ASN1 bytes :=
  ⟨.of_outcome P521.sec1Outcome_ok
      (P521.public_key_new_fixed h hheld (hinst := Sha384Sig) high.signature.ecdsa.verify.P521_SHA384_FIXED
        (by simp [high.signature.ecdsa.verify.P521_SHA384_FIXED])
        (by intros; simp [high.signature.ecdsa.PublicKey.verify, high.signature.ecdsa.PublicKey.impl.algorithm,
          high.signature.ecdsa.zeroable_get, high.signature.ecdsa.verify.P521_SHA384_FIXED])
        (sha384_hashSpec hsha) bytes),
    .of_outcome P521.sec1Outcome_ok
      (P521.public_key_new_asn1 h hheld (hinst := Sha384Sig) high.signature.ecdsa.verify.P521_SHA384_ASN1
        (by simp [high.signature.ecdsa.verify.P521_SHA384_ASN1])
        (by intros; simp [high.signature.ecdsa.PublicKey.verify, high.signature.ecdsa.PublicKey.impl.algorithm,
          high.signature.ecdsa.zeroable_get, high.signature.ecdsa.verify.P521_SHA384_ASN1])
        (sha384_hashSpec hsha) bytes)⟩

/-! ## Cross-digest SPKI parsing -/

private theorem spki_of_verify {alg : high.signature.ecdsa.VerificationAlgorithm}
    {der : Slice U8}
    (h : ∀ b, VerifyPanicFree alg b) :
    PanicFree (high.signature.ecdsa.PublicKey.from_spki alg der) :=
  from_spki_panic_free _ _ fun b => .of_spec (h b)

theorem p256_ecdsa_sha512_spki_panic_free (h : Runs) (hvg : RunsP256) (hheld : Held)
    (hsha : RunsSha512) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.PublicKey.from_spki high.signature.ecdsa.verify.P256_SHA384_FIXED der) ∧
    PanicFree (high.signature.ecdsa.PublicKey.from_spki high.signature.ecdsa.verify.P256_SHA384_ASN1 der) ∧
    PanicFree (high.signature.ecdsa.PublicKey.from_spki high.signature.ecdsa.verify.P256_SHA512_FIXED der) ∧
    PanicFree (high.signature.ecdsa.PublicKey.from_spki high.signature.ecdsa.verify.P256_SHA512_ASN1 der) :=
  ⟨spki_of_verify fun b => (p256_ecdsa_sha512_verify_panic_free h hvg hheld hsha b).1,
    spki_of_verify fun b => (p256_ecdsa_sha512_verify_panic_free h hvg hheld hsha b).2.1,
    spki_of_verify fun b => (p256_ecdsa_sha512_verify_panic_free h hvg hheld hsha b).2.2.1,
    spki_of_verify fun b => (p256_ecdsa_sha512_verify_panic_free h hvg hheld hsha b).2.2.2⟩

theorem p384_ecdsa_sha256_spki_panic_free (h : Runs) (hvg : RunsP384) (hheld : Held)
    (hsha : Sha256Blocks) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.PublicKey.from_spki high.signature.ecdsa.verify.P384_SHA256_FIXED der) ∧
    PanicFree (high.signature.ecdsa.PublicKey.from_spki high.signature.ecdsa.verify.P384_SHA256_ASN1 der) :=
  ⟨spki_of_verify fun b => (p384_ecdsa_sha256_verify_panic_free h hvg hheld hsha b).1,
    spki_of_verify fun b => (p384_ecdsa_sha256_verify_panic_free h hvg hheld hsha b).2⟩

theorem p384_ecdsa_sha512_spki_panic_free (h : Runs) (hvg : RunsP384) (hheld : Held)
    (hsha : RunsSha512) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.PublicKey.from_spki high.signature.ecdsa.verify.P384_SHA512_FIXED der) ∧
    PanicFree (high.signature.ecdsa.PublicKey.from_spki high.signature.ecdsa.verify.P384_SHA512_ASN1 der) :=
  ⟨spki_of_verify fun b => (p384_ecdsa_sha512_verify_panic_free h hvg hheld hsha b).1,
    spki_of_verify fun b => (p384_ecdsa_sha512_verify_panic_free h hvg hheld hsha b).2⟩

theorem p521_ecdsa_sha256_spki_panic_free (h : Runs) (hheld : Held)
    (hsha : Sha256Blocks) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.PublicKey.from_spki high.signature.ecdsa.verify.P521_SHA256_FIXED der) ∧
    PanicFree (high.signature.ecdsa.PublicKey.from_spki high.signature.ecdsa.verify.P521_SHA256_ASN1 der) :=
  ⟨spki_of_verify fun b => (p521_ecdsa_sha256_verify_panic_free h hheld hsha b).1,
    spki_of_verify fun b => (p521_ecdsa_sha256_verify_panic_free h hheld hsha b).2⟩

theorem p521_ecdsa_sha384_spki_panic_free (h : Runs) (hheld : Held)
    (hsha : RunsSha512) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.PublicKey.from_spki high.signature.ecdsa.verify.P521_SHA384_FIXED der) ∧
    PanicFree (high.signature.ecdsa.PublicKey.from_spki high.signature.ecdsa.verify.P521_SHA384_ASN1 der) :=
  ⟨spki_of_verify fun b => (p521_ecdsa_sha384_verify_panic_free h hheld hsha b).1,
    spki_of_verify fun b => (p521_ecdsa_sha384_verify_panic_free h hheld hsha b).2⟩

/-! ## EC private keys -/

theorem p256_from_scalar_panic_free /- armv7: {x25519 : high.agreement.X25519Agree} -/
    (h : Runs) (hvg : RunsP256) (b : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_scalar /- armv7: x25519 -/ high.agreement.ECDH_P256 b) :=
  .of_spec (p256_from_scalar h hvg b)

theorem p256_from_pkcs8_panic_free /- armv7: {x25519 : high.agreement.X25519Agree} -/
    (h : Runs) (hvg : RunsP256) (der : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_pkcs8 /- armv7: x25519 -/ high.agreement.ECDH_P256 der) :=
  .of_spec (p256_from_pkcs8 h hvg der)

theorem p256_from_sec1_panic_free /- armv7: {x25519 : high.agreement.X25519Agree} -/
    (h : Runs) (hvg : RunsP256) (der : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_sec1 /- armv7: x25519 -/ high.agreement.ECDH_P256 der) :=
  .of_spec (p256_from_sec1 h hvg der)

theorem p384_from_scalar_panic_free /- armv7: {x25519 : high.agreement.X25519Agree} -/
    (h : Runs) (hvg : RunsP384) (b : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_scalar /- armv7: x25519 -/ high.agreement.ECDH_P384 b) :=
  .of_spec (p384_from_scalar h hvg b)

theorem p384_from_pkcs8_panic_free /- armv7: {x25519 : high.agreement.X25519Agree} -/
    (h : Runs) (hvg : RunsP384) (der : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_pkcs8 /- armv7: x25519 -/ high.agreement.ECDH_P384 der) :=
  .of_spec (p384_from_pkcs8 h hvg der)

theorem p384_from_sec1_panic_free /- armv7: {x25519 : high.agreement.X25519Agree} -/
    (h : Runs) (hvg : RunsP384) (der : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_sec1 /- armv7: x25519 -/ high.agreement.ECDH_P384 der) :=
  .of_spec (p384_from_sec1 h hvg der)

theorem p521_from_scalar_panic_free /- armv7: {x25519 : high.agreement.X25519Agree} -/
    (h : Runs) (b : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_scalar /- armv7: x25519 -/ high.agreement.ECDH_P521 b) :=
  .of_spec (p521_from_scalar h b)

theorem p521_from_pkcs8_panic_free /- armv7: {x25519 : high.agreement.X25519Agree} -/
    (h : Runs) (der : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_pkcs8 /- armv7: x25519 -/ high.agreement.ECDH_P521 der) :=
  .of_spec (p521_from_pkcs8 h der)

theorem p521_from_sec1_panic_free /- armv7: {x25519 : high.agreement.X25519Agree} -/
    (h : Runs) (der : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_sec1 /- armv7: x25519 -/ high.agreement.ECDH_P521 der) :=
  .of_spec (p521_from_sec1 h der)

theorem p256_ecdsa_from_scalar_and_public_key_panic_free (h : Runs) (hvg : RunsP256) (hheld : Held)
    (sk pk : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_scalar_and_public_key
      high.signature.ecdsa.sign.P256_SHA256_FIXED sk pk) :=
  .of_spec (p256_ecdsa_from_scalar_and_public_key h hvg hheld sk pk)

theorem p256_ecdsa_from_pkcs8_panic_free (h : Runs) (hvg : RunsP256) (hheld : Held) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P256_SHA256_FIXED der) :=
  .of_spec (p256_ecdsa_from_pkcs8 h hvg hheld der)

theorem p256_ecdsa_from_sec1_panic_free (h : Runs) (hvg : RunsP256) (hheld : Held) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_sec1 high.signature.ecdsa.sign.P256_SHA256_FIXED der) :=
  .of_spec (p256_ecdsa_from_sec1 h hvg hheld der)

theorem p384_ecdsa_from_scalar_and_public_key_panic_free (h : Runs) (hvg : RunsP384) (hheld : Held)
    (sk pk : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_scalar_and_public_key
      high.signature.ecdsa.sign.P384_SHA384_FIXED sk pk) :=
  .of_spec (p384_ecdsa_from_scalar_and_public_key h hvg hheld sk pk)

theorem p384_ecdsa_from_pkcs8_panic_free (h : Runs) (hvg : RunsP384) (hheld : Held) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P384_SHA384_FIXED der) :=
  .of_spec (p384_ecdsa_from_pkcs8 h hvg hheld der)

theorem p384_ecdsa_from_sec1_panic_free (h : Runs) (hvg : RunsP384) (hheld : Held) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_sec1 high.signature.ecdsa.sign.P384_SHA384_FIXED der) :=
  .of_spec (p384_ecdsa_from_sec1 h hvg hheld der)

theorem p521_ecdsa_from_scalar_and_public_key_panic_free (h : Runs) (hheld : Held)
    (sk pk : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_scalar_and_public_key
      high.signature.ecdsa.sign.P521_SHA512_FIXED sk pk) :=
  .of_spec (p521_ecdsa_from_scalar_and_public_key h hheld sk pk)

theorem p521_ecdsa_from_pkcs8_panic_free (h : Runs) (hheld : Held) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P521_SHA512_FIXED der) :=
  .of_spec (p521_ecdsa_from_pkcs8 h hheld der)

theorem p521_ecdsa_from_sec1_panic_free (h : Runs) (hheld : Held) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_sec1 high.signature.ecdsa.sign.P521_SHA512_FIXED der) :=
  .of_spec (p521_ecdsa_from_sec1 h hheld der)

/-! ## ECDSA public keys and verification -/

/-- `PublicKey::new` for P-256 never panics, and neither does `verify` with
any key it returns. -/
theorem p256_ecdsa_verify_panic_free (h : Runs) (hvg : RunsP256) (hheld : Held)
    (hsha : Sha256Blocks) (bytes : Slice U8) :
    high.signature.ecdsa.PublicKey.new high.signature.ecdsa.verify.P256_SHA256_FIXED bytes ⦃ r =>
      ∀ pk, r = .Ok pk → ∀ msg sig : Slice U8, msg.length ≤ maxInput →
        PanicFree (high.signature.ecdsa.PublicKey.verify pk msg sig) ⦄ := by
  apply WP.spec_mono (p256_ecdsa_public_key_new h hvg hheld hsha bytes)
  rintro r hr pk rfl msg sig hm
  obtain ⟨_, hv⟩ := P256.sec1Outcome_ok hr
  exact .of_spec (hv msg sig hm)

theorem p256_ecdsa_verify_asn1_panic_free (h : Runs) (hvg : RunsP256) (hheld : Held)
    (hsha : Sha256Blocks) (bytes : Slice U8) :
    high.signature.ecdsa.PublicKey.new high.signature.ecdsa.verify.P256_SHA256_ASN1 bytes ⦃ r =>
      ∀ pk, r = .Ok pk → ∀ msg sig : Slice U8, msg.length ≤ maxInput →
        PanicFree (high.signature.ecdsa.PublicKey.verify pk msg sig) ⦄ := by
  apply WP.spec_mono (p256_ecdsa_public_key_new_asn1 h hvg hheld hsha bytes)
  rintro r hr pk rfl msg sig hm
  obtain ⟨_, hv⟩ := P256.sec1Outcome_ok hr
  exact .of_spec (hv msg sig hm)

theorem p384_ecdsa_verify_panic_free (h : Runs) (hvg : RunsP384) (hheld : Held)
    (hsha : RunsSha512) (bytes : Slice U8) :
    high.signature.ecdsa.PublicKey.new high.signature.ecdsa.verify.P384_SHA384_FIXED bytes ⦃ r =>
      ∀ pk, r = .Ok pk → ∀ msg sig : Slice U8, msg.length ≤ maxInput →
        PanicFree (high.signature.ecdsa.PublicKey.verify pk msg sig) ⦄ := by
  apply WP.spec_mono (p384_ecdsa_public_key_new h hvg hheld hsha bytes)
  rintro r hr pk rfl msg sig hm
  obtain ⟨_, hv⟩ := P384.sec1Outcome_ok hr
  exact .of_spec (hv msg sig hm)

theorem p384_ecdsa_verify_asn1_panic_free (h : Runs) (hvg : RunsP384) (hheld : Held)
    (hsha : RunsSha512) (bytes : Slice U8) :
    high.signature.ecdsa.PublicKey.new high.signature.ecdsa.verify.P384_SHA384_ASN1 bytes ⦃ r =>
      ∀ pk, r = .Ok pk → ∀ msg sig : Slice U8, msg.length ≤ maxInput →
        PanicFree (high.signature.ecdsa.PublicKey.verify pk msg sig) ⦄ := by
  apply WP.spec_mono (p384_ecdsa_public_key_new_asn1 h hvg hheld hsha bytes)
  rintro r hr pk rfl msg sig hm
  obtain ⟨_, hv⟩ := P384.sec1Outcome_ok hr
  exact .of_spec (hv msg sig hm)

theorem p521_ecdsa_verify_panic_free (h : Runs) (hheld : Held)
    (hsha : RunsSha512) (bytes : Slice U8) :
    high.signature.ecdsa.PublicKey.new high.signature.ecdsa.verify.P521_SHA512_FIXED bytes ⦃ r =>
      ∀ pk, r = .Ok pk → ∀ msg sig : Slice U8, msg.length ≤ maxInput →
        PanicFree (high.signature.ecdsa.PublicKey.verify pk msg sig) ⦄ := by
  apply WP.spec_mono (p521_ecdsa_public_key_new h hheld hsha bytes)
  rintro r hr pk rfl msg sig hm
  obtain ⟨_, hv⟩ := P521.sec1Outcome_ok hr
  exact .of_spec (hv msg sig hm)

theorem p521_ecdsa_verify_asn1_panic_free (h : Runs) (hheld : Held)
    (hsha : RunsSha512) (bytes : Slice U8) :
    high.signature.ecdsa.PublicKey.new high.signature.ecdsa.verify.P521_SHA512_ASN1 bytes ⦃ r =>
      ∀ pk, r = .Ok pk → ∀ msg sig : Slice U8, msg.length ≤ maxInput →
        PanicFree (high.signature.ecdsa.PublicKey.verify pk msg sig) ⦄ := by
  apply WP.spec_mono (p521_ecdsa_public_key_new_asn1 h hheld hsha bytes)
  rintro r hr pk rfl msg sig hm
  obtain ⟨_, hv⟩ := P521.sec1Outcome_ok hr
  exact .of_spec (hv msg sig hm)

/-! ## Key agreement -/

theorem p256_agree_panic_free /- armv7: {x25519 : high.agreement.X25519Agree} -/
    (h : Runs) (hvg : RunsP256) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.curve.P256 mid.p256.PrivateKey) (hk : key.«private» = .P256 k)
    (hd : wordsNat k.key.scalar.val < n256) (peer : Slice U8) :
    PanicFree (high.agreement.PrivateKey.agree /- armv7: x25519 -/ key peer) :=
  .of_spec (p256_agree h hvg key k hk hd peer)

theorem p384_agree_panic_free /- armv7: {x25519 : high.agreement.X25519Agree} -/
    (h : Runs) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.curve.P384 mid.p384.PrivateKey) (hk : key.«private» = .P384 k)
    (peer : Slice U8) /- armv7: (hs : wordsNat k.key.scalar.val < n384) -/ :
    PanicFree (high.agreement.PrivateKey.agree /- armv7: x25519 -/ key peer) :=
  .of_spec (p384_agree h key k hk peer /- armv7: hs -/)

theorem p521_agree_panic_free /- armv7: {x25519 : high.agreement.X25519Agree} -/
    (h : Runs) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.curve.P521 mid.p521.PrivateKey) (hk : key.«private» = .P521 k)
    (peer : Slice U8) :
    PanicFree (high.agreement.PrivateKey.agree /- armv7: x25519 -/ key peer) :=
  .of_spec (p521_agree h key k hk peer)

/-- Any P-256 signing descriptor's PKCS#8 loader is panic-free. -/
theorem p256_signing_pkcs8_panic_free
    (alg : high.signature.ecdsa.SigningAlgorithm) (hc : alg.verification.ecdsa.curve = .P256)
    (h : Runs) (hvg : RunsP256) (hheld : Held) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_pkcs8 alg der) := by
  apply PanicFree.of_spec
  simpa [high.signature.ecdsa.KeyPair.from_pkcs8] using
    (P256.load_from_pkcs8_spec h hvg hheld alg hc der)

/-- Any P-256 signing descriptor's SEC 1 loader is panic-free. -/
theorem p256_signing_sec1_panic_free
    (alg : high.signature.ecdsa.SigningAlgorithm) (hc : alg.verification.ecdsa.curve = .P256)
    (h : Runs) (hvg : RunsP256) (hheld : Held) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_sec1 alg der) := by
  apply PanicFree.of_spec
  simpa [high.signature.ecdsa.KeyPair.from_sec1] using
    (P256.load_from_sec1_spec h hvg hheld alg hc der)

/-- Any P-256 signing descriptor's scalar loader is panic-free. -/
theorem p256_signing_scalar_panic_free
    (alg : high.signature.ecdsa.SigningAlgorithm) (hc : alg.verification.ecdsa.curve = .P256)
    (h : Runs) (hvg : RunsP256) (hheld : Held) (sk pk : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_scalar_and_public_key alg sk pk) := by
  apply PanicFree.of_spec
  simpa [high.signature.ecdsa.KeyPair.from_scalar_and_public_key] using
    (P256.load_from_scalar_spec h hvg hheld alg hc sk pk)

/-- Any P-384 signing descriptor's PKCS#8 loader is panic-free. -/
theorem p384_signing_pkcs8_panic_free
    (alg : high.signature.ecdsa.SigningAlgorithm) (hc : alg.verification.ecdsa.curve = .P384)
    (h : Runs) (hvg : RunsP384) (hheld : Held) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_pkcs8 alg der) := by
  apply PanicFree.of_spec
  simpa [high.signature.ecdsa.KeyPair.from_pkcs8] using
    (P384.load_from_pkcs8_spec h hvg hheld alg hc der)

/-- Any P-384 signing descriptor's SEC 1 loader is panic-free. -/
theorem p384_signing_sec1_panic_free
    (alg : high.signature.ecdsa.SigningAlgorithm) (hc : alg.verification.ecdsa.curve = .P384)
    (h : Runs) (hvg : RunsP384) (hheld : Held) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_sec1 alg der) := by
  apply PanicFree.of_spec
  simpa [high.signature.ecdsa.KeyPair.from_sec1] using
    (P384.load_from_sec1_spec h hvg hheld alg hc der)

/-- Any P-384 signing descriptor's scalar loader is panic-free. -/
theorem p384_signing_scalar_panic_free
    (alg : high.signature.ecdsa.SigningAlgorithm) (hc : alg.verification.ecdsa.curve = .P384)
    (h : Runs) (hvg : RunsP384) (hheld : Held) (sk pk : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_scalar_and_public_key alg sk pk) := by
  apply PanicFree.of_spec
  simpa [high.signature.ecdsa.KeyPair.from_scalar_and_public_key] using
    (P384.load_from_scalar_spec h hvg hheld alg hc sk pk)

/-- Any P-521 signing descriptor's PKCS#8 loader is panic-free. -/
theorem p521_signing_pkcs8_panic_free
    (alg : high.signature.ecdsa.SigningAlgorithm) (hc : alg.verification.ecdsa.curve = .P521)
    (h : Runs) (hheld : Held) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_pkcs8 alg der) := by
  apply PanicFree.of_spec
  simpa [high.signature.ecdsa.KeyPair.from_pkcs8] using
    (P521.load_from_pkcs8_spec h hheld alg hc der)

/-- Any P-521 signing descriptor's SEC 1 loader is panic-free. -/
theorem p521_signing_sec1_panic_free
    (alg : high.signature.ecdsa.SigningAlgorithm) (hc : alg.verification.ecdsa.curve = .P521)
    (h : Runs) (hheld : Held) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_sec1 alg der) := by
  apply PanicFree.of_spec
  simpa [high.signature.ecdsa.KeyPair.from_sec1] using
    (P521.load_from_sec1_spec h hheld alg hc der)

/-- Any P-521 signing descriptor's scalar loader is panic-free. -/
theorem p521_signing_scalar_panic_free
    (alg : high.signature.ecdsa.SigningAlgorithm) (hc : alg.verification.ecdsa.curve = .P521)
    (h : Runs) (hheld : Held) (sk pk : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_scalar_and_public_key alg sk pk) := by
  apply PanicFree.of_spec
  simpa [high.signature.ecdsa.KeyPair.from_scalar_and_public_key] using
    (P521.load_from_scalar_spec h hheld alg hc sk pk)

/-- All eighteen signing descriptors have panic-free PKCS#8 loaders. -/
theorem ecdsa_signing_pkcs8_panic_free
    (h : Runs) (hvg256 : RunsP256) (hvg384 : RunsP384) (hheld : Held) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P256_SHA256_ASN1 der) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P256_SHA384_ASN1 der) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P256_SHA512_ASN1 der) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P256_SHA256_FIXED der) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P256_SHA384_FIXED der) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P256_SHA512_FIXED der) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P384_SHA256_ASN1 der) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P384_SHA384_ASN1 der) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P384_SHA512_ASN1 der) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P384_SHA256_FIXED der) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P384_SHA384_FIXED der) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P384_SHA512_FIXED der) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P521_SHA256_ASN1 der) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P521_SHA384_ASN1 der) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P521_SHA512_ASN1 der) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P521_SHA256_FIXED der) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P521_SHA384_FIXED der) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P521_SHA512_FIXED der) := by
  repeat' constructor
  all_goals first
  | exact p256_signing_pkcs8_panic_free _ (by simp [high.signature.ecdsa.sign.P256_SHA256_ASN1,
      high.signature.ecdsa.verify.P256_SHA256_ASN1,
      high.signature.ecdsa.sign.P256_SHA256_FIXED,
      high.signature.ecdsa.verify.P256_SHA256_FIXED,
      high.signature.ecdsa.sign.P256_SHA384_ASN1,
      high.signature.ecdsa.verify.P256_SHA384_ASN1,
      high.signature.ecdsa.sign.P256_SHA384_FIXED,
      high.signature.ecdsa.verify.P256_SHA384_FIXED,
      high.signature.ecdsa.sign.P256_SHA512_ASN1,
      high.signature.ecdsa.verify.P256_SHA512_ASN1,
      high.signature.ecdsa.sign.P256_SHA512_FIXED,
      high.signature.ecdsa.verify.P256_SHA512_FIXED]) h hvg256 hheld der
  | exact p384_signing_pkcs8_panic_free _ (by simp [high.signature.ecdsa.sign.P384_SHA256_ASN1,
      high.signature.ecdsa.verify.P384_SHA256_ASN1,
      high.signature.ecdsa.sign.P384_SHA256_FIXED,
      high.signature.ecdsa.verify.P384_SHA256_FIXED,
      high.signature.ecdsa.sign.P384_SHA384_ASN1,
      high.signature.ecdsa.verify.P384_SHA384_ASN1,
      high.signature.ecdsa.sign.P384_SHA384_FIXED,
      high.signature.ecdsa.verify.P384_SHA384_FIXED,
      high.signature.ecdsa.sign.P384_SHA512_ASN1,
      high.signature.ecdsa.verify.P384_SHA512_ASN1,
      high.signature.ecdsa.sign.P384_SHA512_FIXED,
      high.signature.ecdsa.verify.P384_SHA512_FIXED]) h hvg384 hheld der
  | exact p521_signing_pkcs8_panic_free _ (by simp [high.signature.ecdsa.sign.P521_SHA256_ASN1,
      high.signature.ecdsa.verify.P521_SHA256_ASN1,
      high.signature.ecdsa.sign.P521_SHA256_FIXED,
      high.signature.ecdsa.verify.P521_SHA256_FIXED,
      high.signature.ecdsa.sign.P521_SHA384_ASN1,
      high.signature.ecdsa.verify.P521_SHA384_ASN1,
      high.signature.ecdsa.sign.P521_SHA384_FIXED,
      high.signature.ecdsa.verify.P521_SHA384_FIXED,
      high.signature.ecdsa.sign.P521_SHA512_ASN1,
      high.signature.ecdsa.verify.P521_SHA512_ASN1,
      high.signature.ecdsa.sign.P521_SHA512_FIXED,
      high.signature.ecdsa.verify.P521_SHA512_FIXED]) h hheld der

/-- All eighteen signing descriptors have panic-free sec1 loaders. -/
theorem ecdsa_signing_sec1_panic_free
    (h : Runs) (hvg256 : RunsP256) (hvg384 : RunsP384) (hheld : Held) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_sec1 high.signature.ecdsa.sign.P256_SHA256_ASN1 der) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_sec1 high.signature.ecdsa.sign.P256_SHA384_ASN1 der) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_sec1 high.signature.ecdsa.sign.P256_SHA512_ASN1 der) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_sec1 high.signature.ecdsa.sign.P256_SHA256_FIXED der) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_sec1 high.signature.ecdsa.sign.P256_SHA384_FIXED der) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_sec1 high.signature.ecdsa.sign.P256_SHA512_FIXED der) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_sec1 high.signature.ecdsa.sign.P384_SHA256_ASN1 der) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_sec1 high.signature.ecdsa.sign.P384_SHA384_ASN1 der) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_sec1 high.signature.ecdsa.sign.P384_SHA512_ASN1 der) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_sec1 high.signature.ecdsa.sign.P384_SHA256_FIXED der) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_sec1 high.signature.ecdsa.sign.P384_SHA384_FIXED der) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_sec1 high.signature.ecdsa.sign.P384_SHA512_FIXED der) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_sec1 high.signature.ecdsa.sign.P521_SHA256_ASN1 der) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_sec1 high.signature.ecdsa.sign.P521_SHA384_ASN1 der) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_sec1 high.signature.ecdsa.sign.P521_SHA512_ASN1 der) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_sec1 high.signature.ecdsa.sign.P521_SHA256_FIXED der) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_sec1 high.signature.ecdsa.sign.P521_SHA384_FIXED der) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_sec1 high.signature.ecdsa.sign.P521_SHA512_FIXED der) := by
  repeat' constructor
  all_goals first
  | exact p256_signing_sec1_panic_free _ (by simp [high.signature.ecdsa.sign.P256_SHA256_ASN1,
      high.signature.ecdsa.verify.P256_SHA256_ASN1,
      high.signature.ecdsa.sign.P256_SHA256_FIXED,
      high.signature.ecdsa.verify.P256_SHA256_FIXED,
      high.signature.ecdsa.sign.P256_SHA384_ASN1,
      high.signature.ecdsa.verify.P256_SHA384_ASN1,
      high.signature.ecdsa.sign.P256_SHA384_FIXED,
      high.signature.ecdsa.verify.P256_SHA384_FIXED,
      high.signature.ecdsa.sign.P256_SHA512_ASN1,
      high.signature.ecdsa.verify.P256_SHA512_ASN1,
      high.signature.ecdsa.sign.P256_SHA512_FIXED,
      high.signature.ecdsa.verify.P256_SHA512_FIXED]) h hvg256 hheld der
  | exact p384_signing_sec1_panic_free _ (by simp [high.signature.ecdsa.sign.P384_SHA256_ASN1,
      high.signature.ecdsa.verify.P384_SHA256_ASN1,
      high.signature.ecdsa.sign.P384_SHA256_FIXED,
      high.signature.ecdsa.verify.P384_SHA256_FIXED,
      high.signature.ecdsa.sign.P384_SHA384_ASN1,
      high.signature.ecdsa.verify.P384_SHA384_ASN1,
      high.signature.ecdsa.sign.P384_SHA384_FIXED,
      high.signature.ecdsa.verify.P384_SHA384_FIXED,
      high.signature.ecdsa.sign.P384_SHA512_ASN1,
      high.signature.ecdsa.verify.P384_SHA512_ASN1,
      high.signature.ecdsa.sign.P384_SHA512_FIXED,
      high.signature.ecdsa.verify.P384_SHA512_FIXED]) h hvg384 hheld der
  | exact p521_signing_sec1_panic_free _ (by simp [high.signature.ecdsa.sign.P521_SHA256_ASN1,
      high.signature.ecdsa.verify.P521_SHA256_ASN1,
      high.signature.ecdsa.sign.P521_SHA256_FIXED,
      high.signature.ecdsa.verify.P521_SHA256_FIXED,
      high.signature.ecdsa.sign.P521_SHA384_ASN1,
      high.signature.ecdsa.verify.P521_SHA384_ASN1,
      high.signature.ecdsa.sign.P521_SHA384_FIXED,
      high.signature.ecdsa.verify.P521_SHA384_FIXED,
      high.signature.ecdsa.sign.P521_SHA512_ASN1,
      high.signature.ecdsa.verify.P521_SHA512_ASN1,
      high.signature.ecdsa.sign.P521_SHA512_FIXED,
      high.signature.ecdsa.verify.P521_SHA512_FIXED]) h hheld der

/-- All eighteen signing descriptors have panic-free scalar loaders. -/
theorem ecdsa_signing_scalar_panic_free
    (h : Runs) (hvg256 : RunsP256) (hvg384 : RunsP384) (hheld : Held) (sk pk : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_scalar_and_public_key high.signature.ecdsa.sign.P256_SHA256_ASN1 sk pk) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_scalar_and_public_key high.signature.ecdsa.sign.P256_SHA384_ASN1 sk pk) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_scalar_and_public_key high.signature.ecdsa.sign.P256_SHA512_ASN1 sk pk) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_scalar_and_public_key high.signature.ecdsa.sign.P256_SHA256_FIXED sk pk) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_scalar_and_public_key high.signature.ecdsa.sign.P256_SHA384_FIXED sk pk) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_scalar_and_public_key high.signature.ecdsa.sign.P256_SHA512_FIXED sk pk) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_scalar_and_public_key high.signature.ecdsa.sign.P384_SHA256_ASN1 sk pk) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_scalar_and_public_key high.signature.ecdsa.sign.P384_SHA384_ASN1 sk pk) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_scalar_and_public_key high.signature.ecdsa.sign.P384_SHA512_ASN1 sk pk) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_scalar_and_public_key high.signature.ecdsa.sign.P384_SHA256_FIXED sk pk) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_scalar_and_public_key high.signature.ecdsa.sign.P384_SHA384_FIXED sk pk) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_scalar_and_public_key high.signature.ecdsa.sign.P384_SHA512_FIXED sk pk) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_scalar_and_public_key high.signature.ecdsa.sign.P521_SHA256_ASN1 sk pk) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_scalar_and_public_key high.signature.ecdsa.sign.P521_SHA384_ASN1 sk pk) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_scalar_and_public_key high.signature.ecdsa.sign.P521_SHA512_ASN1 sk pk) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_scalar_and_public_key high.signature.ecdsa.sign.P521_SHA256_FIXED sk pk) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_scalar_and_public_key high.signature.ecdsa.sign.P521_SHA384_FIXED sk pk) ∧
    PanicFree (high.signature.ecdsa.KeyPair.from_scalar_and_public_key high.signature.ecdsa.sign.P521_SHA512_FIXED sk pk) := by
  repeat' constructor
  all_goals first
  | exact p256_signing_scalar_panic_free _ (by simp [high.signature.ecdsa.sign.P256_SHA256_ASN1,
      high.signature.ecdsa.verify.P256_SHA256_ASN1,
      high.signature.ecdsa.sign.P256_SHA256_FIXED,
      high.signature.ecdsa.verify.P256_SHA256_FIXED,
      high.signature.ecdsa.sign.P256_SHA384_ASN1,
      high.signature.ecdsa.verify.P256_SHA384_ASN1,
      high.signature.ecdsa.sign.P256_SHA384_FIXED,
      high.signature.ecdsa.verify.P256_SHA384_FIXED,
      high.signature.ecdsa.sign.P256_SHA512_ASN1,
      high.signature.ecdsa.verify.P256_SHA512_ASN1,
      high.signature.ecdsa.sign.P256_SHA512_FIXED,
      high.signature.ecdsa.verify.P256_SHA512_FIXED]) h hvg256 hheld sk pk
  | exact p384_signing_scalar_panic_free _ (by simp [high.signature.ecdsa.sign.P384_SHA256_ASN1,
      high.signature.ecdsa.verify.P384_SHA256_ASN1,
      high.signature.ecdsa.sign.P384_SHA256_FIXED,
      high.signature.ecdsa.verify.P384_SHA256_FIXED,
      high.signature.ecdsa.sign.P384_SHA384_ASN1,
      high.signature.ecdsa.verify.P384_SHA384_ASN1,
      high.signature.ecdsa.sign.P384_SHA384_FIXED,
      high.signature.ecdsa.verify.P384_SHA384_FIXED,
      high.signature.ecdsa.sign.P384_SHA512_ASN1,
      high.signature.ecdsa.verify.P384_SHA512_ASN1,
      high.signature.ecdsa.sign.P384_SHA512_FIXED,
      high.signature.ecdsa.verify.P384_SHA512_FIXED]) h hvg384 hheld sk pk
  | exact p521_signing_scalar_panic_free _ (by simp [high.signature.ecdsa.sign.P521_SHA256_ASN1,
      high.signature.ecdsa.verify.P521_SHA256_ASN1,
      high.signature.ecdsa.sign.P521_SHA256_FIXED,
      high.signature.ecdsa.verify.P521_SHA256_FIXED,
      high.signature.ecdsa.sign.P521_SHA384_ASN1,
      high.signature.ecdsa.verify.P521_SHA384_ASN1,
      high.signature.ecdsa.sign.P521_SHA384_FIXED,
      high.signature.ecdsa.verify.P521_SHA384_FIXED,
      high.signature.ecdsa.sign.P521_SHA512_ASN1,
      high.signature.ecdsa.verify.P521_SHA512_ASN1,
      high.signature.ecdsa.sign.P521_SHA512_FIXED,
      high.signature.ecdsa.verify.P521_SHA512_FIXED]) h hheld sk pk
