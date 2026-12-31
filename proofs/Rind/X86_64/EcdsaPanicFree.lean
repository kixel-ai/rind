module
public import Rind.X86_64.P256AgreementKeyLoad
public import Rind.X86_64.P384AgreementKeyLoad
public import Rind.X86_64.P521AgreementKeyLoad
public import Rind.X86_64.P521Signature
public import Rind.PanicFree
public import Rind.X86_64.AgreementPublicKey
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.nist rind.x86_64.curves

/-!
# NIST key loading, agreement and ECDSA verification never panic

`VerifyPanicFree` follows from each curve's `public_key_new_fixed` and
`public_key_new_asn1` for cross-digest verification. SPKI decoding feeds
the extracted bytes to the same point parser. `admin/prove` writes the
aarch64 copy.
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
      (P256.public_key_new_fixed h hvg hheld (hinst := Sha384Sig) (sha384_hashSpec hsha) (by decide) bytes),
    .of_outcome P256.sec1Outcome_ok
      (P256.public_key_new_asn1 h hvg hheld (hinst := Sha384Sig) (sha384_hashSpec hsha) (by decide) bytes),
    .of_outcome P256.sec1Outcome_ok
      (P256.public_key_new_fixed h hvg hheld (hinst := Sha512Sig) (sha512_hashSpec hsha) (by decide) bytes),
    .of_outcome P256.sec1Outcome_ok
      (P256.public_key_new_asn1 h hvg hheld (hinst := Sha512Sig) (sha512_hashSpec hsha) (by decide) bytes)⟩

/-- P-384 with SHA-256. -/
theorem p384_ecdsa_sha256_verify_panic_free (h : Runs) (hvg384 : RunsP384) (hheld : Held)
    (hsha : Sha256Blocks) (bytes : Slice U8) :
    VerifyPanicFree high.signature.ecdsa.verify.P384_SHA256_FIXED bytes ∧
    VerifyPanicFree high.signature.ecdsa.verify.P384_SHA256_ASN1 bytes :=
  ⟨.of_outcome P384.sec1Outcome_ok
      (P384.public_key_new_fixed h hvg384 hheld (hinst := Sha256Sig) (sha256_hashSpec hsha) bytes),
    .of_outcome P384.sec1Outcome_ok
      (P384.public_key_new_asn1 h hvg384 hheld (hinst := Sha256Sig) (sha256_hashSpec hsha) bytes)⟩

/-- P-384 with SHA-512. -/
theorem p384_ecdsa_sha512_verify_panic_free (h : Runs) (hvg384 : RunsP384) (hheld : Held)
    (hsha : RunsSha512) (bytes : Slice U8) :
    VerifyPanicFree high.signature.ecdsa.verify.P384_SHA512_FIXED bytes ∧
    VerifyPanicFree high.signature.ecdsa.verify.P384_SHA512_ASN1 bytes :=
  ⟨.of_outcome P384.sec1Outcome_ok
      (P384.public_key_new_fixed h hvg384 hheld (hinst := Sha512Sig) (sha512_hashSpec hsha) bytes),
    .of_outcome P384.sec1Outcome_ok
      (P384.public_key_new_asn1 h hvg384 hheld (hinst := Sha512Sig) (sha512_hashSpec hsha) bytes)⟩

/-- P-521 with SHA-256. -/
theorem p521_ecdsa_sha256_verify_panic_free (h : Runs) (hheld : Held)
    (hsha : Sha256Blocks) (bytes : Slice U8) :
    VerifyPanicFree high.signature.ecdsa.verify.P521_SHA256_FIXED bytes ∧
    VerifyPanicFree high.signature.ecdsa.verify.P521_SHA256_ASN1 bytes :=
  ⟨.of_outcome P521.sec1Outcome_ok
      (P521.public_key_new_fixed h hheld (hinst := Sha256Sig) (sha256_hashSpec hsha) bytes),
    .of_outcome P521.sec1Outcome_ok
      (P521.public_key_new_asn1 h hheld (hinst := Sha256Sig) (sha256_hashSpec hsha) bytes)⟩

/-- P-521 with SHA-384. -/
theorem p521_ecdsa_sha384_verify_panic_free (h : Runs) (hheld : Held)
    (hsha : RunsSha512) (bytes : Slice U8) :
    VerifyPanicFree high.signature.ecdsa.verify.P521_SHA384_FIXED bytes ∧
    VerifyPanicFree high.signature.ecdsa.verify.P521_SHA384_ASN1 bytes :=
  ⟨.of_outcome P521.sec1Outcome_ok
      (P521.public_key_new_fixed h hheld (hinst := Sha384Sig) (sha384_hashSpec hsha) bytes),
    .of_outcome P521.sec1Outcome_ok
      (P521.public_key_new_asn1 h hheld (hinst := Sha384Sig) (sha384_hashSpec hsha) bytes)⟩

/-! ## Cross-digest SPKI parsing -/

private theorem spki_of_verify {alg : high.signature.ecdsa.VerificationAlgorithm}
    {curve : rind.der.high.asn1.ObjectId} {der : Slice U8}
    (h : ∀ b, VerifyPanicFree alg b) :
    PanicFree (high.signature.ecdsa.PublicKey.from_spki curve alg der) :=
  spkiThen_safe _ _ _ _ fun b => .of_spec (h b)

theorem p256_ecdsa_sha512_spki_panic_free (h : Runs) (hvg : RunsP256) (hheld : Held)
    (hsha : RunsSha512) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.PublicKey.from_spki rind.der.prime256v1Oid
      high.signature.ecdsa.verify.P256_SHA384_FIXED der) ∧
    PanicFree (high.signature.ecdsa.PublicKey.from_spki rind.der.prime256v1Oid
      high.signature.ecdsa.verify.P256_SHA384_ASN1 der) ∧
    PanicFree (high.signature.ecdsa.PublicKey.from_spki rind.der.prime256v1Oid
      high.signature.ecdsa.verify.P256_SHA512_FIXED der) ∧
    PanicFree (high.signature.ecdsa.PublicKey.from_spki rind.der.prime256v1Oid
      high.signature.ecdsa.verify.P256_SHA512_ASN1 der) :=
  ⟨spki_of_verify fun b => (p256_ecdsa_sha512_verify_panic_free h hvg hheld hsha b).1,
    spki_of_verify fun b => (p256_ecdsa_sha512_verify_panic_free h hvg hheld hsha b).2.1,
    spki_of_verify fun b => (p256_ecdsa_sha512_verify_panic_free h hvg hheld hsha b).2.2.1,
    spki_of_verify fun b => (p256_ecdsa_sha512_verify_panic_free h hvg hheld hsha b).2.2.2⟩

theorem p384_ecdsa_sha256_spki_panic_free (h : Runs) (hvg384 : RunsP384) (hheld : Held)
    (hsha : Sha256Blocks) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.PublicKey.from_spki rind.der.secp384r1Oid
      high.signature.ecdsa.verify.P384_SHA256_FIXED der) ∧
    PanicFree (high.signature.ecdsa.PublicKey.from_spki rind.der.secp384r1Oid
      high.signature.ecdsa.verify.P384_SHA256_ASN1 der) :=
  ⟨spki_of_verify fun b => (p384_ecdsa_sha256_verify_panic_free h hvg384 hheld hsha b).1,
    spki_of_verify fun b => (p384_ecdsa_sha256_verify_panic_free h hvg384 hheld hsha b).2⟩

theorem p384_ecdsa_sha512_spki_panic_free (h : Runs) (hvg384 : RunsP384) (hheld : Held)
    (hsha : RunsSha512) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.PublicKey.from_spki rind.der.secp384r1Oid
      high.signature.ecdsa.verify.P384_SHA512_FIXED der) ∧
    PanicFree (high.signature.ecdsa.PublicKey.from_spki rind.der.secp384r1Oid
      high.signature.ecdsa.verify.P384_SHA512_ASN1 der) :=
  ⟨spki_of_verify fun b => (p384_ecdsa_sha512_verify_panic_free h hvg384 hheld hsha b).1,
    spki_of_verify fun b => (p384_ecdsa_sha512_verify_panic_free h hvg384 hheld hsha b).2⟩

theorem p521_ecdsa_sha256_spki_panic_free (h : Runs) (hheld : Held)
    (hsha : Sha256Blocks) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.PublicKey.from_spki rind.der.secp521r1Oid
      high.signature.ecdsa.verify.P521_SHA256_FIXED der) ∧
    PanicFree (high.signature.ecdsa.PublicKey.from_spki rind.der.secp521r1Oid
      high.signature.ecdsa.verify.P521_SHA256_ASN1 der) :=
  ⟨spki_of_verify fun b => (p521_ecdsa_sha256_verify_panic_free h hheld hsha b).1,
    spki_of_verify fun b => (p521_ecdsa_sha256_verify_panic_free h hheld hsha b).2⟩

theorem p521_ecdsa_sha384_spki_panic_free (h : Runs) (hheld : Held)
    (hsha : RunsSha512) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.PublicKey.from_spki rind.der.secp521r1Oid
      high.signature.ecdsa.verify.P521_SHA384_FIXED der) ∧
    PanicFree (high.signature.ecdsa.PublicKey.from_spki rind.der.secp521r1Oid
      high.signature.ecdsa.verify.P521_SHA384_ASN1 der) :=
  ⟨spki_of_verify fun b => (p521_ecdsa_sha384_verify_panic_free h hheld hsha b).1,
    spki_of_verify fun b => (p521_ecdsa_sha384_verify_panic_free h hheld hsha b).2⟩

/-! ## EC private keys -/

theorem p256_from_scalar_panic_free
    (h : Runs) (hvg : RunsP256) (b : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_scalar p256Algorithm b) :=
  .of_spec (p256_from_scalar h hvg b)

theorem p256_from_pkcs8_panic_free
    (h : Runs) (hvg : RunsP256) (der : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_pkcs8 p256Algorithm der) :=
  .of_spec (p256_from_pkcs8 h hvg der)

theorem p256_from_sec1_panic_free
    (h : Runs) (hvg : RunsP256) (der : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_sec1 p256NistCurve der) :=
  .of_spec (p256_from_sec1 h hvg der)

theorem p384_from_scalar_panic_free
    (h : Runs) (hvg384 : RunsP384) (b : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_scalar p384Algorithm b) :=
  .of_spec (p384_from_scalar h hvg384 b)

theorem p384_from_pkcs8_panic_free
    (h : Runs) (hvg384 : RunsP384) (der : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_pkcs8 p384Algorithm der) :=
  .of_spec (p384_from_pkcs8 h hvg384 der)

theorem p384_from_sec1_panic_free
    (h : Runs) (hvg384 : RunsP384) (der : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_sec1 p384NistCurve der) :=
  .of_spec (p384_from_sec1 h hvg384 der)

theorem p521_from_scalar_panic_free
    (h : Runs) (b : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_scalar p521Algorithm b) :=
  .of_spec (p521_from_scalar h b)

theorem p521_from_pkcs8_panic_free
    (h : Runs) (der : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_pkcs8 p521Algorithm der) :=
  .of_spec (p521_from_pkcs8 h der)

theorem p521_from_sec1_panic_free
    (h : Runs) (der : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_sec1 p521NistCurve der) :=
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

theorem p384_ecdsa_from_scalar_and_public_key_panic_free (h : Runs) (hvg384 : RunsP384) (hheld : Held)
    (sk pk : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_scalar_and_public_key
      high.signature.ecdsa.sign.P384_SHA384_FIXED sk pk) :=
  .of_spec (p384_ecdsa_from_scalar_and_public_key h hvg384 hheld sk pk)

theorem p384_ecdsa_from_pkcs8_panic_free (h : Runs) (hvg384 : RunsP384) (hheld : Held) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P384_SHA384_FIXED der) :=
  .of_spec (p384_ecdsa_from_pkcs8 h hvg384 hheld der)

theorem p384_ecdsa_from_sec1_panic_free (h : Runs) (hvg384 : RunsP384) (hheld : Held) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_sec1 high.signature.ecdsa.sign.P384_SHA384_FIXED der) :=
  .of_spec (p384_ecdsa_from_sec1 h hvg384 hheld der)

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

theorem p384_ecdsa_verify_panic_free (h : Runs) (hvg384 : RunsP384) (hheld : Held)
    (hsha : RunsSha512) (bytes : Slice U8) :
    high.signature.ecdsa.PublicKey.new high.signature.ecdsa.verify.P384_SHA384_FIXED bytes ⦃ r =>
      ∀ pk, r = .Ok pk → ∀ msg sig : Slice U8, msg.length ≤ maxInput →
        PanicFree (high.signature.ecdsa.PublicKey.verify pk msg sig) ⦄ := by
  apply WP.spec_mono (p384_ecdsa_public_key_new h hvg384 hheld hsha bytes)
  rintro r hr pk rfl msg sig hm
  obtain ⟨_, hv⟩ := P384.sec1Outcome_ok hr
  exact .of_spec (hv msg sig hm)

theorem p384_ecdsa_verify_asn1_panic_free (h : Runs) (hvg384 : RunsP384) (hheld : Held)
    (hsha : RunsSha512) (bytes : Slice U8) :
    high.signature.ecdsa.PublicKey.new high.signature.ecdsa.verify.P384_SHA384_ASN1 bytes ⦃ r =>
      ∀ pk, r = .Ok pk → ∀ msg sig : Slice U8, msg.length ≤ maxInput →
        PanicFree (high.signature.ecdsa.PublicKey.verify pk msg sig) ⦄ := by
  apply WP.spec_mono (p384_ecdsa_public_key_new_asn1 h hvg384 hheld hsha bytes)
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

/-! ## Key agreement

`PublicKey::new` takes the hostile bytes, and `agree` what it parsed. -/

theorem p256_public_key_new_panic_free (h : Runs) (hheld : Held) (bytes : Slice U8) :
    PanicFree (high.agreement.PublicKey.new p256Algorithm bytes) :=
  .of_spec (p256_public_key_new h hheld bytes)

theorem p256_agree_panic_free (h : Runs) (key : P256PrivateKey) (hd : wordsNat key.«private».scalar.val < n256)
    (peer : P256PublicKey) (P : nist.Point) (hpeer : p256Peer P peer) :
    PanicFree (high.agreement.PrivateKey.agree p256Algorithm key peer) :=
  .of_spec (p256_agree h key hd peer P hpeer)

theorem p384_public_key_new_panic_free (h : Runs) (bytes : Slice U8) :
    PanicFree (high.agreement.PublicKey.new p384Algorithm bytes) :=
  .of_spec (p384_public_key_new h bytes)

theorem p384_agree_panic_free (h : Runs) (key : P384PrivateKey)
    (peer : P384PublicKey) (P : nist.Point) (hpeer : p384Peer P peer) :
    PanicFree (high.agreement.PrivateKey.agree p384Algorithm key peer) :=
  .of_spec (p384_agree h key peer P hpeer)

theorem p521_public_key_new_panic_free (h : Runs) (bytes : Slice U8) :
    PanicFree (high.agreement.PublicKey.new p521Algorithm bytes) :=
  .of_spec (p521_public_key_new h bytes)

theorem p521_agree_panic_free (h : Runs) (key : P521PrivateKey)
    (peer : P521PublicKey) (P : nist.Point) (hpeer : p521Peer P peer) :
    PanicFree (high.agreement.PrivateKey.agree p521Algorithm key peer) :=
  .of_spec (p521_agree h key peer P hpeer)

/-- Any modeled P-256 signing descriptor's PKCS#8 loader is panic-free. -/
theorem p256_signing_pkcs8_panic_free
    (wrapSigning : P256SigningKey → high.signature.ecdsa.EcdsaKey)
    (wrapVerifying : P256VerifyingKey → high.signature.ecdsa.Key)
    (h : Runs) (hvg : RunsP256) (hheld : Held) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_pkcs8
      ⟨high.signature.ecdsa.KeyPair.load P256C wrapSigning wrapVerifying⟩ der) := by
  apply PanicFree.of_spec
  simpa [high.signature.ecdsa.KeyPair.from_pkcs8] using
    (P256.load_from_pkcs8_spec h hvg hheld wrapSigning wrapVerifying der)

/-- Any modeled P-256 signing descriptor's SEC 1 loader is panic-free. -/
theorem p256_signing_sec1_panic_free
    (wrapSigning : P256SigningKey → high.signature.ecdsa.EcdsaKey)
    (wrapVerifying : P256VerifyingKey → high.signature.ecdsa.Key)
    (h : Runs) (hvg : RunsP256) (hheld : Held) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_sec1
      ⟨high.signature.ecdsa.KeyPair.load P256C wrapSigning wrapVerifying⟩ der) := by
  apply PanicFree.of_spec
  simpa [high.signature.ecdsa.KeyPair.from_sec1] using
    (P256.load_from_sec1_spec h hvg hheld wrapSigning wrapVerifying der)

/-- Any modeled P-256 signing descriptor's scalar loader is panic-free. -/
theorem p256_signing_scalar_panic_free
    (wrapSigning : P256SigningKey → high.signature.ecdsa.EcdsaKey)
    (wrapVerifying : P256VerifyingKey → high.signature.ecdsa.Key)
    (h : Runs) (hvg : RunsP256) (hheld : Held) (sk pk : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_scalar_and_public_key
      ⟨high.signature.ecdsa.KeyPair.load P256C wrapSigning wrapVerifying⟩ sk pk) := by
  apply PanicFree.of_spec
  simpa [high.signature.ecdsa.KeyPair.from_scalar_and_public_key] using
    (P256.load_from_scalar_spec h hvg hheld wrapSigning wrapVerifying sk pk)

/-- Any modeled P-384 signing descriptor's PKCS#8 loader is panic-free. -/
theorem p384_signing_pkcs8_panic_free
    (wrapSigning : P384SigningKey → high.signature.ecdsa.EcdsaKey)
    (wrapVerifying : P384VerifyingKey → high.signature.ecdsa.Key)
    (h : Runs) (hvg384 : RunsP384) (hheld : Held) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_pkcs8
      ⟨high.signature.ecdsa.KeyPair.load P384C wrapSigning wrapVerifying⟩ der) := by
  apply PanicFree.of_spec
  simpa [high.signature.ecdsa.KeyPair.from_pkcs8] using
    (P384.load_from_pkcs8_spec h hvg384 hheld wrapSigning wrapVerifying der)

/-- Any modeled P-384 signing descriptor's SEC 1 loader is panic-free. -/
theorem p384_signing_sec1_panic_free
    (wrapSigning : P384SigningKey → high.signature.ecdsa.EcdsaKey)
    (wrapVerifying : P384VerifyingKey → high.signature.ecdsa.Key)
    (h : Runs) (hvg384 : RunsP384) (hheld : Held) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_sec1
      ⟨high.signature.ecdsa.KeyPair.load P384C wrapSigning wrapVerifying⟩ der) := by
  apply PanicFree.of_spec
  simpa [high.signature.ecdsa.KeyPair.from_sec1] using
    (P384.load_from_sec1_spec h hvg384 hheld wrapSigning wrapVerifying der)

/-- Any modeled P-384 signing descriptor's scalar loader is panic-free. -/
theorem p384_signing_scalar_panic_free
    (wrapSigning : P384SigningKey → high.signature.ecdsa.EcdsaKey)
    (wrapVerifying : P384VerifyingKey → high.signature.ecdsa.Key)
    (h : Runs) (hvg384 : RunsP384) (hheld : Held) (sk pk : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_scalar_and_public_key
      ⟨high.signature.ecdsa.KeyPair.load P384C wrapSigning wrapVerifying⟩ sk pk) := by
  apply PanicFree.of_spec
  simpa [high.signature.ecdsa.KeyPair.from_scalar_and_public_key] using
    (P384.load_from_scalar_spec h hvg384 hheld wrapSigning wrapVerifying sk pk)

/-- Any modeled P-521 signing descriptor's PKCS#8 loader is panic-free. -/
theorem p521_signing_pkcs8_panic_free
    (wrapSigning : P521SigningKey → high.signature.ecdsa.EcdsaKey)
    (wrapVerifying : P521VerifyingKey → high.signature.ecdsa.Key)
    (h : Runs) (hheld : Held) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_pkcs8
      ⟨high.signature.ecdsa.KeyPair.load P521C wrapSigning wrapVerifying⟩ der) := by
  apply PanicFree.of_spec
  simpa [high.signature.ecdsa.KeyPair.from_pkcs8] using
    (P521.load_from_pkcs8_spec h hheld wrapSigning wrapVerifying der)

/-- Any modeled P-521 signing descriptor's SEC 1 loader is panic-free. -/
theorem p521_signing_sec1_panic_free
    (wrapSigning : P521SigningKey → high.signature.ecdsa.EcdsaKey)
    (wrapVerifying : P521VerifyingKey → high.signature.ecdsa.Key)
    (h : Runs) (hheld : Held) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_sec1
      ⟨high.signature.ecdsa.KeyPair.load P521C wrapSigning wrapVerifying⟩ der) := by
  apply PanicFree.of_spec
  simpa [high.signature.ecdsa.KeyPair.from_sec1] using
    (P521.load_from_sec1_spec h hheld wrapSigning wrapVerifying der)

/-- Any modeled P-521 signing descriptor's scalar loader is panic-free. -/
theorem p521_signing_scalar_panic_free
    (wrapSigning : P521SigningKey → high.signature.ecdsa.EcdsaKey)
    (wrapVerifying : P521VerifyingKey → high.signature.ecdsa.Key)
    (h : Runs) (hheld : Held) (sk pk : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_scalar_and_public_key
      ⟨high.signature.ecdsa.KeyPair.load P521C wrapSigning wrapVerifying⟩ sk pk) := by
  apply PanicFree.of_spec
  simpa [high.signature.ecdsa.KeyPair.from_scalar_and_public_key] using
    (P521.load_from_scalar_spec h hheld wrapSigning wrapVerifying sk pk)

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
  | exact p256_signing_pkcs8_panic_free _ _ h hvg256 hheld der
  | exact p384_signing_pkcs8_panic_free _ _ h hvg384 hheld der
  | exact p521_signing_pkcs8_panic_free _ _ h hheld der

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
  | exact p256_signing_sec1_panic_free _ _ h hvg256 hheld der
  | exact p384_signing_sec1_panic_free _ _ h hvg384 hheld der
  | exact p521_signing_sec1_panic_free _ _ h hheld der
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
  | exact p256_signing_scalar_panic_free _ _ h hvg256 hheld sk pk
  | exact p384_signing_scalar_panic_free _ _ h hvg384 hheld sk pk
  | exact p521_signing_scalar_panic_free _ _ h hheld sk pk
