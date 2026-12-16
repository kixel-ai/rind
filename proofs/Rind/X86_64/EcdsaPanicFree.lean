module
public import Rind.PanicFree
public import Rind.X86_64.EcdsaPublicKey
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.nist

/-!
# ECDSA verification never panics with another curve's hash

`VerifyPanicFree` for each verification static that pairs a curve with a hash
other than its own, from each curve's `public_key_new_fixed` and
`public_key_new_asn1`, under their hypotheses. `PanicFree.lean` states the
matched pairs. `admin/prove` writes the aarch64 and armv7 proofs from this
file by renaming the target; armv7's has no verified-garbage hypothesis, and
bounds a message by its 32-bit length too.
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
theorem p384_ecdsa_sha256_verify_panic_free (h : Runs) (hvg : RunsP384) (hheld : Held)
    (hsha : Sha256Blocks) (bytes : Slice U8) :
    VerifyPanicFree high.signature.ecdsa.verify.P384_SHA256_FIXED bytes ∧
    VerifyPanicFree high.signature.ecdsa.verify.P384_SHA256_ASN1 bytes :=
  ⟨.of_outcome P384.sec1Outcome_ok
      (P384.public_key_new_fixed h hvg hheld (hinst := Sha256Sig) (sha256_hashSpec hsha) bytes),
    .of_outcome P384.sec1Outcome_ok
      (P384.public_key_new_asn1 h hvg hheld (hinst := Sha256Sig) (sha256_hashSpec hsha) bytes)⟩

/-- P-384 with SHA-512. -/
theorem p384_ecdsa_sha512_verify_panic_free (h : Runs) (hvg : RunsP384) (hheld : Held)
    (hsha : RunsSha512) (bytes : Slice U8) :
    VerifyPanicFree high.signature.ecdsa.verify.P384_SHA512_FIXED bytes ∧
    VerifyPanicFree high.signature.ecdsa.verify.P384_SHA512_ASN1 bytes :=
  ⟨.of_outcome P384.sec1Outcome_ok
      (P384.public_key_new_fixed h hvg hheld (hinst := Sha512Sig) (sha512_hashSpec hsha) bytes),
    .of_outcome P384.sec1Outcome_ok
      (P384.public_key_new_asn1 h hvg hheld (hinst := Sha512Sig) (sha512_hashSpec hsha) bytes)⟩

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

end rind.x86_64
