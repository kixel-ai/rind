module
public import Rind.PanicFree
public import Rind.Der.PanicFree
public import Rind.X86_64.KeyLoad
public import Rind.X86_64.P521Signature
public import Rind.X86_64.EcdsaPublicKey
public import Rind.X86_64.RsaLoad
public import Rind.X86_64.Ed25519Verify
public import Rind.X86_64.Ed25519Ifma
public import Rind.X86_64.Ed25519AvxIfma
public import Rind.X86_64.X25519
public import Rind.X86_64.P256Agree
public import Rind.X86_64.P384
public import Rind.X86_64.P521
public import Rind.X86_64.AesKw
public import Rind.X86_64.AesGcmApi
public import Rind.X86_64.GcmKey
public import Rind.X86_64.ChaCha20Poly1305Api
public import Rind.X86_64.MlKemApi
public import Rind.X86_64.XWing
public import Rind.X86_64.MlDsaApi
public import Rind.X86_64.MlDsaLoad
public import Rind.X86_64.SlhDsaApi
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# Hostile-input entry points never panic, on x86_64

Each theorem here states `PanicFree` for an entry point that takes untrusted
bytes: a key loader or point decoder for every input, and a verification,
decapsulation, agreement, AEAD open, or key unwrap for every hostile input
given a key its type's constructors made. Each follows from the entry
point's total-correctness theorem, under that theorem's hypotheses: outside
facts (`Runs`, `Held`, a CPU check's return), the hand models of untranslated
dispatch they name, the key invariants the constructors establish, and for a
message hashed in one call `maxInput` (`mid::sha2` refuses past `2^61 - 1`
bytes by `expect`). A verification reached only through its key's
constructor is stated within that constructor's post: every key it returns
verifies any message and signature without panicking.
-/

namespace rind.x86_64

/-! ## EC private keys -/

theorem p256_from_pkcs8_panic_free (h : Runs) (hvg : RunsP256) (der : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_pkcs8 high.agreement.ECDH_P256 der) :=
  .of_spec (p256_from_pkcs8 h hvg der)

theorem p256_from_sec1_panic_free (h : Runs) (hvg : RunsP256) (der : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_sec1 high.agreement.ECDH_P256 der) :=
  .of_spec (p256_from_sec1 h hvg der)

theorem p384_from_pkcs8_panic_free (h : Runs) (hvg : RunsP384) (der : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_pkcs8 high.agreement.ECDH_P384 der) :=
  .of_spec (p384_from_pkcs8 h hvg der)

theorem p384_from_sec1_panic_free (h : Runs) (hvg : RunsP384) (der : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_sec1 high.agreement.ECDH_P384 der) :=
  .of_spec (p384_from_sec1 h hvg der)

theorem p521_from_pkcs8_panic_free (h : Runs) (der : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_pkcs8 high.agreement.ECDH_P521 der) :=
  .of_spec (p521_from_pkcs8 h der)

theorem p521_from_sec1_panic_free (h : Runs) (der : Slice U8) :
    PanicFree (high.agreement.PrivateKey.from_sec1 high.agreement.ECDH_P521 der) :=
  .of_spec (p521_from_sec1 h der)

theorem p256_ecdsa_from_pkcs8_panic_free (h : Runs) (hvg : RunsP256) (hheld : Held) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P256_SHA256_FIXED der) :=
  .of_spec (p256_ecdsa_from_pkcs8 h hvg hheld der)

theorem p256_ecdsa_from_sec1_panic_free (h : Runs) (hvg : RunsP256) (hheld : Held) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_sec1 high.signature.ecdsa.sign.P256_SHA256_FIXED der) :=
  .of_spec (p256_ecdsa_from_sec1 h hvg hheld der)

theorem p384_ecdsa_from_pkcs8_panic_free (h : Runs) (hvg : RunsP384) (hheld : Held) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P384_SHA384_FIXED der) :=
  .of_spec (p384_ecdsa_from_pkcs8 h hvg hheld der)

theorem p384_ecdsa_from_sec1_panic_free (h : Runs) (hvg : RunsP384) (hheld : Held) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_sec1 high.signature.ecdsa.sign.P384_SHA384_FIXED der) :=
  .of_spec (p384_ecdsa_from_sec1 h hvg hheld der)

theorem p521_ecdsa_from_pkcs8_panic_free (h : Runs) (hheld : Held) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_pkcs8 high.signature.ecdsa.sign.P521_SHA512_FIXED der) :=
  .of_spec (p521_ecdsa_from_pkcs8 h hheld der)

theorem p521_ecdsa_from_sec1_panic_free (h : Runs) (hheld : Held) (der : Slice U8) :
    PanicFree (high.signature.ecdsa.KeyPair.from_sec1 high.signature.ecdsa.sign.P521_SHA512_FIXED der) :=
  .of_spec (p521_ecdsa_from_sec1 h hheld der)

/-! ## ECDSA public keys and verification -/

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

/-! ## Ed25519 public keys and verification -/

/-- `PublicKey::new` for Ed25519 never panics, and neither does `verify` with
any key it returns, on CPUs without AVX-512 IFMA. -/
theorem ed25519_verify_panic_free (h : Runs) (hmsm : Msm.MsmRuns) (hs : RunsSha512) (hi : NoCurveIfma)
    (ha : NoAvxIfma) (key : Slice U8) :
    high.signature.ed25519.PublicKey.new key ⦃ r =>
      ∀ pk, r = .Ok pk → ∀ msg sig : Slice U8, msg.length + 64 < 2 ^ 64 →
        PanicFree (high.signature.ed25519.PublicKey.verify pk msg sig) ⦄ := by
  apply WP.spec_mono (ed25519_public_key_new h hmsm hs hi ha key)
  rintro r hr pk rfl msg sig hm
  split_ifs at hr
  simp at hr
  exact .of_spec (hr msg sig hm)

/-- As `ed25519_verify_panic_free`, on CPUs whose AVX-512 IFMA verifies. -/
theorem ed25519_verify_ifma_panic_free (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    {t : low.x86_64.curve25519_ifma.Curve25519Ifma} (hi : CurveIfma (some t)) (key : Slice U8) :
    high.signature.ed25519.PublicKey.new key ⦃ r =>
      ∀ pk, r = .Ok pk → ∀ msg sig : Slice U8,
        PanicFree (high.signature.ed25519.PublicKey.verify pk msg sig) ⦄ := by
  apply WP.spec_mono (ed25519_public_key_new_ifma h hheld hi key)
  rintro r hr pk rfl msg sig
  split_ifs at hr
  simp at hr
  exact .of_spec (hr msg sig)

/-- As `ed25519_verify_panic_free`, on CPUs whose AVX-IFMA verifies. -/
theorem ed25519_verify_avx_ifma_panic_free (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (hi : NoCurveIfma) {t : low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma} (ha : AvxIfma (some t))
    (key : Slice U8) :
    high.signature.ed25519.PublicKey.new key ⦃ r =>
      ∀ pk, r = .Ok pk → ∀ msg sig : Slice U8,
        PanicFree (high.signature.ed25519.PublicKey.verify pk msg sig) ⦄ := by
  apply WP.spec_mono (ed25519_public_key_new_avx_ifma h hheld hi ha key)
  rintro r hr pk rfl msg sig
  split_ifs at hr
  simp at hr
  exact .of_spec (hr msg sig)

/-! ## Key agreement with an untrusted peer key -/

theorem x25519_agree_panic_free {o : Option low.x86_64.curve25519_ifma.Curve25519Ifma} (h : Runs) (hi : CurveIfmaLadder o) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.agreement.X25519Curve mid.x25519.PrivateKey) (hk : key.«private» = .X25519 k)
    (peer : Slice U8) :
    PanicFree (high.agreement.PrivateKey.agree key peer) :=
  .of_spec (x25519_agree h hi key k hk peer)

theorem p256_agree_panic_free (h : Runs) (hvg : RunsP256) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.curve.P256 mid.p256.PrivateKey) (hk : key.«private» = .P256 k)
    (hd : wordsNat k.key.scalar.val < n256) (peer : Slice U8) :
    PanicFree (high.agreement.PrivateKey.agree key peer) :=
  .of_spec (p256_agree h hvg key k hk hd peer)

theorem p384_agree_panic_free (h : Runs) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.curve.P384 mid.p384.PrivateKey) (hk : key.«private» = .P384 k)
    (peer : Slice U8) :
    PanicFree (high.agreement.PrivateKey.agree key peer) :=
  .of_spec (p384_agree h key k hk peer)

theorem p521_agree_panic_free (h : Runs) (key : high.agreement.PrivateKey)
    (k : high.agreement.Keyed high.curve.P521 mid.p521.PrivateKey) (hk : key.«private» = .P521 k)
    (peer : Slice U8) :
    PanicFree (high.agreement.PrivateKey.agree key peer) :=
  .of_spec (p521_agree h key k hk peer)

/-! ## RSA keys and verification -/

theorem rsa_signature_new_panic_free (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (der : Slice U8) : PanicFree (high.signature.rsa.PublicKey.new der) :=
  .of_spec (rsa_signature_new_load_spec h hheld der)

theorem rsa_signature_from_spki_panic_free (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (der : Slice U8) : PanicFree (high.signature.rsa.PublicKey.from_spki der) :=
  .of_spec (rsa_signature_from_spki_load_spec h hheld der)

theorem rsa_key_pair_from_pkcs8_panic_free (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (hifma : IfmaCheckReturns) (hlinux : LinuxBuild) (der : Slice U8) :
    PanicFree (high.signature.rsa.KeyPair.from_pkcs8 der) :=
  .of_spec (rsa_key_pair_from_pkcs8_spec h hheld hifma hlinux der)

theorem rsa_key_pair_from_pkcs1_panic_free (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (hifma : IfmaCheckReturns) (hlinux : LinuxBuild) (der : Slice U8) :
    PanicFree (high.signature.rsa.KeyPair.from_pkcs1 der) :=
  .of_spec (rsa_key_pair_from_pkcs1_spec h hheld hifma hlinux der)

/-- PKCS#1 v1.5 and PSS verification with SHA-256 never panic on a loaded
key, of any size `KeyLoaded` allows, whatever the signature. -/
theorem rsa_sha256_verify_panic_free (h : Runs) (hb : Sha256Blocks) (o : Option low.x86_64.cpu.HaveBmi2Adx)
    (hcheck : low.x86_64.cpu.HaveBmi2Adx.check = ok o) (hlinux : LinuxBuild) (hifma : IfmaCheckReturns)
    (pk : high.signature.rsa.PublicKey) (N E : Nat) (hk : KeyLoaded pk.key N E)
    (message signature : Slice U8) (hm : message.length ≤ maxInput) :
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA256 message signature) ∧
    PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA256 message signature) :=
  ⟨.of_spec (rsa_pkcs1_sha256_verify_spec h hb pk N E hk (mont_products o hcheck hlinux) hifma message
      signature hm),
    .of_spec (rsa_pss_sha256_verify_spec h hb pk N E hk (mont_products o hcheck hlinux) hifma message
      signature hm)⟩

/-- `PublicKey::from_spki` never panics, and neither does SHA-256 verification
with any key it returns. -/
theorem rsa_spki_verify_panic_free (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (hb : Sha256Blocks) (o : Option low.x86_64.cpu.HaveBmi2Adx)
    (hcheck : low.x86_64.cpu.HaveBmi2Adx.check = ok o) (hlinux : LinuxBuild) (hifma : IfmaCheckReturns)
    (der : Slice U8) :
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
  · exact rsa_sha256_verify_panic_free h hb o hcheck hlinux hifma pk _ _ hr.1 message signature hm

/-- As `rsa_spki_verify_panic_free`, for `PublicKey::new`'s PKCS#1 DER. -/
theorem rsa_pkcs1_verify_panic_free (h : Runs) (hheld : low.entry.Entry.assert_held = ok ())
    (hb : Sha256Blocks) (o : Option low.x86_64.cpu.HaveBmi2Adx)
    (hcheck : low.x86_64.cpu.HaveBmi2Adx.check = ok o) (hlinux : LinuxBuild) (hifma : IfmaCheckReturns)
    (der : Slice U8) :
    high.signature.rsa.PublicKey.new der ⦃ r =>
      ∀ pk, r = .Ok pk → ∀ message signature : Slice U8, message.length ≤ maxInput →
        PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PKCS1_SHA256 message
          signature) ∧
        PanicFree (high.signature.rsa.PublicKey.verify pk high.signature.rsa.verify.PSS_SHA256 message
          signature) ⦄ := by
  apply WP.spec_mono (rsa_signature_new_load_spec h hheld der)
  rintro r hr pk rfl message signature hm
  unfold rsaLoadDer at hr
  split at hr
  · simp at hr
  · exact rsa_sha256_verify_panic_free h hb o hcheck hlinux hifma pk _ _ hr.1 message signature hm

/-! ## AEAD opening and key unwrapping -/

section
open rind.vale

theorem aes_gcm_open_panic_free (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) (alg : Algorithm)
    (key : List (BitVec 8)) (k : aead.Key) (hk : KeyReady alg key k) (nonce : aead.Nonce)
    (aad in_out : Slice U8) :
    PanicFree (k.open_in_place nonce aad in_out) :=
  .of_spec (aes_gcm_open he hheld alg key k hk nonce aad in_out)

theorem aes_gcm_open_separate_tag_panic_free (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) (alg : Algorithm)
    (key : List (BitVec 8)) (k : aead.Key) (hk : KeyReady alg key k) (nonce : aead.Nonce) (aad : Slice U8)
    (tag : aead.Tag) (in_out : Slice U8) :
    PanicFree (k.open_in_place_separate_tag nonce aad tag in_out) :=
  .of_spec (aes_gcm_open_separate_tag he hheld alg key k hk nonce aad tag in_out)

theorem gcm_key_open_panic_free (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ()) (alg : Algorithm)
    (key : List (BitVec 8)) (k : aead.gcm.Key) (hk : KeyReady alg key k.key)
    (iv : aead.gcm.Iv) (hiv : 0 < iv.bytes.length ∧ iv.bytes.length < 2 ^ 61)
    (aad in_out : Slice U8) :
    PanicFree (k.open_in_place iv aad in_out) :=
  .of_spec (gcm_key_open he hheld alg key k hk iv hiv aad in_out)

theorem chacha20_poly1305_open_panic_free (key : List (BitVec 8)) (k : aead.Key)
    (hk : ChaChaKeyHolds key k) (nonce : aead.Nonce) (aad in_out : Slice U8)
    (h : Opens (in_out.length - 16)) :
    PanicFree (k.open_in_place nonce aad in_out) :=
  .of_spec (chacha20_poly1305_open key k hk nonce aad in_out h)

theorem chacha20_poly1305_open_separate_tag_panic_free (key : List (BitVec 8))
    (k : aead.Key) (hk : ChaChaKeyHolds key k) (nonce : aead.Nonce) (aad : Slice U8) (tag : aead.Tag)
    (in_out : Slice U8) (h : Opens in_out.length) :
    PanicFree (k.open_in_place_separate_tag nonce aad tag in_out) :=
  .of_spec (chacha20_poly1305_open_separate_tag key k hk nonce aad tag in_out h)

theorem randomized_nonce_key_open_panic_free (k : aead.RandomizedNonceKey)
    (nonce : aead.RandomNonce) (aad in_out : Slice U8) (h : Opens (in_out.length - 16)) :
    PanicFree (k.open_in_place nonce aad in_out) :=
  .of_spec (randomized_nonce_key_open k nonce aad in_out h)

theorem kek_unwrap_panic_free (h : RunsAesHw) (hheld : low.entry.Entry.assert_held = ok ())
    {alg : Algorithm} {kek : List (BitVec 8)} {self : mid.aes_kw.AesKek} (hk : KekIs alg kek self)
    (mode : mid.aes_kw.Mode) (wrapped key : Slice U8) :
    PanicFree (mid.aes_kw.AesKek.unwrap self wrapped key) ∧
    PanicFree (mid.aes_kw.AesKek.unwrap_padded self wrapped key) ∧
    PanicFree (mid.aes_kw.AesKek.unwrap_key self mode wrapped key) :=
  ⟨.of_spec (kek_unwrap_spec h hheld hk wrapped key),
    .of_spec (kek_unwrap_padded_spec h hheld hk wrapped key),
    .of_spec (kek_unwrap_key_spec h hheld hk mode wrapped key)⟩

end

end rind.x86_64
