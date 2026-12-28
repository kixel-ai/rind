module
public import Rind.X86_64.Hkdf
public import Rind.X86_64.AesGcmApi
public import Rind.X86_64.ChaCha20Poly1305
public import Rind.X86_64.ChaCha20Poly1305Api
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.spec

/-!
# HKDF's expansion to AES-GCM and ChaCha20-Poly1305 keys

`Prk::expand` for an AEAD algorithm fills the algorithm's key
length of HKDF-Expand into a buffer, then keys the algorithm with it through
`Key::new`. This file composes that with `aes_gcm_new`, so the key
holds AES-GCM for the HKDF bytes, and with `chacha20_poly1305_new`, so it
holds ChaCha20-Poly1305 for them. It lives apart from `Hkdf` because the
portable backend, which takes `Hkdf`, has no AEAD model. `admin/prove` writes
aarch64's and armv7's copies, armv7's under a 32-bit bound on each slice;
`HkdfAes` holds the expansion to an AES header-protection
key.
-/

namespace rind.x86_64.kdf
open rind.x86_64.symmetric (aead.AES_128_GCM aead.AES_192_GCM aead.AES_256_GCM aead.CHACHA20_POLY1305)
-- armv7: open rind.armv7.chacha20poly1305 (ChaChaKeyHolds)

/-- `Key::new` of the AES-GCM algorithm `alg` names, for key bytes of its length,
through the translation's wrapper: the key holds AES-GCM for the
bytes, as `aes_gcm_new` states, and the wrapper refuses only what `new` does. -/
theorem aead_key_new_spec (alg : Algorithm) (h : RunsAesGcm) (algorithm : aead.Algorithm)
    (halg : (algorithm = aead.AES_128_GCM ∧ alg = .AES_128) ∨ (algorithm = aead.AES_192_GCM ∧ alg = .AES_192) ∨
      (algorithm = aead.AES_256_GCM ∧ alg = .AES_256))
    (key : Slice U8) (hk : key.length = 4 * nk alg) :
    aead.Key.new algorithm key ⦃ r => ∃ k, r = .Ok k ∧ KeyReady alg (bv key.val) k ⦄ := by
  unfold aead.Key.new
  apply WP.spec_bind (rind.x86_64.aes_gcm_new h alg algorithm halg key)
  intro r hr
  rw [ite_eq_left hk] at hr
  obtain ⟨k, rfl, hk'⟩ := hr
  exact (WP.spec_ok _).mpr ⟨k, rfl, hk'⟩

/-- `aead::Key` from `Prk::expand` holds AES-GCM for the `4 * nk` bytes
of HKDF-Expand, for AES-128-GCM, AES-192-GCM, and AES-256-GCM. -/
theorem expand_aes_gcm_spec (a : high.hmac.Algorithm) (hr : RunsHmac a)
    (prk : List Byte) (k : high.hmac.Key) (hk : KeyOf a prk k) (info : Slice (Slice U8))
    (hinfo : hmacBlock a + tagLen a + (infoBytes info).length + 1 ≤ maxInput) /- armv7: (hinfo32 : ∀ b ∈ info.val, b.length < 2 ^ 32) -/
    (alg : Algorithm) (h : RunsAesGcm) (algorithm : aead.Algorithm)
    (halg : (algorithm = aead.AES_128_GCM ∧ alg = .AES_128) ∨ (algorithm = aead.AES_192_GCM ∧ alg = .AES_192) ∨
      (algorithm = aead.AES_256_GCM ∧ alg = .AES_256)) :
    high.hkdf.Prk.expand AeadKeyType k info algorithm ⦃ key =>
      KeyReady alg (hkdfExpand (hmacOf a) (tagLen a) prk (bv (infoBytes info)) (4 * nk alg)) key ⦄ := by
  have hkl : (rind.x86_64.symmetric.aead.Algorithm.key_len algorithm).val = 4 * nk alg := by
    rcases halg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hnk : nk alg ≤ 8 := by cases alg <;> decide
  apply prk_expand_spec a hr prk k hk info hinfo /- armv7: hinfo32 -/ AeadKeyType algorithm
    (rind.x86_64.symmetric.aead.Algorithm.key_len algorithm) (4 * nk alg) rfl hkl (by omega)
  intro bytes1 hl1 hbv
  simp only [AeadKeyType.from_bytes]
  apply WP.spec_bind (aead_key_new_spec alg h algorithm halg bytes1 (by rw [hl1]))
  rintro r ⟨k', rfl, hk'⟩
  unfold core.result.Result.expect
  rw [hbv] at hk'
  exact (WP.spec_ok _).mpr hk'

/-- `Key::new` of ChaCha20-Poly1305 for 32 key bytes, through the
translation's wrapper: the key holds ChaCha20-Poly1305 for the bytes, as
`chacha20_poly1305_new` states. -/
theorem aead_key_new_chacha20_poly1305_spec (key : Slice U8) (hk : key.length = 32) :
    aead.Key.new aead.CHACHA20_POLY1305 key ⦃ r => ∃ k, r = .Ok k ∧ ChaChaKeyHolds (bvs key.val) k ⦄ := by
  unfold aead.Key.new
  -- COPY-BEGIN assembly
  apply WP.spec_bind (rind.x86_64.chacha20_poly1305_new key)
  -- COPY-END assembly
  -- armv7: apply WP.spec_bind (rind.armv7.chacha20poly1305.chacha20_poly1305_new key)
  intro r hr
  rw [ite_eq_left hk] at hr
  obtain ⟨k, rfl, hk'⟩ := hr
  exact (WP.spec_ok _).mpr ⟨k, rfl, hk'⟩

/-- `aead::Key` from `Prk::expand` holds ChaCha20-Poly1305 for the 32
bytes of HKDF-Expand. -/
theorem expand_chacha20_poly1305_spec (a : high.hmac.Algorithm) (hr : RunsHmac a)
    (prk : List Byte) (k : high.hmac.Key) (hk : KeyOf a prk k) (info : Slice (Slice U8))
    (hinfo : hmacBlock a + tagLen a + (infoBytes info).length + 1 ≤ maxInput) /- armv7: (hinfo32 : ∀ b ∈ info.val, b.length < 2 ^ 32) -/ :
    high.hkdf.Prk.expand AeadKeyType k info aead.CHACHA20_POLY1305 ⦃ key =>
      ChaChaKeyHolds (hkdfExpand (hmacOf a) (tagLen a) prk (bv (infoBytes info)) 32) key ⦄ := by
  have hkl : (rind.x86_64.symmetric.aead.Algorithm.key_len aead.CHACHA20_POLY1305).val = 32 := rfl
  apply prk_expand_spec a hr prk k hk info hinfo /- armv7: hinfo32 -/ AeadKeyType aead.CHACHA20_POLY1305
    (rind.x86_64.symmetric.aead.Algorithm.key_len aead.CHACHA20_POLY1305) 32 rfl hkl (by decide)
  intro bytes1 hl1 hbv
  simp only [AeadKeyType.from_bytes]
  change bvs bytes1.val = _ at hbv
  apply WP.spec_bind (aead_key_new_chacha20_poly1305_spec bytes1 (by rw [hl1]))
  rintro r ⟨k', rfl, hk'⟩
  unfold core.result.Result.expect
  rw [hbv] at hk'
  exact (WP.spec_ok _).mpr hk'

end rind.x86_64.kdf
