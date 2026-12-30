module
public import Rind.X86_64.Hkdf
public import Rind.X86_64.AesGcmApi
public import Rind.X86_64.ChaCha20Poly1305Api
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.spec

/-!
# HKDF's expansion to AEAD keys

`Prk::expand` for an `aead::Key` fills the algorithm's key length of
HKDF-Expand into a buffer and expands it. This file composes that with
`aes_gcm_expand`, so the key holds AES-GCM for the HKDF bytes, and with
`chacha20_poly1305_expand`, so it holds ChaCha20-Poly1305 for them. A
`RandomizedNonceKey` holds them for XChaCha20-Poly1305. It lives apart from
`Hkdf` because the portable backend takes `Hkdf` alone. `admin/prove` writes
aarch64's and armv7's copies, armv7's under a 32-bit bound on each slice;
`HkdfAes` holds the expansion to an AES header-protection key.
-/

namespace rind.x86_64.kdf
open rind.x86_64.symmetric

/-- `aead::Key` from `Prk::expand` holds AES-GCM for the `4 * nk` bytes
of HKDF-Expand, for AES-128-GCM, AES-192-GCM, and AES-256-GCM. -/
theorem expand_aes_gcm_spec (a : high.hmac.Algorithm) (hr : RunsHmac a)
    (prk : List Byte) (k : high.hmac.Key) (hk : KeyOf a prk k) (info : Slice (Slice U8))
    (hinfo : hmacBlock a + tagLen a + (infoBytes info).length + 1 ≤ maxInput) /- armv7: (hinfo32 : ∀ b ∈ info.val, b.length < 2 ^ 32) -/ (h : RunsAesGcm)
    {A : Type} {n : Usize}
    {I : aead.Algorithm A (Std.Array U8 n) rind.x86_64.aes.mid.aes_gcm.AesGcm rind.x86_64.aes.mid.gcm_sealer.State}
    {alg : Algorithm} (hI : GcmAlgorithm I alg) (hlen : I.KEY_LEN = ok n) :
    high.hkdf.Prk.expand (AeadKeyType I) k info () ⦃ key =>
      KeyReady alg (hkdfExpand (hmacOf a) (tagLen a) prk (bv (infoBytes info)) (4 * nk alg)) key ⦄ := by
  have hnk : nk alg ≤ 8 := by cases alg <;> decide
  apply prk_expand_spec a hr prk k hk info hinfo /- armv7: hinfo32 -/ (AeadKeyType I) () n (4 * nk alg) hlen hI.len (by omega)
  intro bytes1 hl1 hbv
  simp only [AeadKeyType.from_bytes]
  rw [← hbv]
  exact aes_gcm_expand h hI bytes1 hl1

/-- `aead::Key` from `Prk::expand` holds ChaCha20-Poly1305 for the 32
bytes of HKDF-Expand. -/
theorem expand_chacha20_poly1305_spec (a : high.hmac.Algorithm) (hr : RunsHmac a)
    (prk : List Byte) (k : high.hmac.Key) (hk : KeyOf a prk k) (info : Slice (Slice U8))
    (hinfo : hmacBlock a + tagLen a + (infoBytes info).length + 1 ≤ maxInput) /- armv7: (hinfo32 : ∀ b ∈ info.val, b.length < 2 ^ 32) -/ :
    high.hkdf.Prk.expand (AeadKeyType ChaCha) k info () ⦃ key =>
      ChaChaKeyHolds (hkdfExpand (hmacOf a) (tagLen a) prk (bv (infoBytes info)) 32) key ⦄ := by
  apply prk_expand_spec a hr prk k hk info hinfo /- armv7: hinfo32 -/ (AeadKeyType ChaCha) () 32#usize 32
    (by simp only [AeadKeyType.key_len, global_simps]) rfl (by decide)
  intro bytes1 hl1 hbv
  simp only [AeadKeyType.from_bytes]
  rw [← hbv]
  exact chacha20_poly1305_expand bytes1 hl1

/-- `aead::RandomizedNonceKey` from `Prk::expand` holds XChaCha20-Poly1305 for
the 32 bytes of HKDF-Expand. -/
theorem expand_randomized_nonce_key_spec (a : high.hmac.Algorithm) (hr : RunsHmac a)
    (prk : List Byte) (k : high.hmac.Key) (hk : KeyOf a prk k) (info : Slice (Slice U8))
    (hinfo : hmacBlock a + tagLen a + (infoBytes info).length + 1 ≤ maxInput) /- armv7: (hinfo32 : ∀ b ∈ info.val, b.length < 2 ^ 32) -/ :
    high.hkdf.Prk.expand RandomizedKeyType k info () ⦃ key =>
      randomKey key = hkdfExpand (hmacOf a) (tagLen a) prk (bv (infoBytes info)) 32 ⦄ := by
  apply prk_expand_spec a hr prk k hk info hinfo /- armv7: hinfo32 -/ RandomizedKeyType () 32#usize 32 rfl rfl (by decide)
  intro bytes1 hl1 hbv
  simp only [RandomizedKeyType.from_bytes]
  obtain ⟨b, hb, hbs⟩ := try_from_len 32#usize bytes1 hl1
  rw [hb]
  simp only [core.result.Result.expect, bind_ok]
  apply WP.spec_mono (randomized_nonce_key_new b)
  intro key hkey
  rw [hkey, hbs]
  exact hbv

end rind.x86_64.kdf
