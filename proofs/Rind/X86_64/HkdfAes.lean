module
public import Rind.X86_64.Hkdf
public import Rind.X86_64.AesCipher
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.spec

/-!
# HKDF's expansion to an AES header-protection key

`Prk::expand` for a QUIC algorithm
fills the algorithm's key length of HKDF-Expand into a buffer, then keys the
algorithm with it through `HeaderProtectionKey::new`. This file composes that
with `AesCipher`'s `aes_header_new`, so the key holds FIPS 197's round keys
for the HKDF bytes. `admin/prove` writes the aarch64 copy of this file.
-/

namespace rind.x86_64.kdf
open SharedStaticAlgorithm.Insts
open rind.x86_64.symmetric (aead.quic.AES_128 aead.quic.AES_256)

/-- `HeaderProtectionKey::new` of an AES algorithm, for key bytes of its length,
through the translation's wrapper: the key holds FIPS 197's round keys for the
bytes, as `aes_header_new` states, and the wrapper refuses only what `new`
does. -/
theorem aes_header_new_spec (h : RunsAes) (alg : Algorithm) (algorithm : aead.quic.Algorithm)
    (halg : (algorithm = aead.quic.AES_128 ∧ alg = .AES_128) ∨
      (algorithm = aead.quic.AES_256 ∧ alg = .AES_256))
    (key : Slice U8) (hk : key.length = 4 * nk alg) :
    aead.quic.HeaderProtectionKey.new algorithm key ⦃ r =>
      ∃ k, r = .Ok (.Aes k) ∧ AesIs alg (bv key.val) k ⦄ := by
  unfold aead.quic.HeaderProtectionKey.new
  apply WP.spec_bind (rind.x86_64.aes_header_new h alg algorithm halg key)
  intro r hr
  rw [ite_eq_left hk] at hr
  obtain ⟨k, rfl, hk'⟩ := hr
  exact (WP.spec_ok _).mpr ⟨k, rfl, hk'⟩

/-- `aead::quic::HeaderProtectionKey` from `Prk::expand` keys AES-128 or
AES-256 header protection with the `4 * nk` bytes of HKDF-Expand. -/
theorem expand_aes_header_spec (h : RunsAes) (a : high.hmac.Algorithm) (hr : RunsHmac a)
    (prk : List Byte) (k : high.hmac.Key) (hk : KeyOf a prk k) (info : Slice (Slice U8))
    (hinfo : hmacBlock a + tagLen a + (infoBytes info).length + 1 ≤ maxInput)
    (alg : Algorithm) (algorithm : aead.quic.Algorithm)
    (halg : (algorithm = aead.quic.AES_128 ∧ alg = .AES_128) ∨
      (algorithm = aead.quic.AES_256 ∧ alg = .AES_256)) :
    high.hkdf.Prk.expand RindHighHkdfKeyTypeHeaderProtectionKey k info algorithm ⦃ key =>
      ∃ c, key = .Aes c ∧
        AesIs alg (hkdfExpand (hmacOf a) (tagLen a) prk (bv (infoBytes info)) (4 * nk alg)) c ⦄ := by
  have hkl : (rind.x86_64.symmetric.aead.quic.Algorithm.key_len algorithm).val = 4 * nk alg := by
    rcases halg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hnk : nk alg ≤ 8 := by cases alg <;> decide
  apply prk_expand_spec a hr prk k hk info hinfo RindHighHkdfKeyTypeHeaderProtectionKey algorithm
    (rind.x86_64.symmetric.aead.quic.Algorithm.key_len algorithm) (4 * nk alg) rfl hkl (by omega)
  intro bytes1 hl1 hbv
  simp only [RindHighHkdfKeyTypeHeaderProtectionKey, RindHighHkdfKeyTypeHeaderProtectionKey.from_bytes]
  apply WP.spec_bind (aes_header_new_spec h alg algorithm halg bytes1 (by rw [hl1]))
  rintro r ⟨c, rfl, hc⟩
  unfold core.result.Result.expect
  rw [hbv] at hc
  exact (WP.spec_ok _).mpr ⟨c, rfl, hc⟩

end rind.x86_64.kdf
