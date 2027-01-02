module
public import Rind.X86_64.Hkdf
public import Rind.X86_64.AesQuic
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.spec

/-!
# HKDF's expansion to an AES header-protection key

`Prk::expand` for an AES `HeaderProtectionKey` fills the algorithm's key
length of HKDF-Expand into a buffer and expands it. This file composes that
with `AesQuic`'s `aes_header_expand`, so the key holds FIPS 197's round keys
for the HKDF bytes. `admin/prove` writes the aarch64 copy of this file.
-/

namespace rind.x86_64.kdf
open rind.x86_64.symmetric

/-- `aead::quic::HeaderProtectionKey` from `Prk::expand` keys AES-128 or
AES-256 header protection with the `4 * nk` bytes of HKDF-Expand. -/
theorem expand_aes_header_spec (h : RunsAes) (a : high.hmac.Algorithm) (hr : RunsHmac a)
    (prk : List Byte) (k : high.hmac.Key) (hk : KeyOf a prk k) (info : Slice (Slice U8))
    (hinfo : hmacBlock a + tagLen a + (infoBytes info).length + 1 ≤ maxInput)
    {A C Inner State : Type} {n : Usize} {alg : Algorithm}
    {Q : aead.quic.QuicAlgorithm A (rind.x86_64.aes.mid.aes.Aes C (Std.Array U8 n)) (Std.Array U8 n) Inner State}
    (hQ : AesQuicAlgorithm Q alg) (hlen : Q.AlgorithmInst.KEY_LEN = ok n) :
    high.hkdf.Prk.expand (QuicKeyType Q) k info () ⦃ key =>
      AesIs alg (hkdfExpand (hmacOf a) (tagLen a) prk (bv (infoBytes info)) (4 * nk alg)) key.key ⦄ := by
  have hnk : nk alg ≤ 8 := by cases alg <;> decide
  apply prk_expand_spec a hr prk k hk info hinfo (QuicKeyType Q) () n (4 * nk alg) hlen hQ.len (by omega)
  intro bytes1 hl1 hbv
  simp only [QuicKeyType.from_bytes]
  rw [← hbv]
  exact aes_header_expand h hQ bytes1 hl1

end rind.x86_64.kdf
