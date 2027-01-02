module
public import Rind.X86_64.AesGcmClmul
public import Rind.X86_64.GhashAvx512
@[expose] public section

open Aeneas Aeneas.Std Result rind.vale rind.simd

/-!
# AES-GCM's seal and open on the AVX-512 tier

`cipher` takes `by8` below 256 bytes and `VaesKernel::cipher` from there.
`Rind.X86_64.VaesUpdate` proves the kernel's contract, which these take.
-/

local notation "P" => Polynomial (ZMod 2)

set_option maxRecDepth 20000

namespace rind.x86_64
open rind.x86_64.aes

theorem avx512_hw {H : P} {t : low.x86_64.ghash.GhashTableAvx512} (ht : Avx512Powers H t)
    (htc : TableFor H t.vaes.lowPowers) : HwTable H (.Avx512 t) t.vaes.lowPowers :=
  ⟨by simp only [low.x86_64.ghash.GhashTable.clmul, low_powers_eq, bind_ok], htc, avx512_hashes ht htc⟩

/-- `cipher` on the AVX-512 tier. Only the long branch needs the kernel's contract. -/
theorem cipher_avx512_dispatch (ENC : Bool) (hk : low.x86_64.aes.HwKey) (alg : Algorithm)
    (kw : List (BitVec 32)) (hkey : HwKeyIs alg kw hk) (t : low.x86_64.ghash.GhashTableAvx512)
    (ht : Avx512Powers (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) t)
    (htc : TableFor (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) t.vaes.lowPowers)
    (j0 : Quad32) (y0 : Std.Array U8 16#usize) (hy : loadBytes y0.val = reverseBytesQuad32 j0) (aad inout : Slice U8)
    (haad : aad.length < 2 ^ 61) (hin : inout.length < 2 ^ 61)
    (hvaes : 256#usize ≤ inout.len → VaesCipherSpec ENC t.vaes hk alg kw (.Avx512 t) j0 y0 inout) :
    CipherSpec ENC hk alg kw (fresh (.Avx512 t)) j0 y0 aad inout := by
  have hh := avx512_hashes ht htc
  by_cases h : 256#usize ≤ inout.len
  · apply cipher_spec_of_vaes ENC t.vaes hk alg kw _ j0 y0 aad inout haad hin hh (hvaes h)
    simp only [low.x86_64.aes_gcm.cipher, low.x86_64.aes_gcm.VAES_AVX512_MINIMUM_CIPHER_LEN, ite_eq_left h]
  · apply cipher_spec_of_by8 ENC hk alg kw hkey hh j0 y0 hy aad inout haad hin
    simp only [low.x86_64.aes_gcm.cipher, low.x86_64.aes_gcm.VAES_AVX512_MINIMUM_CIPHER_LEN, ite_eq_right h]

/-- Contract of the VAES kernel at the lengths the AVX-512 tier gives it. -/
abbrev Avx512UpdateSpec (ENC : Bool) (hk : low.x86_64.aes.HwKey) (alg : Algorithm)
    (kw : List (BitVec 32)) (t : low.x86_64.ghash.GhashTableAvx512) (inout : Slice U8) : Prop :=
  ∀ (j0 : Quad32) (y0 : Std.Array U8 16#usize),
    loadBytes y0.val = reverseBytesQuad32 j0 → inout.length < 2 ^ 61 → 256#usize ≤ inout.len →
    VaesCipherSpec ENC t.vaes hk alg kw (.Avx512 t) j0 y0 inout

/-- AVX-512 sealing uses by-8 below 256 bytes and the VAES kernel from there,
under its contract, with the public length limits. -/
theorem aes_gcm_encrypt_avx512 (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32)) (hkey : HwKeyIs alg kw hk)
    (t : low.x86_64.ghash.GhashTableAvx512)
    (ht : Avx512Powers (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) t)
    (htc : TableFor (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) t.vaes.lowPowers)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize)
    (hvaes : Avx512UpdateSpec true hk alg kw t inout) :
    mid.aes_gcm.AesGcm.encrypt ⟨.Hw hk, .Avx512 t⟩ nonce aad inout tag ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length then
        r.1 = .Err .WrongLength ∧ r.2.1 = inout ∧ r.2.2 = tag
      else
        r.1 = .Ok () ∧ r.2.1.length = inout.length ∧ (bvs r.2.1.val, bvs r.2.2.val) =
          gcmEncrypt alg (seqNat32ToSeqNat8LE kw) (bvs nonce.val) (bvs inout.val) (bvs aad.val) ⦄ := by
  apply aes_gcm_encrypt_tagged he alg kw (.Hw hk) _ nonce aad inout tag (vale_avx512_none true hk t aad inout)
  intro haad hmsg y0 hy
  apply tagged_from_of_cipher true hk alg kw hkey (avx512_hw ht htc) _ y0 hy aad inout hmsg
  exact cipher_avx512_dispatch true hk alg kw hkey t ht htc _ y0 hy aad inout haad hmsg (hvaes _ y0 hy hmsg)

/-- AVX-512 opening uses the selected cipher and clears
the buffer when authentication fails. -/
theorem aes_gcm_decrypt_avx512 (he : ∃ e, low.entry.Entry.new_secret = ok e)
    (hheld : low.entry.Entry.assert_held = ok ())
    (hk : low.x86_64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32)) (hkey : HwKeyIs alg kw hk)
    (t : low.x86_64.ghash.GhashTableAvx512)
    (ht : Avx512Powers (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) t)
    (htc : TableFor (polyLE (aesEncrypt alg kw (mkfour 0 0 0 0))) t.vaes.lowPowers)
    (nonce : Std.Array U8 12#usize) (aad inout : Slice U8) (tag : Std.Array U8 16#usize)
    (hvaes : Avx512UpdateSpec false hk alg kw t inout) :
    mid.aes_gcm.AesGcm.decrypt ⟨.Hw hk, .Avx512 t⟩ nonce aad inout tag ⦃ r =>
      if 2 ^ 61 ≤ aad.length ∨ 2 ^ 36 - 32 < inout.length then
        r.1 = .Err .WrongLength ∧ r.2 = inout
      else
        let out := gcmDecrypt alg (seqNat32ToSeqNat8LE kw) (bvs nonce.val) (bvs inout.val) (bvs aad.val)
          (bvs tag.val)
        if out.2 then r.1 = .Ok () ∧ bvs r.2.val = out.1
        else r.1 = .Err .DecryptFailed ∧ r.2.val = List.replicate inout.length 0#u8 ⦄ := by
  apply aes_gcm_decrypt_tagged he hheld alg kw (.Hw hk) _ nonce aad inout tag (vale_avx512_none false hk t aad inout)
  intro haad hmsg y0 hy
  apply tagged_from_of_cipher false hk alg kw hkey (avx512_hw ht htc) _ y0 hy aad inout hmsg
  exact cipher_avx512_dispatch false hk alg kw hkey t ht htc _ y0 hy aad inout haad hmsg (hvaes _ y0 hy hmsg)

end rind.x86_64
