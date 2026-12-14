module
public import Rind.X86_64.AesKey
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

namespace rind.x86_64
open rind.x86_64.symmetric

/-- The x86_64 API proofs cover AES-NI. -/
abbrev RunsAes := RunsAesHw

/-- An AES key holding FIPS 197's round keys for the key bytes `key`, which
`alg` sizes, on the AES instructions. -/
def AesIs (alg : Algorithm) (key : List (BitVec 8)) (k : mid.aes.Aes) : Prop :=
  key.length = 4 * nk alg ∧ ∃ hk, k = .Hw hk ∧ HwKeyIs alg (seqNat8ToSeqNat32LE key) hk

theorem aes_encrypt (alg : Algorithm) (key : List (BitVec 8)) (k : mid.aes.Aes) (hk : AesIs alg key k)
    (b : Std.Array U8 16#usize) :
    low.x86_64.aes.AesKey.encrypt_block k b =
      ok (storeBytes (aesEncrypt alg (seqNat8ToSeqNat32LE key) (leBytesToQuad32 (bvs b.val)))) := by
  obtain ⟨-, hwk, rfl, hwk_is⟩ := hk
  exact hw_encrypt_block hwk alg _ hwk_is b

/-- An AES-NI decryption key holding `KeyExpansionEIC`'s round keys for the key
bytes `key`. -/
def AesDecIs (alg : Algorithm) (key : List (BitVec 8)) (k : low.x86_64.aes.AesDecKey) : Prop :=
  ∃ hk, k = .Hw hk ∧ HwDecKeyIs alg (seqNat8ToSeqNat32LE key) hk

/-- `expand_copy` passes `AesKey::new` its key unchanged. -/
theorem expand_copy_eq (n : Usize) (key : Slice U8) (hn : n.val ≤ 32) (hk : key.length = n.val) :
    mid.aes.expand_copy n key = low.x86_64.aes.AesKey.new key := by
  have h1 : n.val ≤ (Std.Array.repeat 32#usize 0#u8).to_slice.length := by simpa using hn
  simp only [mid.aes.expand_copy, core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, h1, ite_true, bind_ok,
    core.slice.Slice.copy_from_slice, low.ct.secret_slice]
  simp
  split
  · simp only [bind_ok]
  · rename_i hne
    exact absurd (by apply UScalar.eq_of_val_eq; simpa [List.slice, hn] using hk.symm) hne

/-- `mid::aes::expand_key` passes `AesKey::new` its key unchanged. -/
theorem expand_key_eq (key : Slice U8) (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) :
    mid.aes.expand_key key = low.x86_64.aes.AesKey.new key := by
  rcases hk with hk | hk | hk
  · rw [expand_key_16_eq key hk]; exact expand_copy_eq _ key (by simp) (by simpa using hk)
  · rw [expand_key_24_eq key hk]; exact expand_copy_eq _ key (by simp) (by simpa using hk)
  · rw [expand_key_32_eq key hk]; exact expand_copy_eq _ key (by simp) (by simpa using hk)

theorem aes_expand_spec (h : RunsAesHw) (alg : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk alg) :
    mid.aes.expand_key key ⦃ k => AesIs alg (bvs key.val) k ⦄ := by
  have hl : (bvs key.val).length = 4 * nk alg := by simp [bvs, hk]
  cases alg
  · exact WP.spec_mono (expand_key128_spec h key (by simpa [nk] using hk))
      fun k ⟨k128, hk1, hk2⟩ => ⟨hl, _, hk1, rfl, hk2⟩
  · exact WP.spec_mono (expand_key192_spec h key (by simpa [nk] using hk))
      fun k ⟨k192, hk1, hk2⟩ => ⟨hl, _, hk1, rfl, hk2⟩
  · exact WP.spec_mono (expand_key256_spec h key (by simpa [nk] using hk))
      fun k ⟨k256, hk1, hk2⟩ => ⟨hl, _, hk1, rfl, hk2⟩

theorem aes_dec_new_spec (h : RunsAes) (alg : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk alg) :
    low.x86_64.aes.AesDecKey.new key ⦃ k => AesDecIs alg (bvs key.val) k ⦄ :=
  dec_key_new_spec h alg key hk

theorem aes_decrypt (alg : Algorithm) (key : List (BitVec 8)) (k : low.x86_64.aes.AesDecKey)
    (hk : AesDecIs alg key k) (b : Std.Array U8 16#usize) :
    low.x86_64.aes.AesDecKey.decrypt_block k b =
      ok (storeBytes (aesDecrypt alg (seqNat8ToSeqNat32LE key) (loadBytes b.val))) := by
  obtain ⟨hwk, rfl, hwk_is⟩ := hk
  exact hw_decrypt_block_spec hwk alg _ hwk_is b

end rind.x86_64
