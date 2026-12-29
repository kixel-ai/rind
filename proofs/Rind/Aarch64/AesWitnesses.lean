module
public import Rind.HypothesisWitness
public import Rind.Aarch64.AesQuic
public import Rind.Aarch64.AesModesApi
@[expose] public section

open Aeneas Aeneas.Std Result rind.vale
namespace rind.aarch64.witness
open rind.aarch64.aes rind.aarch64.symmetric

private abbrev aesBytes := (Array.repeat 16#usize 0#u8).to_slice
private abbrev keyBytes := bvs aesBytes.val
private abbrev block := Array.repeat 16#usize 0#u8
private abbrev empty := (Array.repeat 0#usize 0#u8).to_slice

private theorem modeKey (h : RunsAes) :
    ∃ k, AesIs .AES_128 keyBytes k :=
  WP.spec_exists (expand_key_mode_spec h .AES_128 aesBytes (by decide))

theorem aesHeaderNew (h : RunsAes) : hypotheses_of% aes_header_new :=
  ⟨h, .AES_128, aead.quic.AES_128, Or.inl ⟨rfl, rfl⟩, aesBytes, trivial⟩

theorem aesHeaderMask (h : RunsAes) : hypotheses_of% aes_header_mask := by
  obtain ⟨k, hk⟩ := modeKey h
  exact ⟨h.1, .AES_128, keyBytes, k, hk, block, trivial⟩

theorem aesModeNew (h : RunsAes) : hypotheses_of% expand_key_mode_spec :=
  ⟨h, .AES_128, aesBytes, by decide, trivial⟩

theorem aesModeDecNew (h : RunsAes) : hypotheses_of% dec_key_new_mode_spec :=
  aesModeNew h

theorem aesCtrNew (h : RunsAes) : hypotheses_of% aes_ctr_new_spec :=
  ⟨h, .AES_128, cipher.AES_128, rfl, aesBytes, 32#u8, trivial⟩

theorem aesCbcNew (h : RunsAes) : hypotheses_of% aes_cbc_encrypting_key_new_spec :=
  ⟨h, .AES_128, cipher.AES_128, rfl, aesBytes, trivial⟩

theorem aesCbcDecNew (h : RunsAes) : hypotheses_of% aes_cbc_decrypting_key_new_spec :=
  aesCbcNew h

private theorem modeDecKey (h : RunsAes) :
    ∃ k, AesDecIs .AES_128 keyBytes k :=
  WP.spec_exists (dec_key_new_mode_spec h .AES_128 aesBytes (by decide))

theorem aesCtr (h : RunsAes) : hypotheses_of% aes_ctr_apply_spec := by
  obtain ⟨k, hk⟩ := modeKey h
  exact ⟨.AES_128, keyBytes, k, hk, Array.repeat 12#usize 0#u8, 0#u32, empty, by decide, trivial⟩

theorem aesCbcEncrypt (h : RunsAes) : hypotheses_of% aes_cbc_encrypt_spec := by
  obtain ⟨k, hk⟩ := modeKey h
  exact ⟨.AES_128, keyBytes, k, hk, block, (Array.repeat 0#usize block).to_slice, by simp, trivial⟩

theorem aesCbcDecrypt (h : RunsAes) : hypotheses_of% aes_cbc_decrypt_spec := by
  obtain ⟨k, hk⟩ := modeDecKey h
  exact ⟨.AES_128, keyBytes, k, hk, block, (Array.repeat 0#usize block).to_slice, by simp, trivial⟩

theorem aesCtrApi (h : RunsAes) : hypotheses_of% aes_ctr_apply_keystream_spec := by
  obtain ⟨c, hc⟩ := WP.spec_exists (aes_ctr_new_spec h .AES_128 cipher.AES_128 rfl aesBytes 32#u8)
  have valid : aesBytes.length = 4 * nk .AES_128 ∧ 1 ≤ (32#u8).val ∧ (32#u8).val ≤ 128 := by decide
  rw [ite_eq_left valid] at hc
  obtain ⟨c, -, hc⟩ := hc
  exact ⟨h, .AES_128, keyBytes, 32, c, hc, block, empty, trivial⟩

theorem aesCbcEncryptBlocks (h : RunsAes) : hypotheses_of% aes_cbc_encrypt_blocks_spec := by
  obtain ⟨k, hk⟩ := modeKey h
  exact ⟨h, .AES_128, keyBytes, ⟨k, 16#usize⟩, hk, block, empty, Nat.zero_le _, trivial⟩

theorem aesCbcDecryptBlocks (h : RunsAes) : hypotheses_of% aes_cbc_decrypt_blocks_spec := by
  obtain ⟨k, hk⟩ := modeDecKey h
  exact ⟨h, .AES_128, keyBytes, ⟨k, 16#usize⟩, hk, block, empty, Nat.zero_le _, trivial⟩

theorem aesCbcDecryptApi (h : RunsAes) : hypotheses_of% aes_cbc_decrypting_key_decrypt_spec :=
  aesCbcDecryptBlocks h

theorem aesCbcEncryptVec (h : RunsAes) : hypotheses_of% aes_cbc_encrypt_vec_spec := by
  obtain ⟨k, hk⟩ := modeKey h
  exact ⟨h, .AES_128, keyBytes, ⟨k, 16#usize⟩, hk, block, alloc.vec.Vec.new U8, by
    change 16 ≤ Usize.max / 2
    scalar_tac, trivial⟩

end rind.aarch64.witness
