module
public import Rind.HypothesisWitness
public import Rind.Aarch64.AesCipher
public import Rind.Aarch64.AesModesApi
@[expose] public section

open Aeneas Aeneas.Std Result rind.vale
namespace rind.aarch64.witness

private abbrev aesBytes := (Array.repeat 16#usize 0#u8).to_slice
private abbrev keyBytes := bvs aesBytes.val
private abbrev block := Array.repeat 16#usize 0#u8
private abbrev empty := (Array.repeat 0#usize 0#u8).to_slice

private theorem modeKey (h : RunsAesHw) :
    ∃ k, ModeKeyIs .AES_128 keyBytes k :=
  WP.spec_exists (expand_key_mode_spec h .AES_128 aesBytes (by decide))

theorem aesModeNew (h : RunsAesHw) : hypotheses_of% expand_key_mode_spec :=
  ⟨h, .AES_128, aesBytes, by decide, trivial⟩

theorem aesModeDecNew (h : RunsAesHw) : hypotheses_of% dec_key_new_mode_spec :=
  aesModeNew h

theorem aesCtrNew (h : RunsAesHw) : hypotheses_of% aes_ctr_new_spec :=
  ⟨h, .AES_128, cipher.AES_128, rfl, aesBytes, 32#u8, trivial⟩

theorem aesCbcNew (h : RunsAesHw) : hypotheses_of% aes_cbc_encrypting_key_new_spec :=
  ⟨h, .AES_128, cipher.AES_128, rfl, aesBytes, trivial⟩

theorem aesCbcDecNew (h : RunsAesHw) : hypotheses_of% aes_cbc_decrypting_key_new_spec :=
  aesCbcNew h

private theorem modeDecKey (h : RunsAesHw) :
    ∃ k, ModeDecKeyIs .AES_128 keyBytes k :=
  WP.spec_exists (dec_key_new_mode_spec h .AES_128 aesBytes (by decide))

theorem aesCtr (h : RunsAesHw) : hypotheses_of% aes_ctr_apply_spec := by
  obtain ⟨k, hk⟩ := modeKey h
  exact ⟨.AES_128, keyBytes, k, hk, Array.repeat 12#usize 0#u8, 0#u32, empty, trivial⟩

theorem aesCbcEncrypt (h : RunsAesHw) : hypotheses_of% aes_cbc_encrypt_spec := by
  obtain ⟨k, hk⟩ := modeKey h
  exact ⟨.AES_128, keyBytes, k, hk, block, (Array.repeat 0#usize block).to_slice, trivial⟩

theorem aesCbcDecrypt (h : RunsAesHw) : hypotheses_of% aes_cbc_decrypt_spec := by
  obtain ⟨k, hk⟩ := modeDecKey h
  exact ⟨.AES_128, keyBytes, k, hk, block, (Array.repeat 0#usize block).to_slice, trivial⟩

theorem aesCtrApi (h : RunsAesHw) : hypotheses_of% aes_ctr_apply_keystream_spec := by
  obtain ⟨c, hc⟩ := WP.spec_exists (aes_ctr_new_spec h .AES_128 cipher.AES_128 rfl aesBytes 32#u8)
  have valid : aesBytes.length = 4 * nk .AES_128 ∧ 1 ≤ (32#u8).val ∧ (32#u8).val ≤ 128 := by decide
  rw [ite_eq_left valid] at hc
  obtain ⟨c, -, hc⟩ := hc
  exact ⟨h, trivial, trivial, .AES_128, keyBytes, 32, c, hc, block, empty, trivial⟩

theorem aesCbcEncryptBlocks (h : RunsAesHw) : hypotheses_of% aes_cbc_encrypt_blocks_spec := by
  obtain ⟨k, hk⟩ := modeKey h
  exact ⟨h, trivial, .AES_128, keyBytes, ⟨k, 16#usize⟩, hk, block, empty, trivial⟩

theorem aesCbcDecryptBlocks (h : RunsAesHw) : hypotheses_of% aes_cbc_decrypt_blocks_spec := by
  obtain ⟨k, hk⟩ := modeDecKey h
  exact ⟨h, trivial, trivial, .AES_128, keyBytes, ⟨k, 16#usize⟩, hk, block, empty, trivial⟩

theorem aesCbcDecryptApi (h : RunsAesHw) : hypotheses_of% aes_cbc_decrypting_key_decrypt_spec :=
  aesCbcDecryptBlocks h

theorem aesCbcEncryptVec (h : RunsAesHw) : hypotheses_of% aes_cbc_encrypt_vec_spec := by
  obtain ⟨k, hk⟩ := modeKey h
  exact ⟨h, trivial, .AES_128, keyBytes, ⟨k, 16#usize⟩, hk, block, alloc.vec.Vec.new U8, by
    change 16 ≤ Usize.max
    scalar_tac, trivial⟩

end rind.aarch64.witness
