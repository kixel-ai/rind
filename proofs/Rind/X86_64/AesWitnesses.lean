module
public import Rind.HypothesisWitness
public import Rind.X86_64.AesCipher
public import Rind.X86_64.AesModesApi
@[expose] public section

open Aeneas Aeneas.Std Result rind.vale
namespace rind.x86_64.witness

private abbrev aesBytes := (Array.repeat 16#usize 0#u8).to_slice
private abbrev keyBytes := bvs aesBytes.val
private abbrev block := Array.repeat 16#usize 0#u8
private abbrev blocks := (Array.repeat 1#usize block).to_slice

private theorem blockBound : 16 ≤ Usize.max := by scalar_tac

private theorem modeKey (h : RunsAesHw) :
    ∃ k, ModeKeyIs .AES_128 keyBytes k :=
  WP.spec_exists (expand_key_mode_spec h .AES_128 aesBytes (by decide))

theorem aesNew (h : RunsAesHw) : hypotheses_of% aes_new :=
  ⟨h, .AES_128, cipher.AES_128, rfl, aesBytes, trivial⟩

theorem aesHeaderNew (h : RunsAesHw) : hypotheses_of% aes_header_new :=
  ⟨h, .AES_128, aead.quic.AES_128, Or.inl ⟨rfl, rfl⟩, aesBytes, trivial⟩

private theorem aesKey (h : RunsAesHw) : ∃ k, AesIs .AES_128 keyBytes k := by
  obtain ⟨k, len, hwk, eq, hk⟩ := modeKey h
  exact ⟨k, len, hwk, eq, hk.1⟩

theorem aesEncrypt (h : RunsAesHw) : hypotheses_of% aes_encrypt_block := by
  obtain ⟨k, hk⟩ := aesKey h
  exact ⟨h.1, .AES_128, keyBytes, k, hk, block, trivial⟩

theorem aesHeaderMask (h : RunsAesHw) : hypotheses_of% aes_header_mask := by
  obtain ⟨k, hk⟩ := aesKey h
  exact ⟨h.1, .AES_128, keyBytes, k, hk, block, trivial⟩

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

theorem aesCtr (h : RunsAesHw) (hbuild : LinuxBuild) (hctr : RunsAwsLcCtr) :
    hypotheses_of% aes_ctr_apply_spec := by
  obtain ⟨k, hk⟩ := modeKey h
  exact ⟨.AES_128, keyBytes, k, hk, Array.repeat 12#usize 0#u8, 0#u32, aesBytes, hbuild, hctr, trivial⟩

theorem aesCbcEncrypt (h : RunsAesHw) (hbuild : LinuxBuild) : hypotheses_of% aes_cbc_encrypt_spec := by
  obtain ⟨k, hk⟩ := modeKey h
  exact ⟨.AES_128, keyBytes, k, hk, block, blocks, blockBound, hbuild, trivial⟩

theorem aesCbcDecrypt (h : RunsAesHw) (hbuild : LinuxBuild) (hcbc : RunsAwsLcCbc) :
    hypotheses_of% aes_cbc_decrypt_spec := by
  obtain ⟨k, hk⟩ := modeDecKey h
  exact ⟨.AES_128, keyBytes, k, hk, block, blocks, blockBound, hbuild, hcbc, trivial⟩

theorem aesCtrApi (h : RunsAesHw) (hbuild : LinuxBuild) (hctr : RunsAwsLcCtr) :
    hypotheses_of% aes_ctr_apply_keystream_spec := by
  obtain ⟨c, hc⟩ := WP.spec_exists (aes_ctr_new_spec h .AES_128 cipher.AES_128 rfl aesBytes 32#u8)
  have valid : aesBytes.length = 4 * nk .AES_128 ∧ 1 ≤ (32#u8).val ∧ (32#u8).val ≤ 128 := by decide
  rw [ite_eq_left valid] at hc
  obtain ⟨c, -, hc⟩ := hc
  exact ⟨h, hbuild, hctr, .AES_128, keyBytes, 32, c, hc, block, aesBytes, trivial⟩

theorem aesCbcEncryptBlocks (h : RunsAesHw) (hbuild : LinuxBuild) : hypotheses_of% aes_cbc_encrypt_blocks_spec := by
  obtain ⟨k, hk⟩ := modeKey h
  exact ⟨h, hbuild, .AES_128, keyBytes, ⟨k, 16#usize⟩, hk, block, aesBytes, trivial⟩

theorem aesCbcDecryptBlocks (h : RunsAesHw) (hbuild : LinuxBuild) (hcbc : RunsAwsLcCbc) :
    hypotheses_of% aes_cbc_decrypt_blocks_spec := by
  obtain ⟨k, hk⟩ := modeDecKey h
  exact ⟨h, hbuild, hcbc, .AES_128, keyBytes, ⟨k, 16#usize⟩, hk, block, aesBytes, trivial⟩

theorem aesCbcDecryptApi (h : RunsAesHw) (hbuild : LinuxBuild) (hcbc : RunsAwsLcCbc) :
    hypotheses_of% aes_cbc_decrypting_key_decrypt_spec :=
  aesCbcDecryptBlocks h hbuild hcbc

theorem aesCbcEncryptVec (h : RunsAesHw) (hbuild : LinuxBuild) : hypotheses_of% aes_cbc_encrypt_vec_spec := by
  obtain ⟨k, hk⟩ := modeKey h
  exact ⟨h, hbuild, .AES_128, keyBytes, ⟨k, 16#usize⟩, hk, block, alloc.vec.Vec.new U8, blockBound, trivial⟩

end rind.x86_64.witness
