module
public import Rind.HypothesisWitness
public import Rind.X86_64.AesQuic
public import Rind.X86_64.AesGcmComposed
public import Rind.X86_64.GhashFold
public import Rind.X86_64.AesCtrStreamApi
public import Rind.X86_64.AesModesApi
public import Rind.X86_64.AesNohwCbc
public import Rind.X86_64.AesNohwKey
@[expose] public section

open Aeneas Aeneas.Std Result rind.vale rind.simd
namespace rind.x86_64.witness
open rind.x86_64.aes rind.x86_64.symmetric

private abbrev aesBytes := (Array.repeat 16#usize 0#u8).to_slice
private abbrev aesKey := Array.repeat 16#usize 0#u8
private abbrev keyBytes := bvs aesBytes.val
private abbrev block := Array.repeat 16#usize 0#u8
private abbrev blocks := (Array.repeat 1#usize block).to_slice

private theorem blockBound : 16 ≤ Usize.max / 2 := by scalar_tac

private abbrev keyWords := seqNat8ToSeqNat32LE keyBytes

-- Use the FIPS round keys directly. Cipher witnesses need no assumptions
-- about the CPU or the certificates used by the key constructor.
private theorem nohwKey :
    ∃ k, low.x86_64.aes_nohw.KeyIs .AES_128 keyWords k := by
  let words := List.ofFn fun i : Fin 60 => (⟨keyWord .AES_128 keyWords i.val⟩ : U32)
  refine ⟨{ words := .from words (by simp [words]), rounds := 10#usize }, rfl, ?_⟩
  intro i hi
  change i < 44 at hi
  have h : i < words.length := by simp [words]; omega
  simp only [Array.from_val]
  rw [getElem!_pos words i h]
  unfold words
  rw [List.getElem_ofFn]

theorem nohwNew : hypotheses_of% low.x86_64.aes_nohw.new_spec :=
  ⟨.AES_128, aesBytes, by decide, trivial⟩

theorem nohwEncrypt : hypotheses_of% low.x86_64.aes_nohw.KeyIs.encrypt := by
  obtain ⟨k, hk⟩ := nohwKey
  exact ⟨.AES_128, keyWords, k, hk, block, trivial⟩

theorem nohwDecrypt : hypotheses_of% low.x86_64.aes_nohw.KeyIs.decrypt := nohwEncrypt

theorem nohwCbcEncrypt : hypotheses_of% low.x86_64.aes_nohw.KeyIs.cbc_encrypt := by
  obtain ⟨k, hk⟩ := nohwKey
  exact ⟨.AES_128, keyBytes, k, hk, block, blocks, trivial⟩

theorem nohwCbcDecrypt : hypotheses_of% low.x86_64.aes_nohw.KeyIs.cbc_decrypt := nohwCbcEncrypt

theorem nohwCtr : hypotheses_of% nohw_ctr_apply_spec := by
  obtain ⟨k, hk⟩ := nohwKey
  exact ⟨.AES_128, keyBytes, k, hk, Array.repeat 12#usize 0#u8, 0#u32, aesBytes, by decide, trivial⟩

theorem gcmMulWide : hypotheses_of% gcm_mul64_wide_spec := ⟨1#u64, 1#u64, trivial⟩

theorem integerTable : hypotheses_of% integer.table_new_spec := ⟨block, trivial⟩

private theorem integerTableFor (h : BitVec 128) : ∃ t, integer.TableFor (toPoly h) t :=
  ⟨⟨⟨(skBV h >>> 64).setWidth 64⟩, ⟨(skBV h).setWidth 64⟩⟩,
    (congrArg toPoly (integer.halves_eq (skBV h))).trans (toPoly_skBV h)⟩

theorem integerGhash : hypotheses_of% integer.ghash_spec := by
  obtain ⟨t, ht⟩ := integerTableFor 0#128
  exact ⟨_, small_toPoly 0#128, t, ht, block, blocks, trivial⟩

-- Construct the table for AES of the zero block. Only the integer fold's
-- certificates are needed to supply the hash contract.
theorem composedTagged : hypotheses_of% composed_tagged_from := by
  obtain ⟨k, hk⟩ := nohwKey
  let h := reverseBytesQuad32 (aesEncrypt .AES_128 keyWords (mkfour 0 0 0 0))
  obtain ⟨t, ht⟩ := integerTableFor h
  exact ⟨true, .AES_128, keyWords, .Nohw k, .Nohw t, .sse2 hk,
    nohw_hashes (small_toPoly h) ht,
    mkfour 0 0 0 0, block, by decide, aesBytes, aesBytes, by decide, by decide, trivial⟩

private theorem modeKey : ∃ k, AesIs .AES_128 keyBytes k := by
  obtain ⟨k, hk⟩ := nohwKey
  exact ⟨.Nohw k, by decide, .inl ⟨k, rfl, hk⟩⟩

theorem aesNew (h : RunsAes) : hypotheses_of% aes_new :=
  ⟨h, .AES_128, (cipher.Aes128 : Type 0), (Std.Array U8 16#usize : Type 0),
    cipher.AES_128, aesKey, ⟨⟨aesBytes, rfl, by decide⟩, trivial⟩⟩

theorem aesHeaderNew (h : RunsAes) : hypotheses_of% aes_header_new :=
  ⟨h, false, Array.repeat 16#usize 0#u8, trivial⟩

theorem aesEncrypt (h : ∃ e, low.entry.Entry.new_secret = ok e) : hypotheses_of% aes_encrypt_block := by
  obtain ⟨k, hk⟩ := modeKey
  let k' : mid.aes.Aes cipher.Aes128 (Std.Array U8 16#usize) := { key := k, _algorithm := () }
  exact ⟨h, .AES_128, (cipher.Aes128 : Type 0), (Std.Array U8 16#usize : Type 0),
    cipher.AES_128, keyBytes, k', hk, block, trivial⟩

theorem aesHeaderMask (h : ∃ e, low.entry.Entry.new_secret = ok e) : hypotheses_of% aes_header_mask := by
  obtain ⟨k, hk⟩ := modeKey
  exact ⟨.AES_128, h, false, keyBytes, k, hk, block, trivial⟩

theorem aesModeNew (h : RunsAes) : hypotheses_of% expand_key_mode_spec :=
  ⟨h, .AES_128, aesBytes, by decide, trivial⟩

theorem aesModeDecNew (h : RunsAes) : hypotheses_of% dec_key_new_mode_spec :=
  aesModeNew h

theorem aesCtrNew (h : RunsAes) : hypotheses_of% aes_ctr_new_spec :=
  ⟨h, .AES_128, (cipher.Aes128 : Type 0), (Std.Array U8 16#usize : Type 0),
    cipher.AES_128, aesKey, 32#u8, ⟨aesBytes, rfl, by decide⟩, ⟨by decide, by decide⟩⟩

theorem aesCbcNew (h : RunsAes) : hypotheses_of% aes_cbc_encrypting_key_new_spec :=
  ⟨h, .AES_128, (cipher.Aes128 : Type 0), (Std.Array U8 16#usize : Type 0),
    cipher.AES_128, aesKey, ⟨⟨aesBytes, rfl, by decide⟩, trivial⟩⟩

theorem aesCbcDecNew (h : RunsAes) : hypotheses_of% aes_cbc_decrypting_key_new_spec :=
  aesCbcNew h

private theorem modeDecKey : ∃ k, AesDecIs .AES_128 keyBytes k := by
  obtain ⟨k, hk⟩ := nohwKey
  exact ⟨.Nohw k, by decide, .inl ⟨k, rfl, hk⟩⟩

theorem aesCtr :
    hypotheses_of% aes_ctr_apply_spec := by
  obtain ⟨k, hk⟩ := modeKey
  exact ⟨.AES_128, keyBytes, k, hk, Array.repeat 12#usize 0#u8, 0#u32, aesBytes, by decide, trivial⟩

theorem aesCbcEncrypt : hypotheses_of% aes_cbc_encrypt_spec := by
  obtain ⟨k, hk⟩ := modeKey
  exact ⟨.AES_128, keyBytes, k, hk, block, blocks, blockBound, trivial⟩

theorem aesCbcDecrypt :
    hypotheses_of% aes_cbc_decrypt_spec := by
  obtain ⟨k, hk⟩ := modeDecKey
  exact ⟨.AES_128, keyBytes, k, hk, block, blocks, blockBound, trivial⟩

theorem aesCtrApi (h : RunsAes) :
    hypotheses_of% aes_ctr_apply_keystream_spec := by
  obtain ⟨k, hk⟩ := modeKey
  let c : mid.aes.AesCtr cipher.Aes128 (Std.Array U8 16#usize) 32#u8 :=
    { key := k, _algorithm := () }
  exact ⟨h, .AES_128, (cipher.Aes128 : Type 0), (Std.Array U8 16#usize : Type 0),
    cipher.AES_128, keyBytes, 32, 32#u8, c, ⟨hk, by decide, by decide, rfl⟩, block, aesBytes, trivial⟩

theorem aesCtrStream (h : RunsAes) : hypotheses_of% aes_ctr_stream :=
  ctrStreamOf (aesCtrApi h)

theorem aesCtrStreamApply (h : RunsAes) : hypotheses_of% aes_ctr_stream_apply_spec :=
  ctrStreamApplyOf (aesCtrApi h)

theorem aesCbcEncryptBlocks (h : RunsAes) : hypotheses_of% aes_cbc_encrypt_blocks_spec := by
  obtain ⟨k, hk⟩ := modeKey
  let c : mid.aes_cbc.AesCbcEncryptingKey cipher.Aes128 (Std.Array U8 16#usize) :=
    { key := k, _algorithm := () }
  exact ⟨h, .AES_128, (cipher.Aes128 : Type 0), (Std.Array U8 16#usize : Type 0),
    cipher.AES_128, keyBytes, c, hk, block, aesBytes, blockBound, trivial⟩

theorem aesCbcDecryptBlocks (h : RunsAes) :
    hypotheses_of% aes_cbc_decrypt_blocks_spec := by
  obtain ⟨k, hk⟩ := modeDecKey
  let c : mid.aes_cbc.AesCbcDecryptingKey cipher.Aes128 (Std.Array U8 16#usize) :=
    { key := k, _algorithm := () }
  exact ⟨h, .AES_128, (cipher.Aes128 : Type 0), (Std.Array U8 16#usize : Type 0),
    cipher.AES_128, keyBytes, c, hk, block, aesBytes, blockBound, trivial⟩

theorem aesCbcDecryptApi (h : RunsAes) :
    hypotheses_of% aes_cbc_decrypting_key_decrypt_spec :=
  aesCbcDecryptBlocks h

theorem aesCbcEncryptVec (h : RunsAes) : hypotheses_of% aes_cbc_encrypt_vec_spec := by
  obtain ⟨k, hk⟩ := modeKey
  let c : mid.aes_cbc.AesCbcEncryptingKey cipher.Aes128 (Std.Array U8 16#usize) :=
    { key := k, _algorithm := () }
  exact ⟨h, .AES_128, (cipher.Aes128 : Type 0), (Std.Array U8 16#usize : Type 0),
    cipher.AES_128, keyBytes, c, hk, block, alloc.vec.Vec.new U8, blockBound, trivial⟩

end rind.x86_64.witness
