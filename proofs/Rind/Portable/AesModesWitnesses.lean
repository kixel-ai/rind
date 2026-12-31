module
public import Rind.Portable.AesScheduleWitnesses
public import Rind.Portable.AesCtrStreamApi
public import Rind.Portable.AesModesApi
@[expose] public section

/-!
Inputs that meet the hypotheses of the AES block, CTR and CBC theorems over the bitsliced keys.
`admin/prove` copies this module for the MCUs.
-/

open Aeneas Aeneas.Std Result rind.vale rind.simd
namespace rind.portable.aes.witness

private abbrev block := Array.repeat 16#usize 0#u8
private abbrev bytes := block.to_slice
private abbrev keyBytes := block
private abbrev key := bvs bytes.val
private abbrev blocks := (Array.repeat 1#usize block).to_slice

private theorem bound : 16 ≤ Usize.max / 2 := by scalar_tac

private theorem encKey : ∃ k, AesIs .AES_128 key k := rind.portable.witness.schedule.zeroKey

private theorem decKey : ∃ k, AesDecIs .AES_128 key k := encKey

theorem expandKey (h : RunsAes) : hypotheses_of% expand_key_mode_spec :=
  ⟨h, .AES_128, bytes, by decide, trivial⟩

theorem decKeyNew (h : RunsAes) : hypotheses_of% dec_key_new_mode_spec := expandKey h

theorem aesNew (h : RunsAes) : hypotheses_of% aes_new :=
  ⟨h, .AES_128, (cipher.Aes128 : Type 0), (Std.Array U8 16#usize : Type 0),
    cipher.AES_128, keyBytes, ⟨⟨bytes, rfl, by decide⟩, trivial⟩⟩

theorem aesEncrypt (h : ∃ e, low.entry.Entry.new_secret = ok e) : hypotheses_of% aes_encrypt_block := by
  obtain ⟨k, hk⟩ := encKey
  let k' : mid.aes.Aes cipher.Aes128 (Std.Array U8 16#usize) := { key := k, _algorithm := () }
  exact ⟨h, .AES_128, (cipher.Aes128 : Type 0), (Std.Array U8 16#usize : Type 0),
    cipher.AES_128, key, k', hk, block, trivial⟩

theorem ctrApply : hypotheses_of% aes_ctr_apply_spec := by
  obtain ⟨k, hk⟩ := encKey
  exact ⟨.AES_128, key, k, hk, Array.repeat 12#usize 0#u8, 0#u32, bytes, trivial⟩

theorem cbcEncrypt : hypotheses_of% aes_cbc_encrypt_spec := by
  obtain ⟨k, hk⟩ := encKey
  exact ⟨.AES_128, key, k, hk, block, blocks, trivial⟩

theorem cbcDecrypt : hypotheses_of% aes_cbc_decrypt_spec := by
  obtain ⟨k, hk⟩ := decKey
  exact ⟨.AES_128, key, k, hk, block, blocks, trivial⟩

theorem ctrNew (h : RunsAes) : hypotheses_of% aes_ctr_new_spec :=
  ⟨h, .AES_128, (cipher.Aes128 : Type 0), (Std.Array U8 16#usize : Type 0),
    cipher.AES_128, keyBytes, 32#u8,
    (⟨bytes, rfl, by decide⟩ : ∃ s : Slice U8,
      cipher.AES_128.coreconvertAsRefSelf_KeyBytesSliceU8Inst.as_ref keyBytes = Result.ok s ∧
      s.length = 16), by decide⟩

theorem ctrApi (h : RunsAes) : hypotheses_of% aes_ctr_apply_keystream_spec := by
  obtain ⟨k, hk⟩ := encKey
  let c : mid.aes.AesCtr cipher.Aes128 (Std.Array U8 16#usize) 32#u8 :=
    { key := k, _algorithm := () }
  exact ⟨h, .AES_128, (cipher.Aes128 : Type 0), (Std.Array U8 16#usize : Type 0),
    cipher.AES_128, key, 32, 32#u8, c, ⟨hk, by decide, by decide, rfl⟩, block, bytes, trivial⟩

theorem ctrStream (h : RunsAes) : hypotheses_of% aes_ctr_stream :=
  ctrStreamOf (ctrApi h)

theorem ctrStreamApply (h : RunsAes) : hypotheses_of% aes_ctr_stream_apply_spec :=
  ctrStreamApplyOf (ctrApi h)

theorem cbcEncNew (h : RunsAes) : hypotheses_of% aes_cbc_encrypting_key_new_spec :=
  ⟨h, .AES_128, (cipher.Aes128 : Type 0), (Std.Array U8 16#usize : Type 0),
    cipher.AES_128, keyBytes, ⟨⟨bytes, rfl, by decide⟩, trivial⟩⟩

theorem cbcDecNew (h : RunsAes) : hypotheses_of% aes_cbc_decrypting_key_new_spec := cbcEncNew h

theorem cbcEncryptBlocks (h : RunsAes) : hypotheses_of% aes_cbc_encrypt_blocks_spec := by
  obtain ⟨k, hk⟩ := encKey
  let c : mid.aes_cbc.AesCbcEncryptingKey cipher.Aes128 (Std.Array U8 16#usize) :=
    { key := k, _algorithm := () }
  exact ⟨h, .AES_128, (cipher.Aes128 : Type 0), (Std.Array U8 16#usize : Type 0),
    cipher.AES_128, key, c, hk, block, bytes, bound, trivial⟩

theorem cbcDecryptBlocks (h : RunsAes) : hypotheses_of% aes_cbc_decrypt_blocks_spec := by
  obtain ⟨k, hk⟩ := decKey
  let c : mid.aes_cbc.AesCbcDecryptingKey cipher.Aes128 (Std.Array U8 16#usize) :=
    { key := k, _algorithm := () }
  exact ⟨h, .AES_128, (cipher.Aes128 : Type 0), (Std.Array U8 16#usize : Type 0),
    cipher.AES_128, key, c, hk, block, bytes, bound, trivial⟩

theorem cbcDecryptApi (h : RunsAes) : hypotheses_of% aes_cbc_decrypting_key_decrypt_spec := cbcDecryptBlocks h

theorem cbcEncryptVec (h : RunsAes) : hypotheses_of% aes_cbc_encrypt_vec_spec := by
  obtain ⟨k, hk⟩ := encKey
  let c : mid.aes_cbc.AesCbcEncryptingKey cipher.Aes128 (Std.Array U8 16#usize) :=
    { key := k, _algorithm := () }
  exact ⟨h, .AES_128, (cipher.Aes128 : Type 0), (Std.Array U8 16#usize : Type 0),
    cipher.AES_128, key, c, hk, block, alloc.vec.Vec.new U8,
    by have := bound; show (16 : Nat) ≤ _; omega, trivial⟩

end rind.portable.aes.witness
