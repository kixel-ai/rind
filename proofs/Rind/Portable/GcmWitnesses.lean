module
public import Rind.Portable.AesScheduleWitnesses
public import Rind.Portable.AesQuic
public import Rind.Portable.GcmPanicFree
public import Rind.Portable.GcmSealer
@[expose] public section

/-!
Inputs that meet the hypotheses of the AES-GCM and AES header-protection
theorems over the bitsliced keys. `admin/prove` copies this module for the MCUs.
-/

open Aeneas Aeneas.Std Result rind.vale
namespace rind.portable.witness.gcm
open rind.portable.aes rind.portable.symmetric

private abbrev data := (Array.repeat 16#usize 0#u8).to_slice
private abbrev nonce : aead.Nonce := Array.repeat 12#usize 0#u8
private abbrev tag : aead.Tag := Array.repeat 16#usize 0#u8
private abbrev iv : aead.gcm.Iv := (Array.repeat 12#usize 0#u8).to_slice
private abbrev key := bvs data.val
private abbrev buffer : alloc.vec.Vec U8 := ⟨data⟩
private abbrev parts : Slice (Slice U8) := (Array.repeat 2#usize data).to_slice
private abbrev key128 : Std.Array U8 16#usize := Array.repeat 16#usize 0#u8
abbrev Entry := ∃ e, low.entry.Entry.new_secret = ok e
abbrev Held := low.entry.Entry.assert_held = ok ()

-- Shift the hash key directly, so sealing and opening witnesses assume nothing about the constructor.
private theorem ready : ∃ g, GcmReady .AES_128 (seqNat8ToSeqNat32LE key) g := by
  obtain ⟨k, hk⟩ := rind.portable.witness.schedule.zeroKey
  let h := skBV (reverseBytesQuad32 (aesEncrypt .AES_128 (seqNat8ToSeqNat32LE key) (mkfour 0 0 0 0)))
  refine ⟨.Portable { key := k, table := ⟨⟨(h >>> 64).setWidth 64⟩, ⟨h.setWidth 64⟩⟩ }, hk, ?_⟩
  show toPoly ((h >>> 64).setWidth 64 ++ h.setWidth 64) = _
  rw [halves_eq, toPoly_skBV]
  rfl

private theorem keyReady :
    ∃ k : mid.aes_gcm.AesGcm,
      KeyReady .AES_128 key k := by
  obtain ⟨g, hg⟩ := ready
  exact ⟨g, rfl, hg⟩

private theorem maxBuffer : 32 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> simp [h, U32.max_eq, U64.max_eq]

/-! `mid::aes_gcm`. -/

theorem gcmNew (h : RunsAesGcm) : hypotheses_of% aes_gcm_new_spec :=
  ⟨h, .AES_128, data, .inl ⟨rfl, rfl⟩, trivial⟩

theorem gcmEncrypt (h : Entry) : hypotheses_of% aes_gcm_encrypt_spec := by
  obtain ⟨g, hg⟩ := ready
  exact ⟨h, .AES_128, _, g, hg, nonce, data, data, tag, trivial⟩

theorem gcmDecrypt (h : Entry) (held : Held) : hypotheses_of% aes_gcm_decrypt_spec := by
  obtain ⟨g, hg⟩ := ready
  exact ⟨h, held, .AES_128, _, g, hg, nonce, data, data, tag, trivial⟩

theorem gcmEncryptAny (h : Entry) : hypotheses_of% aes_gcm_encrypt_any_spec := by
  obtain ⟨g, hg⟩ := ready
  exact ⟨h, .AES_128, _, g, hg, data, data, data, data, by decide, trivial⟩

theorem gcmDecryptAny (h : Entry) (held : Held) : hypotheses_of% aes_gcm_decrypt_any_spec := by
  obtain ⟨g, hg⟩ := ready
  exact ⟨h, held, .AES_128, _, g, hg, data, data, data, data, by decide, trivial⟩

/-! `aead::Key`. -/

theorem keyNew (h : RunsAesGcm) : hypotheses_of% aes_gcm_new :=
  ⟨h, .AES_128, key128, trivial⟩

theorem keySealer (h : RunsAesGcm) : hypotheses_of% aes_gcm_sealer :=
  ⟨h, .AES_128, key128, nonce, parts, [data], trivial⟩

theorem keySeal (h : Entry) : hypotheses_of% aes_gcm_seal := by
  obtain ⟨k, hk⟩ := keyReady
  exact ⟨_, h, .AES_128, key, k, hk, nonce, parts, data, trivial⟩

/-- A `Vec` grows by the zeros of up to a whole tag. -/
private theorem grows (zeros : Slice U8) (hz : zeros.length ≤ 16) :
    VecExtend.extend (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter U8) buffer zeros ⦃ g =>
      ∃ grown back, VecAsMut.as_mut g = ok (grown, back) ∧ True ⦄ :=
  WP.spec_mono (vec_grow buffer zeros
    (Nat.le_trans (Nat.add_le_add_left hz _) (by first | exact maxBuffer | simpa [buffer, data, alloc.vec.Vec.length, Slice.length] using maxBuffer)))
    fun _ ⟨g, b, h, _⟩ => ⟨g, b, h, trivial⟩

theorem keyAppend (h : Entry) : hypotheses_of% aes_gcm_seal_append_tag := by
  obtain ⟨k, hk⟩ := keyReady
  exact ⟨_, h, .AES_128, key, k, hk, nonce, parts, alloc.vec.Vec U8, VecAsMut, VecExtend,
    buffer, data, fun s => ⟨s⟩, vec_as_mut buffer, fun _ _ => True,
    fun zeros hz => grows zeros (by simp [Slice.length, hz]), trivial⟩

theorem keyAppendVec (h : Entry) : hypotheses_of% aes_gcm_seal_append_tag_vec := by
  obtain ⟨k, hk⟩ := keyReady
  exact ⟨_, h, .AES_128, key, k, hk, nonce, parts, buffer,
    by have := maxBuffer; show (16 : Nat) + 16 ≤ _; omega, trivial⟩

theorem keyOpen (h : Entry) (held : Held) : hypotheses_of% aes_gcm_open_panic_free := by
  obtain ⟨k, hk⟩ := keyReady
  exact ⟨_, h, held, .AES_128, key, k, hk, nonce, parts, data, trivial⟩

theorem keyOpenTag (h : Entry) (held : Held) : hypotheses_of% aes_gcm_open_separate_tag_panic_free := by
  obtain ⟨k, hk⟩ := keyReady
  exact ⟨_, h, held, .AES_128, key, k, hk, nonce, parts, tag, data, trivial⟩

/-! `aead::gcm::Key`. -/

private abbrev J := aead.Aes128Gcm.Insts.RindAeadGcmAesGcmAlgorithmArrayU816State
private theorem gcm128 : GcmKeyAlgorithm J .AES_128 := aes_128_gcm

private theorem customReady :
    ∃ k : aead.gcm.Key aead.Aes128Gcm (Std.Array U8 16#usize) mid.gcm_sealer.State,
      KeyReady .AES_128 key k.key :=
  let ⟨k, hk⟩ := keyReady
  ⟨⟨k, .Full⟩, hk⟩

theorem customNew (h : RunsAesGcm) : hypotheses_of% gcm_key_new :=
  ⟨_, _, _, _, h, gcm128, key128, .Full, trivial⟩

theorem customSeal (h : Entry) : hypotheses_of% gcm_key_seal := by
  obtain ⟨k, hk⟩ := customReady
  exact ⟨_, _, _, _, h, gcm128, key, k, hk, iv, by decide, parts, data, trivial⟩

theorem customAppend (h : Entry) : hypotheses_of% gcm_key_seal_append_tag := by
  obtain ⟨k, hk⟩ := customReady
  exact ⟨_, _, _, _, h, gcm128, key, k, hk, iv, by decide, parts, alloc.vec.Vec U8, VecAsMut, VecExtend,
    buffer, data, fun s => ⟨s⟩, vec_as_mut buffer, fun _ _ => True,
    fun zeros hz => grows zeros (by simpa [Slice.length, hz] using tag_bytes_le _), trivial⟩

theorem customOpen (h : Entry) (held : Held) : hypotheses_of% gcm_key_open_panic_free := by
  obtain ⟨k, hk⟩ := customReady
  exact ⟨_, _, J, _, h, held, key, k, hk, iv, parts, data, trivial⟩

theorem customOpenTag (h : Entry) (held : Held) : hypotheses_of% gcm_key_open_separate_tag_panic_free := by
  obtain ⟨k, hk⟩ := customReady
  exact ⟨_, _, J, _, h, held, key, k, hk, iv, parts, data, data, trivial⟩

/-! `aead::quic`. -/

theorem headerNew (h : RunsAes) : hypotheses_of% aes_header_new :=
  ⟨h, false, key128, trivial⟩

theorem headerMask (h : Entry) : hypotheses_of% aes_header_mask := by
  obtain ⟨k, hk⟩ := rind.portable.witness.schedule.zeroKey
  exact ⟨.AES_128, h, false, key, k, hk, Array.repeat 16#usize 0#u8, trivial⟩

end rind.portable.witness.gcm
