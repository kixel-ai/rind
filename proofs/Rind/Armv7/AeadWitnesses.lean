module
public import Rind.HypothesisWitness
public import Rind.Armv7.PanicFree
public import Rind.Armv7.ChaChaApiWitnesses
public import Rind.Armv7.GcmSealer
@[expose] public section
open rind.armv7.symmetric rind.armv7.aes rind.armv7.chacha20

open Aeneas Aeneas.Std Result rind.vale
namespace rind.armv7.witness

private abbrev data := (Array.repeat 16#usize 0#u8).to_slice
private abbrev nonce : aead.Nonce := Array.repeat 12#usize 0#u8
private abbrev tag : aead.Tag := Array.repeat 16#usize 0#u8
private abbrev iv : aead.gcm.Iv := (Array.repeat 12#usize 0#u8).to_slice
private abbrev key := bvs data.val
abbrev Held := low.entry.Entry.assert_held = ok ()

abbrev HwChecks := (∃ e, low.entry.Entry.new_secret = ok e) ∧
  ∃ t, low.arm.cpu.HaveCryptoExt.check = ok (some t)

-- One reachable hardware key suffices. Running the general constructor proof
-- would also assume the assembly contracts of the other dispatch paths.
private theorem gcmReady (h : HwChecks) : ∃ g, GcmReady .AES_128 (seqNat8ToSeqNat32LE key) g := by
  obtain ⟨t, -⟩ := h.2
  obtain ⟨a, ha⟩ := WP.spec_exists (hw_new_spec .AES_128 data (Or.inl ⟨rfl, rfl⟩) t)
  exact ⟨.Hw a, hw_partsFor .AES_128 _ a ha⟩

private theorem keyReady (h : HwChecks) :
    ∃ k : mid.aes_gcm.AesGcm,
      KeyReady .AES_128 key k :=
  let ⟨g, hg⟩ := gcmReady h
  ⟨g, rfl, hg⟩

/-- HPKE's witnesses need some ready key, not which. -/
theorem someKeyReady (h : HwChecks) : ∃ key k, KeyReady .AES_128 key k :=
  ⟨_, keyReady h⟩

private abbrev parts : Slice (Slice U8) := (Array.repeat 2#usize data).to_slice
private abbrev key128 : Std.Array U8 16#usize := Array.repeat 16#usize 0#u8
private abbrev buffer : alloc.vec.Vec U8 := ⟨data⟩

private theorem maxBuffer : 32 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> simp [h, U32.max_eq, U64.max_eq]

theorem aesGcmNewSpec (h : RunsAesGcm) : hypotheses_of% aes_gcm_new_spec :=
  ⟨h, .AES_128, data, .inl ⟨rfl, rfl⟩, trivial⟩

theorem aesGcmEncrypt (h : HwChecks) : hypotheses_of% aes_gcm_encrypt_spec := by
  obtain ⟨g, hg⟩ := gcmReady h
  exact ⟨h.1, .AES_128, _, g, hg, nonce, data, data, tag, by decide, trivial⟩

theorem aesGcmDecrypt (h : HwChecks) (held : Held) : hypotheses_of% aes_gcm_decrypt_spec := by
  obtain ⟨g, hg⟩ := gcmReady h
  exact ⟨h.1, held, .AES_128, _, g, hg, nonce, data, data, tag, by decide, trivial⟩

theorem aesGcmEncryptAny (h : HwChecks) : hypotheses_of% aes_gcm_encrypt_any_spec := by
  obtain ⟨g, hg⟩ := gcmReady h
  exact ⟨h.1, .AES_128, _, g, hg, data, data, data, data, by decide, by decide, by decide, trivial⟩

theorem aesGcmDecryptAny (h : HwChecks) (held : Held) : hypotheses_of% aes_gcm_decrypt_any_spec := by
  obtain ⟨g, hg⟩ := gcmReady h
  exact ⟨h.1, held, .AES_128, _, g, hg, data, data, data, data, by decide, by decide, by decide, trivial⟩

theorem aesGcmNew (h : RunsAesGcm) : hypotheses_of% aes_gcm_new :=
  ⟨h, .AES_128, key128, trivial⟩

private theorem partsLength : (joined parts).length < 2 ^ 32 := by decide

theorem aesGcmSealer (h : RunsAesGcm) : hypotheses_of% aes_gcm_sealer :=
  ⟨h, .AES_128, key128, nonce, parts, partsLength, [data], trivial⟩

theorem aesGcmSeal (h : HwChecks) : hypotheses_of% aes_gcm_seal := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨_, h.1, .AES_128, key, k, hk, nonce, parts, data, partsLength, by decide, trivial⟩

/-- A `Vec` grows by the zeros of up to a whole tag. -/
private theorem grows (zeros : Slice U8) (hz : zeros.length ≤ 16) :
    VecExtend.extend (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter U8) buffer zeros ⦃ g =>
      ∃ grown back, VecAsMut.as_mut g = ok (grown, back) ∧ True ⦄ :=
  WP.spec_mono (vec_grow buffer zeros
    (Nat.le_trans (Nat.add_le_add_left hz _) (by first | exact maxBuffer | simpa [buffer, data, alloc.vec.Vec.length, Slice.length] using maxBuffer)))
    fun _ ⟨g, b, h, _⟩ => ⟨g, b, h, trivial⟩

theorem aesGcmAppend (h : HwChecks) : hypotheses_of% aes_gcm_seal_append_tag := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨_, h.1, .AES_128, key, k, hk, nonce, parts, alloc.vec.Vec U8, VecAsMut, VecExtend,
    buffer, data, fun s => ⟨s⟩, vec_as_mut buffer, partsLength, by decide, fun _ _ => True,
    fun zeros hz => grows zeros (by simp [Slice.length, hz]), trivial⟩

theorem aesGcmAppendVec (h : HwChecks) : hypotheses_of% aes_gcm_seal_append_tag_vec := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨_, h.1, .AES_128, key, k, hk, nonce, parts, partsLength, buffer, by decide, trivial⟩

theorem aesGcmOpen (h : HwChecks) (held : Held) : hypotheses_of% aes_gcm_open_panic_free := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨_, h.1, held, .AES_128, key, k, hk, nonce, parts, data, partsLength, by decide, trivial⟩

theorem aesGcmOpenTag (h : HwChecks) (held : Held) :
    hypotheses_of% aes_gcm_open_separate_tag_panic_free := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨_, h.1, held, .AES_128, key, k, hk, nonce, parts, tag, data, partsLength, by decide, trivial⟩

private abbrev J := aead.Aes128Gcm.Insts.RindAeadGcmAesGcmAlgorithmArrayU816State
private theorem gcm128 : GcmKeyAlgorithm J .AES_128 := aes_128_gcm

private theorem customReady (h : HwChecks) :
    ∃ k : aead.gcm.Key aead.Aes128Gcm (Std.Array U8 16#usize) mid.gcm_sealer.State,
      KeyReady .AES_128 key k.key :=
  let ⟨k, hk⟩ := keyReady h
  ⟨⟨k, .Full⟩, hk⟩

theorem gcmNew (h : RunsAesGcm) : hypotheses_of% gcm_key_new :=
  ⟨_, _, _, _, h, gcm128, key128, .Full, trivial⟩

theorem gcmSeal (h : HwChecks) : hypotheses_of% gcm_key_seal := by
  obtain ⟨k, hk⟩ := customReady h
  exact ⟨_, _, _, _, h.1, gcm128, key, k, hk, iv, by decide, by decide, parts, data, partsLength, by decide, trivial⟩

theorem gcmAppend (h : HwChecks) : hypotheses_of% gcm_key_seal_append_tag := by
  obtain ⟨k, hk⟩ := customReady h
  exact ⟨_, _, _, _, h.1, gcm128, key, k, hk, iv, by decide, by decide, parts, alloc.vec.Vec U8, VecAsMut,
    VecExtend, buffer, data, fun s => ⟨s⟩, vec_as_mut buffer, partsLength, by decide, fun _ _ => True,
    fun zeros hz => grows zeros (by simpa [Slice.length, hz] using tag_bytes_le _), trivial⟩

theorem gcmOpen (h : HwChecks) (held : Held) : hypotheses_of% gcm_key_open_panic_free := by
  obtain ⟨k, hk⟩ := customReady h
  exact ⟨_, _, J, _, h.1, held, key, k, hk, iv, by decide, parts, data, partsLength, by decide, trivial⟩

theorem gcmOpenTag (h : HwChecks) (held : Held) :
    hypotheses_of% gcm_key_open_separate_tag_panic_free := by
  obtain ⟨k, hk⟩ := customReady h
  exact ⟨_, _, J, _, h.1, held, key, k, hk, iv, by decide, parts, data, data, partsLength, by decide,
    trivial⟩

/-! ChaCha20-Poly1305, from `ChaChaApiWitnesses`' witnesses over no bytes. -/

private abbrev none := (Array.repeat 0#usize 0#u8).to_slice
private abbrev noPart : Slice (Slice U8) := (Array.make 1#usize [none]).to_slice

theorem sealsAad (h : RunsCipher) : hypotheses_of% seals_aad :=
  ⟨h, noPart, 0, trivial⟩

theorem opensAad (h : RunsCipher) (held : Held) : hypotheses_of% opens_aad :=
  ⟨h, held, noPart, 0, trivial⟩

-- The one-part path alone: `seals_aad` also proves the parts' passes, whose
-- axioms no witness over one part needs.
private theorem sealsNone (h : RunsCipher) : EmptySeal :=
  ⟨h.1, fun _ key nonce inout hl _ => by
    obtain ⟨_, _, ho⟩ := h
    exact chacha20poly1305.seal_spec key nonce none inout ho
      (chacha20poly1305.macData_fits _ _ (by rw [hl]; decide))⟩

private theorem opensNone (h : RunsCipher) (held : Held) : EmptyOpen :=
  ⟨h.1, fun _ key nonce inout tag hl _ => by
    obtain ⟨_, _, ho⟩ := h
    exact WP.spec_mono (chacha20poly1305.open_spec held key nonce none inout tag ho
      (chacha20poly1305.macData_fits _ _ (by rw [hl]; decide)))
      fun _ h => ⟨h.1, h.2.1, fun _ => h.2.2⟩⟩

theorem chachaSeal (h : RunsCipher) : hypotheses_of% chacha20_poly1305_seal :=
  chachaSealOfEmpty (sealsNone h)

theorem chachaAppend (h : RunsCipher) : hypotheses_of% chacha20_poly1305_seal_append_tag :=
  chachaSealAppendTagOfEmpty (sealsNone h)

theorem chachaAppendVec (h : RunsCipher) : hypotheses_of% chacha20_poly1305_seal_append_tag_vec :=
  chachaSealVecOfEmpty (sealsNone h)

theorem chachaOpen (h : RunsCipher) (held : Held) : hypotheses_of% chacha20_poly1305_open_panic_free :=
  chachaOpenOfEmpty (opensNone h held)

theorem chachaOpenTag (h : RunsCipher) (held : Held) :
    hypotheses_of% chacha20_poly1305_open_separate_tag_panic_free :=
  chachaOpenTagOfEmpty (opensNone h held)

theorem randomAppend (h : RunsCipher) (hf : getrandom.Returns 24#usize) :
    hypotheses_of% randomized_nonce_key_seal_append_tag :=
  randomNonceAppendOfEmpty (sealsNone h) hf

theorem randomAppendVec (h : RunsCipher) (hf : getrandom.Returns 24#usize) :
    hypotheses_of% randomized_nonce_key_seal_append_tag_vec :=
  randomNonceSealOfEmpty (sealsNone h) hf

theorem randomSealTag (h : RunsCipher) (hf : getrandom.Returns 24#usize) :
    hypotheses_of% randomized_nonce_key_seal_separate_tag :=
  randomNonceSealTagOfEmpty (sealsNone h) hf

theorem randomNonceOpen (h : RunsCipher) (held : Held) : hypotheses_of% randomized_nonce_key_open_panic_free :=
  randomNonceOpenOfEmpty (opensNone h held)

end rind.armv7.witness
