module
public import Rind.HypothesisWitness
public import Rind.Aarch64.AesGcmAead
public import Rind.Aarch64.GcmKey
@[expose] public section

open Aeneas Aeneas.Std Result rind.vale rind.simd
namespace rind.aarch64.witness
open rind.aarch64.symmetric

private abbrev bytes (n : Usize) := (Array.repeat n 0#u8).to_slice
private abbrev key := bvs (bytes 16#usize).val
private abbrev nonce : aead.Nonce := ⟨Array.repeat 12#usize 0#u8⟩
private abbrev tag : aead.Tag := ⟨Array.repeat 16#usize 0#u8⟩
private abbrev iv : aead.gcm.Iv := ⟨bytes 12#usize⟩
private abbrev data : Slice U8 := bytes 16#usize
private abbrev buffer : alloc.vec.Vec U8 := ⟨data⟩

private abbrev kw := seqNat8ToSeqNat32LE key
private abbrev hashBlock := aesEncrypt .AES_128 kw (mkfour 0 0 0 0)
private abbrev zeroBlock := Array.repeat 16#usize 0#u8

-- Take both parts from the same successful setup, including the opaque CPU token.
private theorem prepared (h : RunsAesGcm) :
    ∃ hk t, HwKeyIs .AES_128 kw hk ∧ pmull.TableFor (polyLE hashBlock) t := by
  obtain ⟨_, hk, t, -, hh, -, ht, -⟩ := WP.spec_exists (aes_gcm_new_spec h .AES_128 data (Or.inl ⟨rfl, rfl⟩))
  exact ⟨hk, t, hh, ht⟩

theorem ghashTable (h : RunsAesGcm) : hypotheses_of% pmull.ghash_table_new_spec := by
  obtain ⟨⟨_, tok, ht⟩, o, ho⟩ := h
  exact ⟨0#u128, tok, ht, o, ho, trivial⟩

theorem ghashAdd (h : RunsAesGcm) : hypotheses_of% pmull.ghash_add_spec := by
  obtain ⟨_, t, -, ht⟩ := prepared h
  exact ⟨_, small_toPoly _, t, ht, 0, data, trivial⟩

theorem gcmCounterBlock : hypotheses_of% counter_block_eq :=
  ⟨0, Array.repeat 12#usize 0#u8, trivial⟩

theorem initialCounter (h : RunsAesGcm) : hypotheses_of% initial_counter_spec := by
  obtain ⟨_, t, -, ht⟩ := prepared h
  exact ⟨hashBlock, t, ht, data, by decide, trivial⟩

private theorem zeroCounter : loadBytes zeroBlock.val = reverseBytesQuad32 (mkfour 0 0 0 0) := by decide

theorem taggedFromShort (h : RunsAesGcm) : hypotheses_of% tagged_from_short_spec := by
  obtain ⟨hk, t, hh, ht⟩ := prepared h
  exact ⟨true, hk, .AES_128, kw, hh, t, ht, _, zeroBlock, zeroCounter, data, data, by decide, trivial⟩

theorem taggedSealShort (h : RunsAesGcm) : hypotheses_of% tagged_seal_short_spec := by
  obtain ⟨hk, t, hh, ht⟩ := prepared h
  exact ⟨hk, .AES_128, kw, hh, t, ht, Array.repeat 12#usize 0#u8, data, data, by decide, trivial⟩

theorem taggedOpenShort (h : RunsAesGcm) : hypotheses_of% tagged_open_short_spec := by
  obtain ⟨hk, t, hh, ht⟩ := prepared h
  exact ⟨hk, .AES_128, kw, hh, t, ht, Array.repeat 12#usize 0#u8, data, data, by decide, trivial⟩

theorem taggedFrom (h : RunsAesGcm) : hypotheses_of% long.tagged_from_spec := by
  obtain ⟨hk, t, hh, ht⟩ := prepared h
  exact ⟨true, hk, .AES_128, kw, hh, t, ht, _, zeroBlock, zeroCounter, data, data, by decide, trivial⟩

theorem taggedSeal (h : RunsAesGcm) : hypotheses_of% long.tagged_seal_spec := by
  obtain ⟨hk, t, hh, ht⟩ := prepared h
  exact ⟨hk, .AES_128, kw, hh, t, ht, Array.repeat 12#usize 0#u8, data, data, by decide, trivial⟩

theorem composedGcm (h : RunsAesGcm) : hypotheses_of% composed.composed_spec := by
  obtain ⟨hk, t, hh, ht⟩ := prepared h
  exact ⟨true, hk, .AES_128, kw, hh, _, small_toPoly _, t, ht, 0, _, zeroBlock, zeroCounter, data, trivial⟩

private theorem maxBuffer : 32 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> simp [h, U32.max_eq, U64.max_eq]

private theorem keyReady (h : RunsAesGcm) : ∃ k, KeyReady .AES_128 key k := by
  obtain ⟨r, hr⟩ := WP.spec_exists
    (aes_gcm_new h .AES_128 aead.AES_128_GCM (Or.inl ⟨rfl, rfl⟩) (bytes 16#usize))
  rw [ite_eq_left (by decide : (bytes 16#usize).length = 4 * nk .AES_128)] at hr
  obtain ⟨k, -, hk⟩ := hr
  exact ⟨k, hk⟩

theorem aesGcmNew (h : RunsAesGcm) : hypotheses_of% aes_gcm_new :=
  ⟨h, .AES_128, aead.AES_128_GCM, Or.inl ⟨rfl, rfl⟩, bytes 16#usize, trivial⟩

theorem aesGcmSeal (h : RunsAesGcm) : hypotheses_of% aes_gcm_seal := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨h.1.1, .AES_128, key, k, hk, nonce, data, data, trivial⟩

theorem aesGcmSealVec (h : RunsAesGcm) : hypotheses_of% aes_gcm_seal_append_tag_vec := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨h.1.1, .AES_128, key, k, hk, nonce, data, buffer, maxBuffer, trivial⟩

private theorem extendTag (ct tag : Slice U8) (hlen : ct.length = data.length) (htag : tag.length ≤ 16) :
    VecExtend.extend (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter U8) ⟨ct⟩ tag ⦃ _ => True ⦄ := by
  rw [vec_extend]
  unfold alloc.vec.Vec.extend_from_slice
  have hfit : (⟨ct⟩ : alloc.vec.Vec U8).length + tag.length ≤ Usize.max := by
    change ct.length + tag.length ≤ Usize.max
    rw [hlen]
    exact Nat.le_trans (Nat.add_le_add_left htag _) (maxBuffer)
  rw [dite_eq_left hfit]
  apply WP.spec_bind (List.clone_spec fun _ _ => rfl)
  intro _ _
  exact (WP.spec_ok _).2 trivial

theorem aesGcmAppend (h : RunsAesGcm) : hypotheses_of% aes_gcm_seal_append_tag := by
  obtain ⟨k, hk⟩ := keyReady h
  refine ⟨h.1.1, .AES_128, key, k, hk, nonce, data, alloc.vec.Vec U8, VecAsMut, VecExtend,
    buffer, data, fun s => ⟨s⟩, vec_as_mut buffer, fun _ => True, fun _ => trivial, ?_, trivial⟩
  intro ct tag _ hlen _
  exact extendTag ct tag.to_slice hlen (by simp [Slice.length])

theorem aesGcmOpenTag (h : RunsAesGcm) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% aes_gcm_open_separate_tag := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨h.1.1, held, .AES_128, key, k, hk, nonce, data, tag, data, trivial⟩

theorem aesGcmOpen (h : RunsAesGcm) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% aes_gcm_open := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨h.1.1, held, .AES_128, key, k, hk, nonce, data, bytes 32#usize, trivial⟩

theorem gcmNew (h : RunsAesGcm) : hypotheses_of% gcm_key_new :=
  ⟨h, cipher.AES_128, .AES_128, Or.inl ⟨rfl, rfl⟩, .Full, bytes 16#usize, trivial⟩

theorem gcmSeal (h : RunsAesGcm) : hypotheses_of% gcm_key_seal := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨h.1.1, .AES_128, key, ⟨k, .Full⟩, hk, iv, by decide, data, data, trivial⟩

theorem gcmAppend (h : RunsAesGcm) : hypotheses_of% gcm_key_seal_append_tag := by
  obtain ⟨k, hk⟩ := keyReady h
  refine ⟨h.1.1, .AES_128, key, ⟨k, .Full⟩, hk, iv, by decide, data, alloc.vec.Vec U8,
    VecAsMut, VecExtend, buffer, data, fun s => ⟨s⟩, vec_as_mut buffer,
    fun _ => True, fun _ => trivial, ?_, trivial⟩
  intro ct tag _ hlen _ htag
  refine extendTag ct tag hlen ?_
  have ht := congrArg List.length htag
  change (bvs tag.val).length = (List.take 16 _).length at ht
  rw [List.length_take] at ht
  simp only [bvs, List.length_map] at ht
  exact ht.trans_le (Nat.min_le_left ..)

theorem gcmOpenTag (h : RunsAesGcm) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% gcm_key_open_separate_tag := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨h.1.1, held, .AES_128, key, ⟨k, .Full⟩, hk, iv, by decide, data, data, data, trivial⟩

theorem gcmOpen (h : RunsAesGcm) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% gcm_key_open := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨h.1.1, held, .AES_128, key, ⟨k, .Full⟩, hk, iv, by decide, data, bytes 32#usize, trivial⟩

end rind.aarch64.witness
