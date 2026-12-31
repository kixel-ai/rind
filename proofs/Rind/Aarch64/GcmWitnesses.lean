module
public import Rind.HypothesisWitness
public import Rind.Aarch64.AesGcmApi
public import Rind.Aarch64.GcmKey
public import Rind.Aarch64.GcmSealer
@[expose] public section

open Aeneas Aeneas.Std Result rind.vale rind.simd
namespace rind.aarch64.witness
open rind.aarch64.aes rind.aarch64.symmetric

private abbrev bytes (n : Usize) := (Array.repeat n 0#u8).to_slice
private abbrev key := bvs (bytes 16#usize).val
private abbrev nonce : aead.Nonce := Array.repeat 12#usize 0#u8
private abbrev tag : aead.Tag := Array.repeat 16#usize 0#u8
private abbrev iv : aead.gcm.Iv := bytes 12#usize
private abbrev data : Slice U8 := bytes 16#usize
private abbrev buffer : alloc.vec.Vec U8 := ⟨data⟩

private abbrev kw := seqNat8ToSeqNat32LE key
private abbrev hashBlock := aesEncrypt .AES_128 kw (mkfour 0 0 0 0)
private abbrev zeroBlock := Array.repeat 16#usize 0#u8

/-- Building a PMULL table takes the hardware token and the SHA3 check. -/
def GcmHardware : Prop := RunsAesHw ∧ ∃ o, low.aarch64.cpu.HaveSha3.check = ok o

/-- General setup accepts either result of the crypto extension check. -/
def GcmChecks : Prop := RunsAes ∧ ∃ o, low.aarch64.cpu.HaveSha3.check = ok o

theorem GcmChecks.runs (h : GcmChecks) : RunsAesGcm := ⟨h.1, fun _ _ => h.2⟩

/-- The table is written out, so these witnesses assume no assembly call. -/
private theorem prepared (h : RunsAesHw) :
    ∃ hk t, HwKeyIs .AES_128 kw hk ∧ pmull.TableFor (polyLE hashBlock) t := by
  obtain ⟨_, k, _, hk⟩ := WP.spec_exists (expand_key128_spec h data rfl)
  obtain ⟨t, ht⟩ := pmull.table_exists (reverseBytesQuad32 hashBlock)
  exact ⟨.Aes128 k, t, ⟨rfl, hk⟩, ht⟩

theorem ghashTable (h : GcmHardware) : hypotheses_of% pmull.ghash_table_new_spec := by
  obtain ⟨⟨_, tok, ht⟩, o, ho⟩ := h
  exact ⟨0#u128, tok, ht, o, ho, trivial⟩

theorem gcmCounterBlock : hypotheses_of% counter_block_eq :=
  ⟨0, Array.repeat 12#usize 0#u8, trivial⟩

/-- A NEON table for the zero block's encryption, built without a CPU token. -/
private theorem neonTable : ∃ t, ghashNeon.pair t = rind.s2n.ghashTwist (reverseBytesQuad32 hashBlock) := by
  obtain ⟨t, ht⟩ := WP.spec_exists (ghashNeon.new_spec (storeBytes hashBlock))
  rw [blockBE, load_store] at ht
  exact ⟨t, ht⟩

/-- The NEON path's key and table. -/
private theorem neonPrepared : ∃ k t, vpaes.KeyIs .AES_128 kw k ∧
    ghashNeon.pair t = rind.s2n.ghashTwist (reverseBytesQuad32 hashBlock) := by
  obtain ⟨k, hk⟩ := WP.spec_exists (vpaes.new_spec .AES_128 data (by decide))
  obtain ⟨t, ht⟩ := neonTable
  exact ⟨k, t, hk, ht⟩

theorem ghashAdd : hypotheses_of% add_dispatch := by
  obtain ⟨t, ht⟩ := neonTable
  exact ⟨_, .Neon t, ⟨_, rfl, ht⟩, zeroBlock, data, by decide, trivial⟩

theorem initialCounter : hypotheses_of% initial_counter_spec := by
  obtain ⟨t, ht⟩ := neonTable
  exact ⟨hashBlock, .Neon t, ⟨_, rfl, ht⟩, data, by decide, trivial⟩

private theorem zeroCounter : loadBytes zeroBlock.val = reverseBytesQuad32 (mkfour 0 0 0 0) := by decide

theorem taggedFromShort (h : RunsAesHw) : hypotheses_of% tagged_from_short_spec := by
  obtain ⟨hk, t, hh, ht⟩ := prepared h
  exact ⟨true, hk, .AES_128, kw, hh, t, ht, _, zeroBlock, zeroCounter, data, data, by decide, trivial⟩

theorem taggedSealShort (h : RunsAesHw) : hypotheses_of% tagged_seal_short_spec := by
  obtain ⟨hk, t, hh, ht⟩ := prepared h
  exact ⟨hk, .AES_128, kw, hh, t, ht, Array.repeat 12#usize 0#u8, data, data, by decide, trivial⟩

theorem taggedOpenShort (h : RunsAesHw) : hypotheses_of% tagged_open_short_spec := by
  obtain ⟨hk, t, hh, ht⟩ := prepared h
  exact ⟨hk, .AES_128, kw, hh, t, ht, Array.repeat 12#usize 0#u8, data, data, by decide, trivial⟩

-- The composed NEON path binds the table to the same AES key without a CPU token.
theorem taggedFrom : hypotheses_of% long.tagged_from_spec := by
  obtain ⟨k, t, hk, ht⟩ := neonPrepared
  exact ⟨true, _, .AES_128, kw, _, .neon hk ht, _, zeroBlock, zeroCounter, data, data, by decide, by decide, trivial⟩

theorem taggedSeal : hypotheses_of% long.tagged_seal_spec := by
  obtain ⟨k, t, hk, ht⟩ := neonPrepared
  exact ⟨_, .AES_128, kw, _, .neon hk ht, Array.repeat 12#usize 0#u8, data, data, by decide, by decide, trivial⟩

theorem composedGcm : hypotheses_of% composed.composed_spec := by
  obtain ⟨k, t, hk, ht⟩ := neonPrepared
  exact ⟨true, .Vpaes k, .AES_128, kw, .inr ⟨k, rfl, hk⟩, _,
    .Neon t, ⟨_, rfl, ht⟩, zeroBlock, _, zeroBlock, zeroCounter, data, trivial⟩

private theorem maxBuffer : 32 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> simp [h, U32.max_eq, U64.max_eq]

private abbrev key128 : Std.Array U8 16#usize := Array.repeat 16#usize 0#u8
private abbrev parts : Slice (Slice U8) := (Array.repeat 2#usize data).to_slice

private theorem keyReady (h : GcmChecks) :
    ∃ k : mid.aes_gcm.AesGcm,
      KeyReady .AES_128 (bvs key128.val) k :=
  let ⟨k, hk⟩ := WP.spec_exists (aes_gcm_new h.runs .AES_128 key128)
  ⟨k, hk⟩

theorem aesGcmNew (h : GcmChecks) : hypotheses_of% aes_gcm_new :=
  ⟨h.runs, .AES_128, key128, trivial⟩

theorem aesGcmSealer (h : GcmChecks) : hypotheses_of% aes_gcm_sealer :=
  ⟨h.runs, .AES_128, key128, nonce, parts, [data], trivial⟩

theorem aesGcmSeal (h : GcmChecks) : hypotheses_of% aes_gcm_seal := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨_, h.1.1, .AES_128, _, k, hk, nonce, parts, data, trivial⟩

theorem aesGcmSealVec (h : GcmChecks) : hypotheses_of% aes_gcm_seal_append_tag_vec := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨_, h.1.1, .AES_128, _, k, hk, nonce, parts, buffer, maxBuffer, trivial⟩

/-- A `Vec` grows by the zeros of up to a whole tag. -/
private theorem grows (zeros : Slice U8) (hz : zeros.length ≤ 16) :
    VecExtend.extend (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter U8) buffer zeros ⦃ g =>
      ∃ grown back, VecAsMut.as_mut g = ok (grown, back) ∧ True ⦄ :=
  WP.spec_mono (vec_grow buffer zeros
    (Nat.le_trans (Nat.add_le_add_left hz _) (by first | exact maxBuffer | simpa [buffer, data, bytes, alloc.vec.Vec.length, Slice.length] using maxBuffer)))
    fun _ ⟨g, b, h, _⟩ => ⟨g, b, h, trivial⟩

theorem aesGcmAppend (h : GcmChecks) : hypotheses_of% aes_gcm_seal_append_tag := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨_, h.1.1, .AES_128, _, k, hk, nonce, parts, alloc.vec.Vec U8, VecAsMut, VecExtend,
    buffer, data, fun s => ⟨s⟩, vec_as_mut buffer, fun _ _ => True,
    fun zeros hz => grows zeros (by simp [Slice.length, hz]), trivial⟩

theorem aesGcmOpenTag (h : GcmChecks) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% aes_gcm_open_separate_tag := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨_, h.1.1, held, .AES_128, _, k, hk, nonce, parts, tag, data, trivial⟩

theorem aesGcmOpen (h : GcmChecks) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% aes_gcm_open := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨_, h.1.1, held, .AES_128, _, k, hk, nonce, parts, bytes 32#usize, trivial⟩

private abbrev J := aead.Aes128Gcm.Insts.RindAeadGcmAesGcmAlgorithmArrayU816State
private theorem gcm128 : GcmKeyAlgorithm J .AES_128 := aes_128_gcm

private theorem gcmReady (h : GcmChecks) :
    ∃ k : aead.gcm.Key aead.Aes128Gcm (Std.Array U8 16#usize) mid.gcm_sealer.State,
      KeyReady .AES_128 (bvs key128.val) k.key :=
  let ⟨k, hk⟩ := keyReady h
  ⟨⟨k, .Full⟩, hk⟩

theorem gcmNew (h : GcmChecks) : hypotheses_of% gcm_key_new :=
  ⟨_, _, _, _, h.runs, gcm128, key128, .Full, trivial⟩

theorem gcmSeal (h : GcmChecks) : hypotheses_of% gcm_key_seal := by
  obtain ⟨k, hk⟩ := gcmReady h
  exact ⟨_, _, _, _, h.1.1, gcm128, _, k, hk, iv, by decide, parts, data, trivial⟩

theorem gcmAppend (h : GcmChecks) : hypotheses_of% gcm_key_seal_append_tag := by
  obtain ⟨k, hk⟩ := gcmReady h
  exact ⟨_, _, _, _, h.1.1, gcm128, _, k, hk, iv, by decide, parts, alloc.vec.Vec U8, VecAsMut, VecExtend,
    buffer, data, fun s => ⟨s⟩, vec_as_mut buffer, fun _ _ => True,
    fun zeros hz => grows zeros (by simpa [Slice.length, hz] using tag_bytes_le _), trivial⟩

theorem gcmOpenTag (h : GcmChecks) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% gcm_key_open_separate_tag := by
  obtain ⟨k, hk⟩ := gcmReady h
  exact ⟨_, _, J, _, h.1.1, held, _, k, hk, iv, parts, data, data, trivial⟩

theorem gcmOpen (h : GcmChecks) (held : low.entry.Entry.assert_held = ok ()) :
    hypotheses_of% gcm_key_open := by
  obtain ⟨k, hk⟩ := gcmReady h
  exact ⟨_, _, J, _, h.1.1, held, _, k, hk, iv, parts, bytes 32#usize, trivial⟩

end rind.aarch64.witness
