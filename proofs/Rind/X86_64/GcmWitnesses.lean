module
public import Rind.HypothesisWitness
public import Rind.X86_64.AesGcmApi
public import Rind.X86_64.GcmKey
public import Rind.X86_64.GcmSealer
@[expose] public section

open Aeneas Aeneas.Std Result rind.vale
namespace rind.x86_64.witness
open rind.x86_64.aes rind.x86_64.symmetric

private abbrev bytes (n : Usize) := (Array.repeat n 0#u8).to_slice
private abbrev nonce : aead.Nonce := Array.repeat 12#usize 0#u8
private abbrev tag : aead.Tag := Array.repeat 16#usize 0#u8
private abbrev iv : aead.gcm.Iv := bytes 12#usize
private abbrev data : Slice U8 := bytes 16#usize
private abbrev buffer : alloc.vec.Vec U8 := ⟨data⟩

private theorem maxBuffer : 32 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> simp [h, U32.max_eq, U64.max_eq]

def runsVaes : Prop :=
  ∃ t, low.x86_64.cpu.HaveVaesAvx2ForAesGcm.check = ok (some t)

theorem vaesNew (h : runsVaes) : hypotheses_of% vaes_new_eq := by
  obtain ⟨t, _⟩ := h
  exact ⟨0#u128, .Avx2 t, trivial⟩

theorem vaesPowers (h : runsVaes) : hypotheses_of% low_powers_eq := by
  obtain ⟨t, _⟩ := h
  exact ⟨initialized 0#u128 (.Avx2 t), trivial⟩

theorem aesGcmNewSse2 (he : ∃ e, low.entry.Entry.new_secret = ok e) (hs : AesSse2Checks) :
    hypotheses_of% aes_gcm_new_sse2 :=
  ⟨he, hs, .AES_128, data, .inl ⟨rfl, rfl⟩, trivial⟩

theorem aesGcmNewSsse3 (he : ∃ e, low.entry.Entry.new_secret = ok e) (hs : AesSsse3Checks) :
    hypotheses_of% aes_gcm_new_ssse3 :=
  ⟨he, hs, .AES_128, data, .inl ⟨rfl, rfl⟩, trivial⟩

private abbrev key128 : Std.Array U8 16#usize := Array.repeat 16#usize 0#u8
private abbrev parts : Slice (Slice U8) := (Array.repeat 2#usize data).to_slice

private theorem keyReady (h : RunsClmulAesGcm) :
    ∃ k : mid.aes_gcm.AesGcm,
      KeyReady .AES_128 (bvs key128.val) k := by
  -- `aes_gcm_new` would also assume the other tiers' assembly.
  have hni := h.aesNi
  obtain ⟨_, hwk, rfl, hkey, hr⟩ := WP.spec_exists (expand_hw_mode_spec hni .AES_128 key128.to_slice rfl)
  obtain ⟨hw, _⟩ := h.2.1
  obtain ⟨t, _, ht⟩ := clmul_new_spec (core.num.U128.from_be_bytes
    (simd.storeBytes (aesEncrypt .AES_128 (seqNat8ToSeqNat32LE (bvs key128.to_slice.val)) (mkfour 0 0 0 0)))) hw
  rw [from_be_bytes_store] at ht
  exact ⟨⟨.Hw hwk, .Clmul t⟩, by decide,
    .inl ⟨hwk, t.powers, rfl, hkey, .inl rfl, ht, fun _ h => by cases h⟩, by decide, .inr (.inr ⟨hwk, rfl, hkey, hr⟩)⟩

theorem aesGcmNew (h : RunsClmulAesGcm) : hypotheses_of% aes_gcm_new :=
  ⟨Or.inr (Or.inl h), .AES_128, key128, trivial⟩

theorem aesGcmSealer (h : RunsClmulAesGcm) : hypotheses_of% aes_gcm_sealer :=
  ⟨Or.inr (Or.inl h), .AES_128, key128, nonce, parts, [data], trivial⟩

theorem aesGcmSeal (h : RunsClmulAesGcm) : hypotheses_of% aes_gcm_seal := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨_, h.1, .AES_128, _, k, hk, nonce, parts, data, trivial⟩

theorem aesGcmSealVec (h : RunsClmulAesGcm) : hypotheses_of% aes_gcm_seal_append_tag_vec := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨_, h.1, .AES_128, _, k, hk, nonce, parts, buffer, maxBuffer, trivial⟩

/-- A `Vec` grows by the zeros of up to a whole tag. -/
private theorem grows (zeros : Slice U8) (hz : zeros.length ≤ 16) :
    VecExtend.extend (SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter U8) buffer zeros ⦃ g =>
      ∃ grown back, VecAsMut.as_mut g = ok (grown, back) ∧ True ⦄ :=
  WP.spec_mono (vec_grow buffer zeros
    (Nat.le_trans (Nat.add_le_add_left hz _) maxBuffer))
    fun _ ⟨g, b, h, _⟩ => ⟨g, b, h, trivial⟩

theorem aesGcmAppend (h : RunsClmulAesGcm) : hypotheses_of% aes_gcm_seal_append_tag := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨_, h.1, .AES_128, _, k, hk, nonce, parts, alloc.vec.Vec U8, VecAsMut, VecExtend,
    buffer, data, fun s => ⟨s⟩, vec_as_mut buffer, fun _ _ => True,
    fun zeros hz => grows zeros (by simp [Slice.length, hz]), trivial⟩

theorem aesGcmOpenTag (h : RunsClmulAesGcm) : hypotheses_of% aes_gcm_open_separate_tag := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨_, h.1, h.2.2.2.2.2.2, .AES_128, _, k, hk, nonce, parts, tag, data, trivial⟩

theorem aesGcmOpen (h : RunsClmulAesGcm) : hypotheses_of% aes_gcm_open := by
  obtain ⟨k, hk⟩ := keyReady h
  exact ⟨_, h.1, h.2.2.2.2.2.2, .AES_128, _, k, hk, nonce, parts, bytes 32#usize, trivial⟩

private abbrev J := aead.Aes128Gcm.Insts.RindAeadGcmAesGcmAlgorithmArrayU816State
private theorem gcm128 : GcmKeyAlgorithm J .AES_128 := aes_128_gcm

private theorem gcmReady (h : RunsClmulAesGcm) :
    ∃ k : aead.gcm.Key aead.Aes128Gcm (Std.Array U8 16#usize) mid.gcm_sealer.State,
      KeyReady .AES_128 (bvs key128.val) k.key :=
  let ⟨k, hk⟩ := keyReady h
  ⟨⟨k, .Full⟩, hk⟩

theorem gcmNew (h : RunsClmulAesGcm) : hypotheses_of% gcm_key_new :=
  ⟨_, _, _, _, Or.inr (Or.inl h), gcm128, key128, .Full, trivial⟩

theorem gcmSeal (h : RunsClmulAesGcm) : hypotheses_of% gcm_key_seal := by
  obtain ⟨k, hk⟩ := gcmReady h
  exact ⟨_, _, _, _, h.1, gcm128, _, k, hk, iv, by decide, parts, data, trivial⟩

theorem gcmAppend (h : RunsClmulAesGcm) : hypotheses_of% gcm_key_seal_append_tag := by
  obtain ⟨k, hk⟩ := gcmReady h
  exact ⟨_, _, _, _, h.1, gcm128, _, k, hk, iv, by decide, parts, alloc.vec.Vec U8, VecAsMut, VecExtend,
    buffer, data, fun s => ⟨s⟩, vec_as_mut buffer, fun _ _ => True,
    fun zeros hz => grows zeros (by simpa [Slice.length, hz] using tag_bytes_le _), trivial⟩

theorem gcmOpenTag (h : RunsClmulAesGcm) : hypotheses_of% gcm_key_open_separate_tag := by
  obtain ⟨k, hk⟩ := gcmReady h
  exact ⟨_, _, J, _, h.1, h.2.2.2.2.2.2, _, k, hk, iv, parts, data, data, trivial⟩

theorem gcmOpen (h : RunsClmulAesGcm) : hypotheses_of% gcm_key_open := by
  obtain ⟨k, hk⟩ := gcmReady h
  exact ⟨_, _, J, _, h.1, h.2.2.2.2.2.2, _, k, hk, iv, parts, bytes 32#usize, trivial⟩

end rind.x86_64.witness
