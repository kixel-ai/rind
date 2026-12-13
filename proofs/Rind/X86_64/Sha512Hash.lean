module
public import Rind.X86_64.Sha512Context
public import Rind.X86_64.Sha
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! The SHA-512 family through the `Hash` trait. Signature algorithms
use this interface directly, independently of digest dispatch. -/

namespace rind.x86_64

theorem sha384_initial_spec :
    mid.sha2.Sha384Context.INITIAL ⦃ st => st.h.val = sha384Iv ∧ st.nblocks.val = 0 ⦄ := by
  simp [mid.sha2.Sha384Context.INITIAL, mid.sha2.Sha512State.with_h, sha384Iv]

theorem sha384_truncate_spec (a : Std.Array U8 64#usize) :
    mid.sha2.Sha384Context.truncate a ⦃ t => t.val = a.val.take 48 ⦄ := by
  have ha : (a.val).length = 64 := a.property
  simp [mid.sha2.Sha384Context.truncate, core.slice.Slice.first_chunk, lift, Array.to_slice, ha,
    core.option.Option.unwrap]

/-- Spec bytes as translated bytes, `bv`'s inverse. -/
def ofBv (l : List Byte) : List U8 := l.map (@UScalar.mk UScalarTy.U8)

theorem ofBv_bv (l : List U8) : ofBv (bv l) = l := by
  induction l <;> simp_all [ofBv, bv]

/-- SHA-512 over spec bytes, as `HashSpec` takes a hash. -/
def sha512Bytes (m : List Byte) : List Byte := bv (sha512 (ofBv m))

/-- SHA-384 over spec bytes, as `HashSpec` takes a hash. -/
def sha384Bytes (m : List Byte) : List Byte := bv (sha384 (ofBv m))

theorem absorbed_initial (iv : List U64) (s : mid.sha2.Sha512State) (hh : s.h.val = iv)
    (hn : s.nblocks.val = 0) : Sha512Absorbed iv [] s := by
  simp [Sha512Absorbed, hh, hn]

theorem absorbed_update_blocks_spec (h : RunsSha512) (iv : List U64) (P : List U8)
    (s : mid.sha2.Sha512State) (b : Slice U8) (hs : Sha512Absorbed iv P s)
    (hb : b.length % 128 = 0) (hm : P.length + b.length ≤ maxInput) :
    mid.sha2.Sha512State.Insts.RindLowGenericBlockwiseUpdateBlocks.update_blocks s b ⦃ s' =>
      Sha512Absorbed iv (P ++ b.val) s' ⦄ := by
  obtain ⟨hh, hn⟩ := hs
  unfold maxInput at hm
  simp only [U64.max_eq, Slice.length] at hm hb
  apply WP.spec_mono (update_blocks_spec h s b hb (by simp only [Slice.length]; omega))
  rintro s' ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · rw [h1, hh, compress_append _ _ _ (by omega)]
  · rw [h2]; simp only [Slice.length, List.length_append]; omega

theorem absorbed_finish_with_spec (h : RunsSha512) (iv : List U64) (P : List U8)
    (s : mid.sha2.Sha512State) (m : Slice U8) (hs : Sha512Absorbed iv P s) :
    mid.sha2.Sha512State.finish_with s m ⦃ r => r.val = sha512Words iv (P ++ m.val) ⦄ := by
  obtain ⟨hh, hn⟩ := hs
  have hP : P.length % 128 = 0 := by omega
  apply WP.spec_mono (finish_with_spec h s m)
  intro r hr
  rw [hr, hh, hn, ← compress_append _ _ _ hP, ← pad_append _ _ hP, sha512Words]

theorem sha512_state_clone_spec (s : mid.sha2.Sha512State) :
    mid.sha2.Sha512State.Insts.CoreCloneClone.clone s ⦃ s' => s' = s ⦄ := by
  simp [mid.sha2.Sha512State.Insts.CoreCloneClone.clone]

theorem absorbed_clone_spec (iv : List U64) (P : List U8) (s : mid.sha2.Sha512State)
    (hs : Sha512Absorbed iv P s) :
    mid.sha2.Sha512State.Insts.CoreCloneClone.clone s ⦃ s' => Sha512Absorbed iv P s' ⦄ :=
  WP.spec_mono (sha512_state_clone_spec s) fun _ h => h ▸ hs

theorem absorbed_resume_spec (iv : List U64) (P : List U8) (s : mid.sha2.Sha512State)
    (hs : Sha512Absorbed iv P s) :
    mid.sha2.Sha512Context.resume s ⦃ c => Hashed iv c P ⦄ := by
  obtain ⟨hh, hn⟩ := hs
  simp [mid.sha2.Sha512Context.resume, low.generic.blockwise.Blockwise.new, Hashed, Buffered, Sha512Absorbed, hh, hn]

theorem maxInput_lt (n : Nat) (h : n ≤ maxInput) : n < 2 ^ 64 := by
  unfold maxInput at h; simp only [U64.max_eq] at h; omega

-- BEGIN sha512
/-- SHA-512's `Hash` impl computes FIPS 180-4's SHA-512, given the block routine (`RunsSha512`). -/
theorem sha512_hashSpec (h : RunsSha512) :
    HashSpec high.hash.Sha512.Insts.RindHighHashHashSha512ContextSha512State sha512Bytes 128 64
      maxInput (Sha512Absorbed sha512Iv) (fun p c => Hashed sha512Iv c p) where
  out := ⟨by decide, by decide, by decide, by unfold maxInput; scalar_tac, fun m => by
    simp [sha512Bytes, bv, sha512, sha512Words_length sha512Iv rfl]⟩
  initial := by
    simp only [high.hash.Sha512.Insts.RindHighHashHashSha512ContextSha512State.initial]
    step with sha512_initial_spec as ⟨s, hh, hn⟩
    exact absorbed_initial _ s hh hn
  update_blocks := fun p s b hs hb hm => by
    simp only [high.hash.Sha512State.Insts.RindHighHashHashStateSha512Context.update_blocks]
    step with absorbed_update_blocks_spec h _ p s b hs hb hm as ⟨s', h'⟩
    exact h'
  finish_with := fun p s m hs _ => by
    simp only [high.hash.Sha512State.Insts.RindHighHashHashStateSha512Context.finish_with,
      high.hash.Sha512.Insts.RindHighHashHashSha512ContextSha512State.ALGORITHM, high.digest.SHA512]
    step with absorbed_finish_with_spec h _ p s m hs as ⟨r, hr⟩
    step as ⟨sl, hsl⟩
    apply WP.spec_mono (digest_new_spec _ sl (by rw [hsl]; simp [outLen]))
    rintro d ⟨hd1, hd2⟩
    refine ⟨by rw [hd1]; rfl, ?_⟩
    rw [hd2, hsl, Array.val_to_slice, hr, sha512Bytes, ofBv_bv, sha512]
  clone := fun p s hs => by
    simp only [high.hash.Sha512State.Insts.CoreCloneClone.clone]
    step with absorbed_clone_spec _ p s hs as ⟨s', h'⟩
    exact h'
  resume := fun p s hs => by
    simp only [high.hash.Sha512State.Insts.RindHighHashHashStateSha512Context.resume]
    step with absorbed_resume_spec _ p s hs as ⟨c, hc⟩
    exact hc
  update := fun p c b hc hm => by
    simp only [high.hash.Sha512Context.Insts.RindHighHashHashContext.update]
    step with context_update_spec h _ c p b hc (maxInput_lt _ hm) as ⟨c', h'⟩
    exact h'
  finish := fun p c hc _ => by
    simp only [high.hash.Sha512Context.Insts.RindHighHashHashContext.finish,
      high.hash.Sha512.Insts.RindHighHashHashSha512ContextSha512State.ALGORITHM, high.digest.SHA512]
    step with context_finish_spec h _ c p hc as ⟨r, hr⟩
    step as ⟨sl, hsl⟩
    apply WP.spec_mono (digest_new_spec _ sl (by rw [hsl]; simp [outLen]))
    rintro d ⟨hd1, hd2⟩
    refine ⟨by rw [hd1]; rfl, ?_⟩
    rw [hd2, hsl, Array.val_to_slice, hr, sha512Bytes, ofBv_bv, sha512]
  zeroed_block := by
    simp only [high.hash.Sha512.Insts.RindHighHashHashSha512ContextSha512State.zeroed_block,
      high.hash.HashBlock.new, mid.sha2.Sha512Context.BLOCK_SZ]
    simp
  hash_default := rfl
  cclone := fun p c hc => by
    simpa [high.hash.Sha512Context.Insts.CoreCloneClone.clone] using hc

-- END sha512

/-- SHA-384's `Hash` impl computes FIPS 180-4's SHA-384, given the block routine (`RunsSha512`). -/
theorem sha384_hashSpec (h : RunsSha512) :
    HashSpec high.hash.Sha384.Insts.RindHighHashHashSha384ContextSha384State sha384Bytes 128 48
      maxInput (Sha512Absorbed sha384Iv) (fun p c => Hashed sha384Iv c.inner p) where
  out := ⟨by decide, by decide, by decide, by unfold maxInput; scalar_tac, fun m => by
    simp [sha384Bytes, bv, sha384, sha512Words_length sha384Iv rfl]⟩
  initial := by
    simp only [high.hash.Sha384.Insts.RindHighHashHashSha384ContextSha384State.initial]
    step with sha384_initial_spec as ⟨s, hh, hn⟩
    exact absorbed_initial _ s hh hn
  update_blocks := fun p s b hs hb hm => by
    simp only [high.hash.Sha384State.Insts.RindHighHashHashStateSha384Context.update_blocks]
    step with absorbed_update_blocks_spec h _ p s b hs hb hm as ⟨s', h'⟩
    exact h'
  finish_with := fun p s m hs _ => by
    simp only [high.hash.Sha384State.Insts.RindHighHashHashStateSha384Context.finish_with,
      high.hash.Sha384.Insts.RindHighHashHashSha384ContextSha384State.ALGORITHM, high.digest.SHA384]
    step with absorbed_finish_with_spec h _ p s m hs as ⟨r, hr⟩
    step with sha384_truncate_spec as ⟨t, ht⟩
    step as ⟨sl, hsl⟩
    apply WP.spec_mono (digest_new_spec _ sl (by rw [hsl]; simp [outLen]))
    rintro d ⟨hd1, hd2⟩
    refine ⟨by rw [hd1]; rfl, ?_⟩
    rw [hd2, hsl, Array.val_to_slice, ht, hr, sha384Bytes, ofBv_bv, sha384]
  clone := fun p s hs => by
    simp only [high.hash.Sha384State.Insts.CoreCloneClone.clone]
    step with absorbed_clone_spec _ p s hs as ⟨s', h'⟩
    exact h'
  resume := fun p s hs => by
    simp only [high.hash.Sha384State.Insts.RindHighHashHashStateSha384Context.resume,
      mid.sha2.Sha384Context.resume]
    step with absorbed_resume_spec _ p s hs as ⟨c, hc⟩
    exact hc
  update := fun p c b hc hm => by
    simp only [high.hash.Sha384Context.Insts.RindHighHashHashContext.update,
      mid.sha2.Sha384Context.update]
    step with context_update_spec h _ c.inner p b hc (maxInput_lt _ hm) as ⟨c', h'⟩
    exact h'
  finish := fun p c hc _ => by
    simp only [high.hash.Sha384Context.Insts.RindHighHashHashContext.finish,
      mid.sha2.Sha384Context.finish,
      high.hash.Sha384.Insts.RindHighHashHashSha384ContextSha384State.ALGORITHM, high.digest.SHA384]
    step with context_finish_spec h _ c.inner p hc as ⟨r, hr⟩
    step with sha384_truncate_spec as ⟨t, ht⟩
    step as ⟨sl, hsl⟩
    apply WP.spec_mono (digest_new_spec _ sl (by rw [hsl]; simp [outLen]))
    rintro d ⟨hd1, hd2⟩
    refine ⟨by rw [hd1]; rfl, ?_⟩
    rw [hd2, hsl, Array.val_to_slice, ht, hr, sha384Bytes, ofBv_bv, sha384]
  zeroed_block := by
    simp only [high.hash.Sha384.Insts.RindHighHashHashSha384ContextSha384State.zeroed_block,
      high.hash.HashBlock.new, mid.sha2.Sha512Context.BLOCK_SZ]
    simp
  hash_default := rfl
  cclone := fun p c hc => by
    simpa [high.hash.Sha384Context.Insts.CoreCloneClone.clone] using hc

end rind.x86_64
