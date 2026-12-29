module
public import Rind.X86_64.Sha512Context
public import Rind.X86_64.DigestApi
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# The SHA-512 family, proven from rind's digest API to the block routine's contract

`sha512_family_digest` and `sha512_family_context` state what the digest API
returns for SHA-384, SHA-512, and SHA-512/256, in terms of `Rind.Sha2`'s spec,
through the translated algorithm implementations and the
contexts `Rind.X86_64.Sha512Context` proves. `admin/prove` writes the
aarch64 proof from this file by renaming the target.
-/

namespace rind.x86_64

theorem sha384_initial_spec :
    mid.sha2.Sha384Context.INITIAL ⦃ st => st.h.val = sha384Iv ∧ st.nblocks.val = 0 ⦄ := by
  simp [mid.sha2.Sha384Context.INITIAL, mid.sha2.Sha512State.with_h]
  rfl

theorem sha512_256_initial_spec :
    mid.sha2.Sha512_256Context.INITIAL ⦃ st => st.h.val = sha512_256Iv ∧ st.nblocks.val = 0 ⦄ := by
  simp [mid.sha2.Sha512_256Context.INITIAL, mid.sha2.Sha512State.with_h]
  rfl

theorem sha384_truncate_spec (a : Std.Array U8 64#usize) :
    mid.sha2.Sha384Context.truncate a ⦃ t => t.val = a.val.take 48 ⦄ := by
  unfold mid.sha2.Sha384Context.truncate mid.sha2.Sha384Context.OUTPUT_SZ
  step as ⟨s, hs, hl⟩
  step as ⟨r, hr⟩
  rcases r with t | ⟨⟩
  · simpa [core.result.Result.unwrap, hs, List.slice] using hr.1
  · exact absurd hl hr

theorem sha512_256_truncate_spec (a : Std.Array U8 64#usize) :
    mid.sha2.Sha512_256Context.truncate a ⦃ t => t.val = a.val.take 32 ⦄ := by
  unfold mid.sha2.Sha512_256Context.truncate mid.sha2.Sha512_256Context.OUTPUT_SZ
  step as ⟨s, hs, hl⟩
  step as ⟨r, hr⟩
  rcases r with t | ⟨⟩
  · simpa [core.result.Result.unwrap, hs, List.slice] using hr.1
  · exact absurd hl hr

/-- `finish_with` from an initial value hashes the message. -/
theorem finish_initial_spec (h : RunsSha512) (iv : List U64) (st : mid.sha2.Sha512State)
    (hh : st.h.val = iv) (hn : st.nblocks.val = 0) (data : Slice U8) /- bound -/ (size : data.length < 2 ^ 63) /- end -/ /- armv7: (h32 : data.length < 2 ^ 32) -/ :
    mid.sha2.Sha512State.finish_with st data ⦃ r => r.val = sha512Words iv data.val ⦄ := by
  apply WP.spec_mono (finish_with_spec h st data /- bound -/ size /- end -/ /- armv7: h32 -/)
  intro r hr
  rw [hr, hh, hn, sha512Words, show sha512Pad data.val = [] ++ padAfter 0 data.val from
    pad_append [] data.val rfl]
  simp

/-! ## The translated digest API -/

abbrev Sha384Algorithm := high.digest.Sha384.Insts.RindHighDigestAlgorithmArrayU848Sha384Context
abbrev Sha512Algorithm := high.digest.Sha512.Insts.RindHighDigestAlgorithmArrayU864Sha512Context
abbrev Sha512_256Algorithm := high.digest.Sha512_256.Insts.RindHighDigestAlgorithmArrayU832Sha512_256Context

/-- Each typed one-shot call returns its own FIPS 180-4 output. -/
theorem sha512_family_digest (h : RunsSha512) (data : Slice U8)
    /- bound -/ (size : data.length < 2 ^ 63) /- end -/ /- armv7: (size : data.length < 2 ^ 32) -/ :
    DigestResult Sha384Algorithm data (· = sha384 data.val) ∧
    DigestResult Sha512Algorithm data (· = sha512 data.val) ∧
    DigestResult Sha512_256Algorithm data (· = sha512_256 data.val) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [DigestResult, high.digest.digest, high.digest.Sha384.Insts.RindHighDigestOperationsArrayU848Sha384Context.hash,
      Std.bind_assoc, bind_ok]
    step with sha512_new_secret_spec h as ⟨e⟩
    step with sha384_initial_spec as ⟨st, hh, hn⟩
    step with finish_initial_spec h _ st hh hn data /- bound -/ size /- end -/ /- armv7: size -/ as ⟨r, hr⟩
    step with sha384_truncate_spec as ⟨t, ht⟩
    rw [(digest_views Sha384Algorithm rfl t).2]
    simp only [WP.spec_ok, Array.val_to_slice, ht, hr, sha384]
  · simp only [DigestResult, high.digest.digest, high.digest.Sha512.Insts.RindHighDigestOperationsArrayU864Sha512Context.hash,
      Std.bind_assoc, bind_ok]
    step with sha512_new_secret_spec h as ⟨e⟩
    step with sha512_initial_spec as ⟨st, hh, hn⟩
    step with finish_initial_spec h _ st hh hn data /- bound -/ size /- end -/ /- armv7: size -/ as ⟨r, hr⟩
    rw [(digest_views Sha512Algorithm rfl r).2]
    simp only [WP.spec_ok, Array.val_to_slice, hr, sha512]
  · simp only [DigestResult, high.digest.digest, high.digest.Sha512_256.Insts.RindHighDigestOperationsArrayU832Sha512_256Context.hash,
      Std.bind_assoc, bind_ok]
    step with sha512_new_secret_spec h as ⟨e⟩
    step with sha512_256_initial_spec as ⟨st, hh, hn⟩
    step with finish_initial_spec h _ st hh hn data /- bound -/ size /- end -/ /- armv7: size -/ as ⟨r, hr⟩
    step with sha512_256_truncate_spec as ⟨t, ht⟩
    rw [(digest_views Sha512_256Algorithm rfl t).2]
    simp only [WP.spec_ok, Array.val_to_slice, ht, hr, sha512_256]

/-- All three contexts hash the concatenation of any list of valid slices. -/
theorem sha512_family_context (h : RunsSha512) (chunks : List (Slice U8))
    (hl : (chunks.flatMap (·.val)).length < 2 ^ 64)
    /- bound -/ (size : ∀ b ∈ chunks, b.length < 2 ^ 63) /- end -/ /- armv7: (size : ∀ b ∈ chunks, b.length < 2 ^ 32) -/ :
    StreamResult Sha384Algorithm chunks (· = sha384 (chunks.flatMap (·.val))) ∧
    StreamResult Sha512Algorithm chunks (· = sha512 (chunks.flatMap (·.val))) ∧
    StreamResult Sha512_256Algorithm chunks (· = sha512_256 (chunks.flatMap (·.val))) := by
  refine ⟨?_, ?_, ?_⟩
  · refine stream_result _ _ _ (fun m c => Hashed sha384Iv c.inner m)
      rfl ?_ ?_ ?_ (sha512_new_secret_spec h)
    · change mid.sha2.Sha384Context.new ⦃ c => Hashed sha384Iv c.inner [] ⦄
      simp only [mid.sha2.Sha384Context.new, mid.sha2.Sha384Context.resume]
      step with sha384_initial_spec as ⟨st, hh, hn⟩
      step with resume_spec _ st hh hn as ⟨c, hc⟩
      simpa using hc
    · intro m c b hc _hb hm
      have len := lt_of_le_of_lt hm hl
      simp only [high.digest.Sha384.Insts.RindHighDigestOperationsArrayU848Sha384Context.update, mid.sha2.Sha384Context.update]
      step with context_update_spec h _ c.inner m b hc len
        /- bound -/ (size b _hb) /- end -/ /- armv7: (size b _hb) -/ as ⟨c', hc'⟩
      exact hc'
    · intro c hc
      simp only [high.digest.Sha384.Insts.RindHighDigestOperationsArrayU848Sha384Context.finish, mid.sha2.Sha384Context.finish]
      step with context_finish_spec h _ c.inner _ hc as ⟨r, hr⟩
      apply WP.spec_mono (sha384_truncate_spec r)
      intro t ht
      rw [ht, hr, sha384]
  · refine stream_result _ _ _ (fun m c => Hashed sha512Iv c m)
      rfl ?_ ?_ ?_ (sha512_new_secret_spec h)
    · change mid.sha2.Sha512Context.new ⦃ c => Hashed sha512Iv c [] ⦄
      simp only [mid.sha2.Sha512Context.new]
      step with sha512_initial_spec as ⟨st, hh, hn⟩
      step with resume_spec _ st hh hn as ⟨c, hc⟩
      simpa using hc
    · intro m c b hc _hb hm
      have len := lt_of_le_of_lt hm hl
      exact context_update_spec h _ c m b hc len /- bound -/ (size b _hb) /- end -/ /- armv7: (size b _hb) -/
    · intro c hc
      exact context_finish_spec h _ c _ hc
  · refine stream_result _ _ _ (fun m c => Hashed sha512_256Iv c.inner m)
      rfl ?_ ?_ ?_ (sha512_new_secret_spec h)
    · change mid.sha2.Sha512_256Context.new ⦃ c => Hashed sha512_256Iv c.inner [] ⦄
      simp only [mid.sha2.Sha512_256Context.new]
      step with sha512_256_initial_spec as ⟨st, hh, hn⟩
      step with resume_spec _ st hh hn as ⟨c, hc⟩
      simpa using hc
    · intro m c b hc _hb hm
      have len := lt_of_le_of_lt hm hl
      simp only [high.digest.Sha512_256.Insts.RindHighDigestOperationsArrayU832Sha512_256Context.update, mid.sha2.Sha512_256Context.update]
      step with context_update_spec h _ c.inner m b hc len
        /- bound -/ (size b _hb) /- end -/ /- armv7: (size b _hb) -/ as ⟨c', hc'⟩
      exact hc'
    · intro c hc
      simp only [high.digest.Sha512_256.Insts.RindHighDigestOperationsArrayU832Sha512_256Context.finish, mid.sha2.Sha512_256Context.finish]
      step with context_finish_spec h _ c.inner _ hc as ⟨r, hr⟩
      apply WP.spec_mono (sha512_256_truncate_spec r)
      intro t ht
      rw [ht, hr, sha512_256]

/-! ## The `Hash` impls, `high::hash`, as HMAC reads them -/

/-- Spec bytes as translated bytes, `bv`'s inverse. -/
def ofBv (l : List Byte) : List U8 := l.map (@UScalar.mk UScalarTy.U8)

theorem ofBv_bv (l : List U8) : ofBv (bv l) = l := by
  induction l <;> simp_all [ofBv, bv]

/-- SHA-512 over spec bytes, as `HashSpec` takes a hash. -/
def sha512Bytes (m : List Byte) : List Byte := bv (sha512 (ofBv m))

/-- SHA-384 over spec bytes, as `HashSpec` takes a hash. -/
def sha384Bytes (m : List Byte) : List Byte := bv (sha384 (ofBv m))

-- COPY-BEGIN bound
/-- Rust can hold any input a hash takes. -/
theorem maxInput_slice {p m : Nat} (h : p + m ≤ maxInput) : m < 2 ^ 63 := by
  unfold maxInput at h; simp only [U64.max_eq] at h; omega

-- COPY-END bound
theorem absorbed_initial (iv : List U64) (s : mid.sha2.Sha512State) (hh : s.h.val = iv)
    (hn : s.nblocks.val = 0) : Sha512Absorbed iv [] s := by
  simp [Sha512Absorbed, hh, hn]

theorem absorbed_update_blocks_spec (h : RunsSha512) (iv : List U64) (P : List U8)
    (s : mid.sha2.Sha512State) (b : Slice U8) (hs : Sha512Absorbed iv P s)
    (hb : b.length % 128 = 0) (hm : P.length + b.length ≤ maxInput) /- armv7: (h32 : b.length < 2 ^ 32) -/ :
    mid.sha2.Sha512State.Insts.RindLowGenericBlockwiseUpdateBlocks.update_blocks s b ⦃ s' =>
      Sha512Absorbed iv (P ++ b.val) s' ⦄ := by
  obtain ⟨hh, hn⟩ := hs
  -- COPY-BEGIN bound
  have size := maxInput_slice hm
  -- COPY-END bound
  unfold maxInput at hm
  simp only [U64.max_eq, Slice.length] at hm hb
  apply WP.spec_mono (update_blocks_spec h s b hb (by simp only [Slice.length]; omega) /- bound -/ size /- end -/ /- armv7: h32 -/)
  rintro s' ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · rw [h1, hh, compress_append _ _ _ (by omega)]
  · rw [h2]; simp only [Slice.length, List.length_append]; omega

theorem absorbed_finish_with_spec (h : RunsSha512) (iv : List U64) (P : List U8)
    (s : mid.sha2.Sha512State) (m : Slice U8) (hs : Sha512Absorbed iv P s) /- bound -/ (size : m.length < 2 ^ 63) /- end -/ /- armv7: (h32 : m.length < 2 ^ 32) -/ :
    mid.sha2.Sha512State.finish_with s m ⦃ r => r.val = sha512Words iv (P ++ m.val) ⦄ := by
  obtain ⟨hh, hn⟩ := hs
  have hP : P.length % 128 = 0 := by omega
  apply WP.spec_mono (finish_with_spec h s m /- bound -/ size /- end -/ /- armv7: h32 -/)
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
  update_blocks := fun p s b hs hb hm /- armv7: h32 -/ => by
    simp only [high.hash.Sha512State.Insts.RindHighHashHashStateSha512Context.update_blocks]
    step with absorbed_update_blocks_spec h _ p s b hs hb hm /- armv7: h32 -/ as ⟨s', h'⟩
    exact h'
  finish_with := fun p s m hs _ /- armv7: h32 -/ => by
    simp only [high.hash.Sha512State.Insts.RindHighHashHashStateSha512Context.finish_with,
      high.hash.Sha512.Insts.RindHighHashHashSha512ContextSha512State.ID]
    step with absorbed_finish_with_spec h _ p s m hs /- bound -/ (maxInput_slice ‹_›) /- end -/ /- armv7: h32 -/ as ⟨r, hr⟩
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
  update := fun p c b hc hm /- armv7: h32 -/ => by
    simp only [high.hash.Sha512Context.Insts.RindHighHashHashContext.update]
    step with context_update_spec h _ c p b hc (maxInput_lt _ hm) /- bound -/ (maxInput_slice hm) /- end -/ /- armv7: h32 -/ as ⟨c', h'⟩
    exact h'
  finish := fun p c hc _ => by
    simp only [high.hash.Sha512Context.Insts.RindHighHashHashContext.finish,
      high.hash.Sha512.Insts.RindHighHashHashSha512ContextSha512State.ID]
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
  update_blocks := fun p s b hs hb hm /- armv7: h32 -/ => by
    simp only [high.hash.Sha384State.Insts.RindHighHashHashStateSha384Context.update_blocks]
    step with absorbed_update_blocks_spec h _ p s b hs hb hm /- armv7: h32 -/ as ⟨s', h'⟩
    exact h'
  finish_with := fun p s m hs _ /- armv7: h32 -/ => by
    simp only [high.hash.Sha384State.Insts.RindHighHashHashStateSha384Context.finish_with,
      high.hash.Sha384.Insts.RindHighHashHashSha384ContextSha384State.ID]
    step with absorbed_finish_with_spec h _ p s m hs /- bound -/ (maxInput_slice ‹_›) /- end -/ /- armv7: h32 -/ as ⟨r, hr⟩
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
  update := fun p c b hc hm /- armv7: h32 -/ => by
    simp only [high.hash.Sha384Context.Insts.RindHighHashHashContext.update,
      mid.sha2.Sha384Context.update]
    step with context_update_spec h _ c.inner p b hc (maxInput_lt _ hm) /- bound -/ (maxInput_slice hm) /- end -/ /- armv7: h32 -/ as ⟨c', h'⟩
    exact h'
  finish := fun p c hc _ => by
    simp only [high.hash.Sha384Context.Insts.RindHighHashHashContext.finish,
      mid.sha2.Sha384Context.finish,
      high.hash.Sha384.Insts.RindHighHashHashSha384ContextSha384State.ID]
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
