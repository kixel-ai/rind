module
public import Rind.X86_64.AesNohwSchedule
public import Rind.AesModesBytes
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd
set_option linter.dupNamespace false

/-! # CBC over the SSE2 batch cipher

The model of the mutable iterators calls the translated packing, cipher
and unpacking functions. Encryption feeds the ciphertext into the next
iteration. Decryption takes every IV after the first from the saved input.
-/

namespace rind.x86_64.low.x86_64.aes_nohw
open rind.x86_64.symmetric.low.x86_64.aes_nohw

private abbrev Block := Std.Array U8 16#usize
private abbrev bytes (a : Block) := a.val.map (·.bv)

private theorem bytes_xor (a b : Block) :
    bytes (xorBlock a b) = List.zipWith (· ^^^ ·) (bytes a) (bytes b) := by
  simp only [bytes, xorBlock, Std.Array.from_val, List.map_zipWith, List.zipWith_map_left, List.zipWith_map_right]
  rfl

private theorem bytes_store (x : Quad32) : bytes (storeBytes x) = leQuad32ToBytes x := by
  simp [bytes, storeBytes, Function.comp_def]

variable {alg : Algorithm} {key : List (BitVec 8)} {s : Schedule} {k : NohwKey}

private theorem encrypt_loop (h : ScheduleIs alg (seqNat8ToSeqNat32LE key) s)
    (iv : Block) (blocks : List Block) :
    s.cbcEncryptBlocks iv blocks ⦃ r => r.length = blocks.length ∧
      r.flatMap bytes = cbcEncrypt alg key (bytes iv) (blocks.flatMap bytes) ⦄ := by
  induction blocks generalizing iv with
  | nil => simp [Schedule.cbcEncryptBlocks, cbcEncrypt]
  | cons x xs ih =>
    rw [Schedule.cbcEncryptBlocks]
    step with to_batch_spec as ⟨b, hb⟩
    have hb0 : b.block 0 = loadBytes (xorBlock x iv).val := by simpa using hb 0 (by simp)
    step with encrypt_batch_spec s b alg h.1 as ⟨b1, hb1⟩
    step with from_batch_spec as ⟨out, hl, hout⟩
    have hl1 : out.val.length = 1 := by simpa using hl
    step with Slice.index_usize_spec out 0#usize (by scalar_tac) as ⟨ct, hct⟩
    have he : bytes ct = aesBlock alg key (List.zipWith (· ^^^ ·) (bytes x) (bytes iv)) := by
      rw [hct, ← getElem!_pos, hout 0 (by simp), bytes_store, hb1 0 (by omega), hb0,
        h.cipher _ 0 (by omega), aesBlock, ← bytes_xor]
      rfl
    step with ih ct as ⟨tail, ht, ht'⟩
    have hx : (bytes x).length = 16 := by simp [bytes]
    refine ⟨by simp [ht], ?_⟩
    rw [List.flatMap_cons, List.flatMap_cons, cbcEncrypt, ite_eq_right (by simp [hx]),
      List.take_left' hx, List.drop_left' hx, ht', he]

/-- The translated key wrapper and modelled CBC encryption loop implement SP 800-38A. -/
theorem KeyIs.cbc_encrypt (h : KeyIs alg (seqNat8ToSeqNat32LE key) k)
    (iv : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize)) :
    NohwKey.cbc_encrypt k iv blocks ⦃ r => r.val.length = blocks.val.length ∧
      r.val.flatMap (fun b => b.val.map (·.bv)) =
        cbcEncrypt alg key (iv.val.map (·.bv)) (blocks.val.flatMap fun b => b.val.map (·.bv)) ⦄ := by
  simp only [NohwKey.cbc_encrypt, core.slice.Slice.is_empty, bind_ok, decide_eq_true_eq]
  split
  · rename_i hz
    simp [List.length_eq_zero_iff.mp hz, cbcEncrypt]
  · apply WP.spec_bind h.schedule
    intro s hs
    unfold Schedule.cbc_encrypt_blocks
    apply WP.spec_bind (encrypt_loop hs iv blocks.val)
    rintro r ⟨hl, hr⟩
    rw [dite_eq_left (hl ▸ blocks.property : r.length ≤ Usize.max), WP.spec_ok, Slice.from_val]
    exact ⟨hl, hr⟩

/-- The saved input also gives the IV for the next batch, including
when a batch ends exactly at the end of the message. -/
private theorem decrypt_chain (alg : Algorithm) (key rest : List (BitVec 8))
    (copy out : List Block) (iv : Block) (hl : out.length = copy.length)
    (hd : ∀ i < copy.length, bytes out[i]! = aesBlockDecrypt alg key (bytes copy[i]!)) :
    (List.zipWith xorBlock out (iv :: copy)).flatMap bytes ++
      cbcDecrypt alg key (bytes (copy.getLast?.getD iv)) rest =
        cbcDecrypt alg key (bytes iv) (copy.flatMap bytes ++ rest) := by
  induction copy generalizing iv out with
  | nil =>
    have : out = [] := by simpa using hl
    simp [this]
  | cons c cs ih =>
    cases out with
    | nil => simp at hl
    | cons p ps =>
      have hp : bytes p = aesBlockDecrypt alg key (bytes c) := by simpa using hd 0 (by simp)
      have hc : (bytes c).length = 16 := by simp [bytes]
      have hnext : (c :: cs).getLast?.getD iv = cs.getLast?.getD c := by
        cases cs <;> simp [List.getLast?_eq_some_getLast]
      have htail := ih ps c (by simpa using hl) (fun i hi => by simpa using hd (i + 1) (by simp; omega))
      rw [List.zipWith_cons_cons, List.flatMap_cons, List.append_assoc, hnext, htail, bytes_xor, hp,
        List.flatMap_cons, List.append_assoc]
      conv_rhs => rw [cbcDecrypt, ite_eq_right (by simp [hc]), List.take_left' hc, List.drop_left' hc]

private theorem decrypt_chunks (h : ScheduleIs alg (seqNat8ToSeqNat32LE key) s)
    (iv : Block) (chunks : List (List Block)) (hn : ∀ c ∈ chunks, c.length ≤ 8) :
    s.cbcDecryptChunks iv chunks ⦃ r => r.length = chunks.flatten.length ∧
      r.flatMap bytes = cbcDecrypt alg key (bytes iv) (chunks.flatten.flatMap bytes) ⦄ := by
  induction chunks generalizing iv with
  | nil => simp [Schedule.cbcDecryptChunks, cbcDecrypt]
  | cons copy rest ih =>
    have hc := hn copy (by simp)
    rw [Schedule.cbcDecryptChunks, dite_eq_left (show copy.length ≤ Usize.max by scalar_tac)]
    step with to_batch_spec as ⟨b, hb⟩
    step with decrypt_batch_spec s b alg h.1 as ⟨b1, hb1⟩
    step with from_batch_spec as ⟨out, hl, hout⟩
    simp only [Slice.from_val] at hl hb hout
    have hd : ∀ i < copy.length, bytes out.val[i]! = aesBlockDecrypt alg key (bytes copy[i]!) := by
      intro i hi
      rw [hout i hi, bytes_store, hb1 i (by omega), hb i hi, h.2 i (by omega)]
      rfl
    step with ih (copy.getLast?.getD iv) (fun c h => hn c (by simp [h])) as ⟨tail, ht, htail⟩
    refine ⟨by simp [ht, hl], ?_⟩
    rw [List.flatMap_append, htail, List.flatten_cons, List.flatMap_append]
    exact decrypt_chain alg key _ copy out.val iv hl hd

/-- The reverse cipher and the CBC decryption loop implement SP 800-38A. -/
theorem KeyIs.cbc_decrypt (h : KeyIs alg (seqNat8ToSeqNat32LE key) k)
    (iv : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize)) :
    NohwKey.cbc_decrypt k iv blocks ⦃ r => r.val.length = blocks.val.length ∧
      r.val.flatMap (fun b => b.val.map (·.bv)) =
        cbcDecrypt alg key (iv.val.map (·.bv)) (blocks.val.flatMap fun b => b.val.map (·.bv)) ⦄ := by
  simp only [NohwKey.cbc_decrypt, core.slice.Slice.is_empty, bind_ok, decide_eq_true_eq]
  split
  · rename_i hz
    simp [List.length_eq_zero_iff.mp hz, cbcDecrypt]
  · apply WP.spec_bind h.schedule
    intro s hs
    simp only [Schedule.cbc_decrypt_blocks, word.BATCH_SIZE, UScalar.ofNatCore_val_eq]
    have hn : ∀ c ∈ chunksUpTo 8 blocks.val, c.length ≤ 8 := by
      intro c hc
      rw [chunksUpTo, List.mem_append] at hc
      rcases hc with hc | hc
      · exact (chunksOf_length_mem hc).le
      · split at hc
        · simp at hc
        · have he : c = chunksRest 8 blocks.val := by simpa using hc
          rw [he, chunksRest_length]
          omega
    apply WP.spec_bind (decrypt_chunks hs iv _ hn)
    rintro r ⟨hl, hr⟩
    rw [flatten_chunksUpTo _ (by omega)] at hl hr
    rw [dite_eq_left (hl ▸ blocks.property : r.length ≤ Usize.max), WP.spec_ok, Slice.from_val]
    exact ⟨hl, hr⟩

end rind.x86_64.low.x86_64.aes_nohw
