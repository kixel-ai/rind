module
public import Rind.Armv7.Cbc.Funs
public import Rind.Armv7.AesNohwInverse
public import Rind.AesModesBytes
public import Rind.BytesLayout
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd rind.spec rind.modes
set_option linter.dupNamespace false

/-! # CBC over the 32-bit bitsliced batch cipher

The model of the mutable iterators calls the translated packing, cipher
and unpacking functions. Encryption feeds the ciphertext into the next
iteration. Decryption takes every IV after the first from the saved input.
-/

namespace rind.armv7.cbc
open rind.armv7 rind.armv7.aes
open low.portable.aes_nohw

private abbrev Block := Std.Array U8 16#usize
private abbrev bytes (a : Block) := a.val.map (·.bv)

private theorem bytes_xor (a b : Block) :
    bytes (xorBlock a b) = List.zipWith (· ^^^ ·) (bytes a) (bytes b) := by
  simp only [bytes, xorBlock, Std.Array.from_val, List.map_zipWith, List.zipWith_map_left, List.zipWith_map_right]
  rfl

private theorem bytes_of_blockQ (a : Block) : bytes a = leQuad32ToBytes (blockQ a) := by
  rw [blockQ_eq]
  exact (leQuad32ToBytes_leBytesToQuad32 _ (by simp [bytes])).symm

variable {alg : Algorithm} {key : List (BitVec 8)} {s : Schedule}

private theorem encrypt_loop (h : Keyed alg (seqNat8ToSeqNat32LE key) s)
    (iv : Block) (blocks : List Block) :
    s.cbcEncryptBlocks iv blocks ⦃ r => r.length = blocks.length ∧
      r.flatMap bytes = cbcEncrypt alg key (bytes iv) (blocks.flatMap bytes) ⦄ := by
  induction blocks generalizing iv with
  | nil => simp [Schedule.cbcEncryptBlocks, cbcEncrypt]
  | cons x xs ih =>
    rw [Schedule.cbcEncryptBlocks]
    step with to_batch_spec (Slice.from [xorBlock x iv] (by simp; scalar_tac)) (by rw [Slice.from_val]; simp) as ⟨b, hb⟩
    have hb0 : b.block 0 = blockQ (xorBlock x iv) := by
      have := hb 0 (by simp [Slice.from_val])
      simpa [Slice.from_val] using this
    step with encrypt_batch_aes alg _ s h b as ⟨b1, hb1⟩
    step with from_batch_spec (Slice.from [xorBlock x iv] (by simp; scalar_tac)) b1 (by rw [Slice.from_val]; simp) as ⟨out, hl, hout⟩
    have hl1 : out.val.length = 1 := by simpa using hl
    step with Slice.index_usize_spec out 0#usize (by scalar_tac) as ⟨ct, hct⟩
    have he : bytes ct = aesBlock alg key (List.zipWith (· ^^^ ·) (bytes x) (bytes iv)) := by
      rw [bytes_of_blockQ, hct, ← getElem!_pos, hout 0 (by simp), hb1 0 (by omega), hb0,
        blockQ_eq]
      have hxx := bytes_xor x iv
      simp only [bytes] at hxx
      simp only [aesBlock]
      exact congrArg (fun l => leQuad32ToBytes (aesEncrypt alg (seqNat8ToSeqNat32LE key) (leBytesToQuad32 l))) hxx
    step with ih ct as ⟨tail, ht, ht'⟩
    have hx : (bytes x).length = 16 := by simp [bytes]
    refine ⟨by simp [ht], ?_⟩
    rw [List.flatMap_cons, List.flatMap_cons, cbcEncrypt, ite_eq_right (by simp [hx]),
      List.take_left' hx, List.drop_left' hx, ht', he]

/-- The bitsliced tier's CBC encryption implements SP 800-38A. -/
theorem portable_cbc_encrypt_spec (h : Keyed alg (seqNat8ToSeqNat32LE key) s)
    (iv : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize)) :
    low.portable.aes_cbc.encrypt s iv blocks ⦃ r =>
      bvs (r.val.flatMap (·.val)) =
        cbcEncrypt alg key (bvs iv.val) (bvs (blocks.val.flatMap (·.val))) ⦄ := by
  dsimp only [WP.spec]
  unfold rind.armv7.cbc.low.portable.aes_cbc.encrypt low.portable.aes.AesKey.cbc_encrypt Schedule.cbc_encrypt_blocks
  apply WP.spec_bind (encrypt_loop h iv blocks.val)
  rintro r ⟨hl, hr⟩
  rw [dite_eq_left (hl ▸ blocks.property : r.length ≤ Usize.max), WP.spec_ok, Slice.from_val]
  simpa [bvs, bytes, List.map_flatMap] using hr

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

private theorem decrypt_chunks (h : Keyed alg (seqNat8ToSeqNat32LE key) s)
    (iv : Block) (chunks : List (List Block)) (hn : ∀ c ∈ chunks, c.length ≤ 2) :
    s.cbcDecryptChunks iv chunks ⦃ r => r.length = chunks.flatten.length ∧
      r.flatMap bytes = cbcDecrypt alg key (bytes iv) (chunks.flatten.flatMap bytes) ⦄ := by
  induction chunks generalizing iv with
  | nil => simp [Schedule.cbcDecryptChunks, cbcDecrypt]
  | cons copy rest ih =>
    have hc := hn copy (by simp)
    rw [Schedule.cbcDecryptChunks, dite_eq_left (show copy.length ≤ Usize.max by scalar_tac)]
    step with to_batch_spec (Slice.from copy (by scalar_tac)) (by rw [Slice.from_val]; exact hc) as ⟨b, hb⟩
    simp only [Slice.from_val] at hb
    step with decrypt_batch_spec s b alg h.1 as ⟨b1, hb1⟩
    step with from_batch_spec (Slice.from copy (by scalar_tac)) b1 (by rw [Slice.from_val]; exact hc) as ⟨out, hl, hout⟩
    simp only [Slice.from_val] at hl hb hout
    have hd : ∀ i < copy.length, bytes out.val[i]! = aesBlockDecrypt alg key (bytes copy[i]!) := by
      intro i hi
      rw [bytes_of_blockQ, hout i hi, hb1 i (by omega), hb i hi, blockQ_eq,
        keyed_roundKeys h i (by omega)]
      rfl
    step with ih (copy.getLast?.getD iv) (fun c h => hn c (by simp [h])) as ⟨tail, ht, htail⟩
    refine ⟨by simp [ht, hl], ?_⟩
    rw [List.flatMap_append, htail, List.flatten_cons, List.flatMap_append]
    exact decrypt_chain alg key _ copy out.val iv hl hd

/-- The bitsliced tier's CBC decryption implements SP 800-38A. -/
theorem portable_cbc_decrypt_spec (h : Keyed alg (seqNat8ToSeqNat32LE key) s)
    (iv : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize)) :
    low.portable.aes_cbc.decrypt s iv blocks ⦃ r =>
      bvs (r.val.flatMap (·.val)) =
        cbcDecrypt alg key (bvs iv.val) (bvs (blocks.val.flatMap (·.val))) ⦄ := by
  dsimp only [WP.spec]
  unfold rind.armv7.cbc.low.portable.aes_cbc.decrypt low.portable.aes.AesDecKey.cbc_decrypt Schedule.cbc_decrypt_blocks
  simp only [word.BATCH_SIZE, UScalar.ofNatCore_val_eq]
  have hn : ∀ c ∈ chunksUpTo 2 blocks.val, c.length ≤ 2 := by
    intro c hc
    rw [chunksUpTo, List.mem_append] at hc
    rcases hc with hc | hc
    · exact (chunksOf_length_mem hc).le
    · split at hc
      · simp at hc
      · have he : c = chunksRest 2 blocks.val := by simpa using hc
        rw [he, chunksRest_length]
        omega
  apply WP.spec_bind (decrypt_chunks h iv _ hn)
  rintro r ⟨hl, hr⟩
  rw [flatten_chunksUpTo _ (by omega)] at hl hr
  rw [dite_eq_left (hl ▸ blocks.property : r.length ≤ Usize.max), WP.spec_ok, Slice.from_val]
  simpa [bvs, bytes, List.map_flatMap] using hr

end rind.armv7.cbc
