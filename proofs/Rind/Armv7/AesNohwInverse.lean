module
public import Rind.Armv7.AesNohwCtr
public import Rind.AesInvMix
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

/-!
# The bitsliced AES's inverse cipher

Each inverse round step on a batch is FIPS 197's on both its blocks:
`inv_sub_bytes` builds the inverse S-box from the forward circuit between two
inverse affine maps, and `inv_mix_columns` runs `MixColumns` after a
`[05 00 04 00]` step, which `Rind.AesInvMix` proves `InvMixColumns`.
`Schedule::decrypt_batch` peels the first and last of the cipher's own round
keys and runs the middle ones in reverse, which `eqInvCipher_forward_keys`
proves FIPS 197's equivalent inverse cipher, as x86_64's
`Rind.X86_64.AesNohwCipher` does for the same Rust. The portable tier's
`AesDecKey` holds that schedule.
-/

namespace rind.armv7

open rind.armv7.aes
open low.portable.aes_nohw

/-! ## The round steps -/

set_option maxHeartbeats 1000000 in
/-- `sub_bytes_inv_affine` applies the inverse affine map to the byte at every bit. -/
theorem sub_bytes_inv_affine_spec (b : Batch) :
    sub_bytes_inv_affine b ⦃ r => ∀ p < 32, r.byte p = invAffine (b.byte p) ⦄ := by
  unfold sub_bytes_inv_affine
  open_batch b
  step*
  intro p hp
  simp only [bsByte, invAffine, Std.Array.make, Std.Array.from_val, List.getElem!_cons_succ,
    List.getElem!_cons_zero] at *
  interval_cases p <;> bv_decide

/-- `inv_sub_bytes` applies the inverse S-box to the byte at every bit. -/
theorem inv_sub_bytes_spec (b : Batch) :
    inv_sub_bytes b ⦃ r => ∀ p < 32, r.byte p = invSbox (b.byte p) ⦄ := by
  unfold inv_sub_bytes
  step with sub_bytes_inv_affine_spec b as ⟨b1, h1⟩
  step with sub_bytes_spec b1 as ⟨b2, h2⟩
  apply WP.spec_mono (sub_bytes_inv_affine_spec b2)
  intro r hr p hp
  rw [hr p hp, h2 p hp, h1 p hp, invSbox_eq_invAffine]

/-- `inv_shift_rows_word` on a word's bits. -/
def invShiftRowsWord (w : BitVec 32) : BitVec 32 :=
  ((w &&& 0x03030303#32) ||| ((w &&& 0x0c0c0c0c#32) >>> 24 ||| (w &&& 0x0c0c0c0c#32) <<< 8)) |||
    (((w &&& 0x30303030#32) >>> 16 ||| (w &&& 0x30303030#32) <<< 16) |||
      ((w &&& 0xc0c0c0c0#32) >>> 8 ||| (w &&& 0xc0c0c0c0#32) <<< 24))

@[step]
theorem inv_shift_rows_word_spec (w : U32) : inv_shift_rows_word w ⦃ r => r.bv = invShiftRowsWord w.bv ⦄ := by
  unfold inv_shift_rows_word
  step*
  simp only [invShiftRowsWord, word.ROW0, word.ROW1, word.ROW2, word.ROW3] at *
  bv_tac 32

/-- `InvShiftRows`: byte `k` of each block takes byte `k % 4 + 4 * ((k / 4 + 4 - k % 4) % 4)`. -/
theorem inv_shift_rows_spec (b : Batch) :
    inv_shift_rows b ⦃ r => ∀ k < 16, ∀ i < 2,
      r.byte (2 * k + i) = b.byte (2 * (k % 4 + 4 * ((k / 4 + 4 - k % 4) % 4)) + i) ⦄ := by
  unfold inv_shift_rows
  open_batch b
  step*
  intro k hk i hi
  simp only [bsByte, invShiftRowsWord, Std.Array.make, Std.Array.from_val, List.getElem!_cons_succ,
    List.getElem!_cons_zero] at *
  interval_cases k <;> interval_cases i <;> bv_decide

/-- The `[05 00 04 00]` step on a byte and the byte two rows on. -/
def mul05 (x y : BitVec 8) : BitVec 8 := xtime (xtime (x ^^^ y)) ^^^ x

set_option maxHeartbeats 4000000 in
/-- `inv_mix_columns` is `MixColumns` after the `[05 00 04 00]` step. -/
theorem inv_mix_columns_spec (b : Batch) :
    inv_mix_columns b ⦃ r => ∀ i < 2, r.block i = mixColumns (ofBytes fun k =>
      mul05 (b.byte (2 * (k / 4 * 4 + k % 4) + i)) (b.byte (2 * (k / 4 * 4 + (k % 4 + 2) % 4) + i))) ⦄ := by
  unfold inv_mix_columns
  open_batch b
  step*
  apply WP.spec_mono (mix_columns_block _)
  intro r hr i hi
  rw [hr i hi]
  congr 1
  apply eq_of_byte_eq
  intro k hk
  rw [byte_block _ _ hk, byte_ofBytes _ hk]
  simp only [Batch.byte, bsByte, mul05, xtime, Std.Array.make, Std.Array.from_val, List.getElem!_cons_succ,
    List.getElem!_cons_zero] at *
  interval_cases k <;> interval_cases i <;> bv_decide

/-! ## On blocks -/

/-- `InvSubBytes` on both blocks. -/
theorem inv_sub_bytes_block (b : Batch) :
    inv_sub_bytes b ⦃ r => ∀ i < 2, r.block i = invSubBytes (b.block i) ⦄ := by
  apply WP.spec_mono (inv_sub_bytes_spec b)
  intro r hr i hi
  apply eq_of_byte_eq; intro k hk
  rw [byte_block _ _ hk, byte_invSubBytes _ hk, byte_block _ _ hk, hr _ (by omega)]

/-- `InvShiftRows` on both blocks. -/
theorem inv_shift_rows_block (b : Batch) :
    inv_shift_rows b ⦃ r => ∀ i < 2, r.block i = invShiftRows (b.block i) ⦄ := by
  apply WP.spec_mono (inv_shift_rows_spec b)
  intro r hr i hi
  apply eq_of_byte_eq; intro k hk
  rw [byte_block _ _ hk, byte_invShiftRows _ hk, byte_block _ _ (by omega), hr k hk i hi]

/-- `InvMixColumns` on both blocks. -/
theorem inv_mix_columns_block (b : Batch) :
    inv_mix_columns b ⦃ r => ∀ i < 2, r.block i = invMixColumns (b.block i) ⦄ := by
  apply WP.spec_mono (inv_mix_columns_spec b)
  intro r hr i hi
  rw [hr i hi, invMixColumns_eq_mix]
  congr 1
  apply eq_of_byte_eq; intro k hk
  rw [byte_ofBytes _ hk, mul05Columns, byte_ofBytes _ hk, mul05]
  simp (disch := omega) only [byte_block, Nat.add_zero, Nat.mod_mod]

/-! ## The inverse cipher -/

/-- The reverse iterator visits exactly the middle keys, last to first. -/
theorem decrypt_batch_loop_spec (mid : Slice Batch) (b : Batch) :
    Schedule.decrypt_batch_loop ⟨⟨mid, 0⟩⟩ b ⦃ r => ∀ i < 2, r.block i =
      (mid.val.map (·.block i)).reverse.foldl invRound (b.block i) ⦄ := by
  unfold Schedule.decrypt_batch_loop
  apply loop.spec_decr_nat (fun x => x.1.iter.slice.val.length)
    (fun x => x.1.iter.i = 0 ∧ ∀ i < 2,
      (x.1.iter.slice.val.map (·.block i)).reverse.foldl invRound (x.2.block i) =
        (mid.val.map (·.block i)).reverse.foldl invRound (b.block i))
  · rintro ⟨⟨⟨sl, j⟩⟩, st⟩ ⟨hj, hst⟩
    simp only at hj hst ⊢
    subst hj
    unfold Schedule.decrypt_batch_loop.body
    simp only [core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
      core.slice.iter.IteratorSliceIter.next_back]
    by_cases hl : 0 < sl.val.length
    · simp only [hl, ↓reduceDIte, bind_ok]
      step with add_round_key_block st _ as ⟨b1, hb1⟩
      step with inv_mix_columns_block b1 as ⟨b2, hb2⟩
      step with inv_shift_rows_block b2 as ⟨b3, hb3⟩
      step with inv_sub_bytes_block b3 as ⟨b4, hb4⟩
      refine ⟨?_, by simp; omega⟩
      intro i hi
      have hlast : sl.val.take (sl.val.length - 1) ++ [sl.val[sl.val.length - 1]] = sl.val := by
        rw [List.take_append_getElem, Nat.sub_add_cancel hl, List.take_length]
      rw [← hst i hi, hb4 i hi, hb3 i hi, hb2 i hi, hb1 i hi,
        Slice.getElem_Nat_eq _ _ (by omega)]
      conv_rhs => rw [← hlast]
      simp only [Slice.from_val, List.map_append, List.map_singleton, List.reverse_append,
        List.reverse_singleton, List.singleton_append, List.foldl_cons, invRound]
    · have he : sl.val = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp only [hl, ↓reduceDIte]
      simpa [he] using hst
  · exact ⟨rfl, fun _ _ => rfl⟩

/-- Peeling the endpoints leaves the middle round keys in forward order. -/
private theorem split_keys (ks : Slice Batch) (hl : 2 ≤ ks.val.length) :
    ∃ (first last : Batch) (rest mid : Slice Batch),
      core.slice.Slice.split_first ks = ok (some (first, rest)) ∧
      core.slice.Slice.split_last rest = ok (some (last, mid)) ∧
      ks.val = first :: (mid.val ++ [last]) := by
  rcases h : ks.val with _ | ⟨first, xs⟩
  · simp [h] at hl
  obtain ⟨rest, hr, he⟩ : ∃ rest : Slice Batch,
      core.slice.Slice.split_first ks = ok (some (first, rest)) ∧ rest.val = xs := by
    unfold core.slice.Slice.split_first
    split <;> simp_all
  have hx : 0 < rest.val.length := by rw [he]; simp [h] at hl; omega
  have ht := List.take_append_getElem (l := rest.val) (i := rest.val.length - 1) (by omega)
  rw [Nat.sub_add_cancel hx, List.take_length] at ht
  refine ⟨first, rest.val[rest.val.length - 1], rest, .from rest.val.dropLast
    (by have := rest.property; simp only [List.length_dropLast]; omega), hr, ?_, ?_⟩
  · simp [core.slice.Slice.split_last, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (show
      rest.val.length - 1 < rest.val.length by omega)]
  · rw [← he]
    simp only [Slice.from_val, List.dropLast_eq_take, ht]

/-- `decrypt_batch` is FIPS 197's equivalent inverse cipher on both blocks,
from the schedule's own round keys. The unused keys in a shorter key
schedule never enter the fold. -/
theorem decrypt_batch_spec (s : Schedule) (b : Batch) (alg : Algorithm) (hn : s.rounds.val = nr alg) :
    s.decrypt_batch b ⦃ r => ∀ i < 2, r.block i = eqInvCipher alg (b.block i)
      (eqInvRoundKeys alg ((s.roundKeys i).take (nr alg + 1))) ⦄ := by
  have h1 : 1 ≤ nr alg := by cases alg <;> decide
  have hr : nr alg ≤ 14 := by cases alg <;> decide
  unfold Schedule.decrypt_batch
  step as ⟨n, hn'⟩
  apply WP.spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec _ _
    (by simp [Std.Array.to_slice, Slice.length]; omega))
  rintro ks ⟨hk, -⟩
  have hks : ks.val = s.keys.val.take (s.rounds.val + 1) := by
    rw [hk]
    simp [List.slice, hn']
  have hl : ks.val.length = nr alg + 1 := by rw [hks, hn]; simp; omega
  obtain ⟨first, last, rest, mid, hf, ht, hsplit⟩ := split_keys ks (by omega)
  simp only [hf, ht, core.option.Option.unwrap, ofOption, bind_ok, uncurry_apply_pair]
  step with add_round_key_block b last as ⟨b1, hb1⟩
  step with inv_shift_rows_block b1 as ⟨b2, hb2⟩
  step with inv_sub_bytes_block b2 as ⟨b3, hb3⟩
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.rev.trait_default,
    core.iter.traits.iterator.Iterator.rev.default, bind_ok]
  step with decrypt_batch_loop_spec mid b3 as ⟨b4, hb4⟩
  apply WP.spec_mono (add_round_key_block b4 first)
  intro r hrr i hi
  have hw : (s.roundKeys i).take (nr alg + 1) = ks.val.map (·.block i) := by
    rw [hks, hn, Schedule.roundKeys, List.map_take]
  rw [hrr i hi, hb4 i hi, hb3 i hi, hb2 i hi, hb1 i hi, hw,
    eqInvCipher_forward_keys _ _ _ (by simp [hl]), hsplit, List.map_cons, List.map_append,
    List.map_singleton]
  have hm : (mid.val.map (·.block i)).length + 1 = nr alg := by
    rw [hsplit] at hl
    simp at hl ⊢; omega
  rw [← hm, List.getElem!_cons_succ, List.getElem!_cons_zero, List.take_succ_cons,
    List.take_left, List.drop_succ_cons, List.drop_zero]
  simp

/-- `decrypt_block` is FIPS 197's equivalent inverse cipher on one block. -/
theorem decrypt_block_spec (s : Schedule) (block : Std.Array U8 16#usize) (alg : Algorithm)
    (hn : s.rounds.val = nr alg) :
    s.decrypt_block block ⦃ r => blockQ r = eqInvCipher alg (blockQ block)
      (eqInvRoundKeys alg ((s.roundKeys 0).take (nr alg + 1))) ⦄ := by
  obtain ⟨sl, hsl, hslv⟩ : ∃ sl, core.slice.raw.from_mut block = ok (sl, fun s => s.val.headD block) ∧
      sl.val = [block] := ⟨_, rfl, by simp [Slice.from_val]⟩
  unfold Schedule.decrypt_block
  rw [hsl]
  simp only [bind_ok]
  step with to_batch_spec sl (by simp [hslv]) as ⟨b, hb⟩
  have hb0 : b.block 0 = blockQ block := by simpa [hslv] using hb 0 (by simp [hslv])
  step with decrypt_batch_spec s b alg hn as ⟨b1, hb1⟩
  step with from_batch_spec sl b1 (by simp [hslv]) as ⟨o, hol, ho⟩
  have hl1 : o.val.length = 1 := by simpa [hslv] using hol
  have ho0 : blockQ o.val[0]! = b1.block 0 := ho 0 (by simp [hslv])
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hl1
  rw [hx, List.getElem!_cons_zero] at ho0
  simp only [hx, List.headD_cons]
  rw [ho0, hb1 0 (by omega), hb0]

/-! ## The portable tier's decrypting key -/

/-- A keyed schedule's lanes hold FIPS 197's round keys, up to the last round. -/
theorem keyed_roundKeys {alg : Algorithm} {kw : List (BitVec 32)} {s : Schedule} (hs : Keyed alg kw s)
    (i : Nat) (hi : i < 2) : (s.roundKeys i).take (nr alg + 1) = keyToRoundKeys alg kw := by
  have hr : nr alg ≤ 14 := by cases alg <;> decide
  rw [keyToRoundKeys_eq]
  apply eq_range_map _ _ (by simp [Schedule.roundKeys]; omega)
  intro q h
  rw [getElem!_pos _ _ (by simp [Schedule.roundKeys]; omega), List.getElem_take, ← getElem!_pos,
    roundKeys_get _ _ _ (by omega), hs.2 q (by omega) i hi]

/-- `AesDecKey::new` holds the cipher's schedule for the key. -/
theorem dec_key_new_spec (alg : Algorithm) (key : Slice U8) (h : KeyLen alg key.length) :
    low.portable.aes.AesDecKey.new key ⦃ k => Keyed alg (seqNat8ToSeqNat32LE (key.val.map (·.bv))) k ⦄ := by
  unfold low.portable.aes.AesDecKey.new
  have hn : nr alg ≤ 14 := by cases alg <;> decide
  step with new_spec alg key h as ⟨k, hk, hkq⟩
  step with schedule_spec k (by omega) as ⟨s, hs, hsq⟩
  refine ⟨by rw [hs, hk], fun q hq i hi => ?_⟩
  rw [hsq q (by omega) i hi, hkq q hq]

/-- `AesDecKey::decrypt_block` is FIPS 197's inverse cipher. -/
theorem portable_decrypt_block_spec (alg : Algorithm) (kw : List (BitVec 32)) (k : low.portable.aes.AesDecKey)
    (hk : Keyed alg kw k) (block : Std.Array U8 16#usize) :
    low.portable.aes.AesDecKey.decrypt_block k block ⦃ r => loadBytes r.val = aesDecrypt alg kw (loadBytes block.val) ⦄ := by
  unfold low.portable.aes.AesDecKey.decrypt_block
  apply WP.spec_mono (decrypt_block_spec k block alg hk.1)
  intro r h
  rw [← blockQ_load, ← blockQ_load, h, keyed_roundKeys hk 0 (by omega), aesDecrypt]

end rind.armv7
