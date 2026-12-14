module
public import Rind.Armv7.AesNohwBlock
public import Rind.AesInvCipher
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale

/-!
# The bitsliced AES's inverse cipher

Each inverse round step on a batch is FIPS 197's on both its blocks:
`inv_sub_bytes` builds the inverse S-box from the forward circuit between two
inverse affine maps, and `inv_mix_columns` runs `MixColumns` after a
`[05 00 04 00]` step, which `Rind.AesInvCipher` proves `InvMixColumns`.
`Schedule::decrypt_batch` runs FIPS 197's `InvCipher` under the cipher's own
round keys, which `Rind.AesInvCipher` proves its equivalent inverse cipher.
-/

namespace rind.armv7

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
  rw [hr p hp, h2 p hp, h1 p hp, invSbox_eq_affine]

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

/-- Rounds `rounds - iter.start` down to 1 remain, of `InvCipher`'s rounds
`rounds - 1` down to 1 from `init`. -/
theorem decrypt_batch_loop_spec (s : Schedule) (init : Nat → Quad32)
    (iter : core.ops.range.Range Usize) (b : Batch)
    (hr : s.rounds.val ≤ 14) (h1 : 1 ≤ iter.start.val) (hs : iter.start.val ≤ s.rounds.val)
    (he : iter.end.val = s.rounds.val)
    (hb : ∀ i < 2, invCipherRounds (s.roundKeys i) (b.block i) (s.rounds.val - iter.start.val) =
      invCipherRounds (s.roundKeys i) (init i) (s.rounds.val - 1)) :
    Schedule.decrypt_batch_loop iter s.keys s.rounds b ⦃ r =>
      ∀ i < 2, r.block i = invCipherRounds (s.roundKeys i) (init i) (s.rounds.val - 1) ⦄ := by
  unfold Schedule.decrypt_batch_loop
  apply loop.spec_decr_nat (fun x => s.rounds.val - x.1.start.val)
    (fun x => 1 ≤ x.1.start.val ∧ x.1.start.val ≤ s.rounds.val ∧ x.1.end.val = s.rounds.val ∧
      ∀ i < 2, invCipherRounds (s.roundKeys i) (x.2.block i) (s.rounds.val - x.1.start.val) =
        invCipherRounds (s.roundKeys i) (init i) (s.rounds.val - 1))
  · rintro ⟨it, st⟩ ⟨h1, hs, he, hst⟩
    simp only at h1 hs he hst ⊢
    unfold Schedule.decrypt_batch_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst', hen⟩
      subst ho
      step with Usize.sub_spec as ⟨q, hq⟩
      step with Array.index_usize_spec s.keys q (by simp; omega) as ⟨k, hk⟩
      step with add_round_key_block st k as ⟨b1, hb1⟩
      step with inv_mix_columns_block b1 as ⟨b2, hb2⟩
      step with inv_shift_rows_block b2 as ⟨b3, hb3⟩
      step with inv_sub_bytes_block b3 as ⟨b4, hb4⟩
      have hen' : it'.end.val = it.end.val := by rw [hen]
      refine ⟨by omega, by omega, by omega, ?_, by omega⟩
      intro i hi
      rw [← hst i hi, show s.rounds.val - it.start.val = (s.rounds.val - it'.start.val) + 1 by omega,
        invCipherRounds, hb4 i hi, hb3 i hi, hb2 i hi, hb1 i hi, hk,
        roundKeys_get s i _ (by omega), show s.rounds.val - it'.start.val + 1 = q.val by omega,
        getElem!_pos s.keys.val q.val (by simp; omega)]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      have hN : it.start.val = s.rounds.val := by omega
      simpa [hN, invCipherRounds] using hst
  · exact ⟨h1, hs, he, hb⟩

/-- `decrypt_batch` is `InvCipher` on both blocks, under the schedule's round keys. -/
theorem decrypt_batch_spec (s : Schedule) (b : Batch) (h1 : 1 ≤ s.rounds.val) (hr : s.rounds.val ≤ 14) :
    s.decrypt_batch b ⦃ r =>
      ∀ i < 2, r.block i = invCipher s.rounds.val (b.block i) (s.roundKeys i) ⦄ := by
  unfold Schedule.decrypt_batch
  step with Array.index_usize_spec s.keys s.rounds (by simp; omega) as ⟨kn, hkn⟩
  step with add_round_key_block b kn as ⟨b1, hb1⟩
  step with inv_shift_rows_block b1 as ⟨b2, hb2⟩
  step with inv_sub_bytes_block b2 as ⟨b3, hb3⟩
  step with decrypt_batch_loop_spec s (fun i => b3.block i) { start := 1#usize, «end» := s.rounds } b3 hr
    (by show 1 ≤ (1#usize).val; decide) (by simpa using h1) rfl (fun i _ => rfl) as ⟨b4, hb4⟩
  step with Array.index_usize_spec s.keys 0#usize (by simp) as ⟨k0, hk0⟩
  apply WP.spec_mono (add_round_key_block b4 k0)
  intro r hrr i hi
  rw [hrr i hi, hb4 i hi, hb3 i hi, hb2 i hi, hb1 i hi, invCipher, roundKeys_get s i 0 (by omega), hk0,
    getElem!_pos s.keys.val 0 (by simp), roundKeys_get s i s.rounds.val (by omega), hkn,
    getElem!_pos s.keys.val s.rounds.val (by simp; omega)]

/-- `decrypt_block` is `InvCipher` on one block, under the schedule's round keys. -/
theorem decrypt_block_spec (s : Schedule) (block : Std.Array U8 16#usize)
    (h1 : 1 ≤ s.rounds.val) (hr : s.rounds.val ≤ 14) :
    s.decrypt_block block ⦃ r => blockQ r = invCipher s.rounds.val (blockQ block) (s.roundKeys 0) ⦄ := by
  obtain ⟨sl, hsl, hslv⟩ : ∃ sl, core.slice.raw.from_mut block = ok (sl, fun s => s.val.headD block) ∧
      sl.val = [block] := ⟨_, rfl, by simp [Slice.from_val]⟩
  unfold Schedule.decrypt_block
  rw [hsl]
  simp only [bind_ok]
  step with to_batch_spec sl (by simp [hslv]) as ⟨b, hb⟩
  have hb0 : b.block 0 = blockQ block := by simpa [hslv] using hb 0 (by simp [hslv])
  step with decrypt_batch_spec s b h1 hr as ⟨b1, hb1⟩
  step with from_batch_spec sl b1 (by simp [hslv]) as ⟨o, hol, ho⟩
  have hl1 : o.val.length = 1 := by simpa [hslv] using hol
  have ho0 : blockQ o.val[0]! = b1.block 0 := ho 0 (by simp [hslv])
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hl1
  rw [hx, List.getElem!_cons_zero] at ho0
  simp only [hx, List.headD_cons]
  rw [ho0, hb1 0 (by omega), hb0]

end rind.armv7
