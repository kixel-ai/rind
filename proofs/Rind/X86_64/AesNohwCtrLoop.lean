module
public import Rind.X86_64.AesNohwSchedule
public import Rind.GcmSpec
public import Rind.AesModesBytes
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd
set_option linter.dupNamespace false

/-!
# The bitsliced AES's counter mode

`Schedule::ctr32` XORs GCTR's keystream into its input: SP 800-38D's GCTR,
Vale's `gctr_encrypt_LE`, from the counter block its `ivec` holds, the low
32 bits of each next one incremented with wrapping. The proof goes byte by
byte: byte `j` of GCTR's output is byte `j` of its input XORed with byte
`j % 16` of the cipher of counter block `j / 16`.
-/

namespace rind.x86_64.low.x86_64.aes_nohw

-- The Rust loop works a batch at a time. admin/prove instantiates this
-- proof for armv7's two blocks as well as x86_64's eight.
local notation "batchBlocks" => 8
local notation "batchBlocksU" => 8#usize
local notation "batchBytes" => 128
local notation "batchBytesU" => 128#usize

-- BEGIN x86_64
/-- A block as the CTR proof reads it, byte zero first. -/
def blockQ (a : Std.Array U8 16#usize) : Quad32 := ofBytes fun m => a.val[m]!.bv

theorem blockQ_load (a : Std.Array U8 16#usize) : blockQ a = loadBytes a.val := by
  apply eq_of_byte_eq; intro m hm
  rw [blockQ, byte_ofBytes _ hm, loadBytes, byte_leBytesToQuad32 _ hm,
    getElem!_pos a.val m (by simp; omega), getElem!_pos _ m (by simp; omega), List.getElem_map]

private theorem ctr_to_batch_spec (input : Slice (Std.Array U8 16#usize)) (hn : input.val.length ≤ 8) :
    to_batch input ⦃ r => ∀ i < input.val.length, r.block i = blockQ input.val[i]! ⦄ := by
  simpa only [blockQ_load] using to_batch_spec input hn

private theorem ctr_from_batch_spec (out : Slice (Std.Array U8 16#usize)) (b : Batch) (hn : out.val.length ≤ 8) :
    from_batch out b ⦃ r =>
      r.val.length = out.val.length ∧ ∀ i < out.val.length, blockQ r.val[i]! = b.block i ⦄ := by
  apply WP.spec_mono (from_batch_spec out b hn)
  rintro r ⟨hl, hr⟩
  refine ⟨hl, fun i hi => ?_⟩
  rw [blockQ_load, hr i hi]
  simp [loadBytes, storeBytes, Function.comp_def, rind.modes.leBytesToQuad32_leQuad32ToBytes']

private theorem encrypt_batch_aes (alg : Algorithm) (kw : List (BitVec 32)) (s : Schedule)
    (hs : ScheduleIs alg kw s) (b : Batch) :
    s.encrypt_batch b ⦃ r => ∀ i < 8, r.block i = aesEncrypt alg kw (b.block i) ⦄ := by
  apply WP.spec_mono (encrypt_batch_spec s b alg hs.1)
  intro r h i hi
  rw [h i hi, hs.cipher _ i hi]
-- END x86_64

/-! ## Counter blocks -/

/-- A word's big-endian bytes, from the most significant. -/
theorem toBEBytes_32 (x : BitVec 32) :
    x.toBEBytes = [x.extractLsb' 24 8, x.extractLsb' 16 8, x.extractLsb' 8 8, x.extractLsb' 0 8] := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < 4 := by simpa using h2
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hl : x.toLEBytes.length = 4 := by simp
  simp only [BitVec.toBEBytes, List.getElem_reverse]
  rw [BitVec.getElem_toLEBytes_eq_getElem _ _ _ _ hj (by rw [hl]; omega)]
  interval_cases i <;> simp [hl] <;> rw [BitVec.getLsbD_eq_getElem (by omega)]

/-- The block `keystream` builds for counter `lane32 J 0 + n`, from `ivec`
holding counter block `J`, is counter block `inc32 J n`. -/
theorem ctr_blockQ (J : Quad32) (ivec a : Std.Array U8 16#usize) (hiv : blockQ ivec = reverseBytesQuad32 J)
    (n : Nat) (ha : ∀ m < 12, a.val[m]! = ivec.val[m]!)
    (hb : ∀ m < 4, (a.val[12 + m]!).bv = (lane32 J 0 + BitVec.ofNat 32 n).toBEBytes[m]!) :
    blockQ a = reverseBytesQuad32 (inc32 J n) := by
  apply eq_of_byte_eq; intro m hm
  rw [blockQ, byte_ofBytes _ hm, byte_reverseBytes _ hm]
  by_cases h12 : m < 12
  · have hv : ivec.val[m]!.bv = byte (blockQ ivec) m := by rw [blockQ, byte_ofBytes _ hm]
    rw [ha m h12, hv, hiv, byte_reverseBytes _ hm]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [getLsbD_byte _ _ hj, inc32, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    rw [ite_eq_right (by omega)]
    simp [show 8 * (15 - m) + j - 32 < 96 by omega, show 32 + (8 * (15 - m) + j - 32) = 8 * (15 - m) + j by omega]
  · obtain ⟨k, rfl⟩ : ∃ k, m = 12 + k := ⟨m - 12, by omega⟩
    rw [hb k (by omega), inc32_eq, toBEBytes_32]
    generalize lane32 J 0 + BitVec.ofNat 32 n = c
    have hk : k < 4 := by omega
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [getLsbD_byte _ _ hj]
    interval_cases k <;> simp [hj] <;> rw [BitVec.getLsbD_append, ite_eq_left (by omega)]

/-! ## The keystream -/

theorem schedule_keystream_loop_spec (J : Quad32) (ivec : Std.Array U8 16#usize) (hiv : blockQ ivec = reverseBytesQuad32 J)
    (n : Nat) (ctr : U32) (hc : ctr.bv = lane32 J 0 + BitVec.ofNat 32 n)
    (iter : core.ops.range.Range Usize) (ivs : Std.Array (Std.Array U8 16#usize) batchBlocksU)
    (hs : iter.start.val ≤ batchBlocks) (he : iter.end.val = batchBlocks)
    (hdone : ∀ k < iter.start.val, blockQ ivs.val[k]! = reverseBytesQuad32 (inc32 J (n + k)))
    (hrest : ∀ k < batchBlocks, iter.start.val ≤ k → ivs.val[k]! = ivec) :
    Schedule.keystream_loop iter ctr ivs ⦃ r =>
      ∀ k < batchBlocks, blockQ r.val[k]! = reverseBytesQuad32 (inc32 J (n + k)) ⦄ := by
  unfold Schedule.keystream_loop
  apply loop.spec_decr_nat (fun x => batchBlocks - x.1.start.val)
    (fun x => x.1.start.val ≤ batchBlocks ∧ x.1.end.val = batchBlocks ∧
      (∀ k < x.1.start.val, blockQ x.2.val[k]! = reverseBytesQuad32 (inc32 J (n + k))) ∧
      ∀ k < batchBlocks, x.1.start.val ≤ k → x.2.val[k]! = ivec)
  · rintro ⟨it, st⟩ ⟨hs, he, hd, hr⟩
    simp only at hs he hd hr ⊢
    unfold Schedule.keystream_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst', hen⟩
      subst ho
      step*
      have hi2 : i2.bv = lane32 J 0 + BitVec.ofNat 32 (n + it.start.val) := by
        have hi1 : i1.bv = BitVec.ofNat 32 it.start.val := by
          apply BitVec.eq_of_toNat_eq
          simp [i1_post]
        rw [i2_post, core.num.U32.wrapping_add_bv_eq, hc, hi1, BitVec.add_assoc, BitVec.ofNat_add]
      have hsti : st.val[it.start.val]! = ivec := hr _ (by omega) le_rfl
      have hfin : (index_mut_back3 a8).val = st.val.set it.start.val a8 := by
        simp [index_mut_back3_post, index_mut_back2_post, index_mut_back1_post, index_mut_back_post]
      have ha8 : a8.val = (((ivec.val.set 12 c0).set 13 c1).set 14 c2).set 15 c3 := by
        rw [getElem!_pos st.val it.start.val (by simp; omega)] at hsti
        simp [a8_post, a7_post, a6_post, a5_post, a4_post, a3_post, a2_post, a1_post, index_mut_back2_post,
          index_mut_back1_post, index_mut_back_post, hsti]
      have hq : blockQ a8 = reverseBytesQuad32 (inc32 J (n + it.start.val)) := by
        apply ctr_blockQ J ivec a8 hiv
        · intro m hm
          rw [ha8]
          simp [List.getElem!_eq_getElem?_getD, show (12 : ℕ) ≠ m by omega,
            show (13 : ℕ) ≠ m by omega, show (14 : ℕ) ≠ m by omega, show (15 : ℕ) ≠ m by omega]
        · intro m hm
          have hab : ∀ m < 4, (a.val[m]!).bv = i2.bv.toBEBytes[m]! := by
            intro m hm
            have hl : m < i2.bv.toBEBytes.length := by simp [BitVec.toBEBytes_length]; omega
            rw [getElem!_pos a.val m (by simp; omega), getElem!_pos _ m hl]
            simp only [a_post, List.getElem_map]
          have e : ∀ m < 4, a8.val[12 + m]! = a.val[m]! := by
            intro m hm; rw [ha8]; interval_cases m <;> simp [c0_post, c1_post, c2_post, c3_post]
          rw [e m hm, hab m hm, hi2]
      refine ⟨by omega, by rw [hen]; omega, ?_, ?_, by omega⟩
      · intro k hk
        rw [hfin]
        by_cases hki : k = it.start.val
        · subst hki
          rw [getElem!_pos _ _ (by simp; omega)]
          simpa using hq
        · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD]
          exact hd k (by omega)
      · intro k hk hk'
        rw [hfin, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega), ← List.getElem!_eq_getElem?_getD]
        exact hr k hk (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      intro k hk
      exact hd k (by omega)
  · exact ⟨hs, he, hdone, hrest⟩

/-- `keystream` is GCTR's keystream for the first `todo` blocks from counter
block `inc32 J n`, given `ivec` holds `J` and `ctr` its low word plus `n`. -/
theorem schedule_keystream_spec (alg : Algorithm) (kw : List (BitVec 32)) (sch : Schedule) (hs : ScheduleIs alg kw sch)
    (J : Quad32) (ivec : Std.Array U8 16#usize) (hiv : blockQ ivec = reverseBytesQuad32 J)
    (n : Nat) (ctr : U32) (hc : ctr.bv = lane32 J 0 + BitVec.ofNat 32 n) (todo : Usize) (ht : todo.val ≤ batchBlocks) :
    sch.keystream ivec ctr todo ⦃ r =>
      ∀ k < todo.val, ∀ m < 16, (r.val[k]!).val[m]!.bv = ksByte alg kw J (16 * (n + k) + m) ⦄ := by
  unfold Schedule.keystream
  simp only [word.BATCH_SIZE]
  step with schedule_keystream_loop_spec J ivec hiv n ctr hc { start := 0#usize, «end» := batchBlocksU } (Std.Array.repeat batchBlocksU ivec)
    (by simp) (by simp) (by intro k hk; simp at hk) (by intro k hk _; rw [getElem!_pos _ k (by simp; omega)]; simp only [Std.Array.repeat_val, List.getElem_replicate])
    as ⟨ivs, hivs⟩
  step as ⟨sl, hsl, hsll⟩
  have hsll' : sl.val.length = todo.val := by simpa [Slice.length] using hsll
  step with ctr_to_batch_spec sl (by omega) as ⟨b, hb⟩
  step with encrypt_batch_aes alg kw sch hs b as ⟨b1, hb1⟩
  step with Array.index_mut_SliceIndexRangeToUsizeSlice (Std.Array.repeat batchBlocksU (Std.Array.repeat 16#usize 0#u8))
    { «end» := todo } (by scalar_tac) as ⟨s1, back, hs1, hs1l, hback⟩
  have hs1l' : s1.val.length = todo.val := by simpa [Slice.length] using hs1l
  step with ctr_from_batch_spec s1 b1 (by omega) as ⟨s2, hs2l, hs2⟩
  intro k hk m hm
  have hbyte : (s2.val[k]!).val[m]!.bv = byte (blockQ s2.val[k]!) m := by rw [blockQ, byte_ofBytes _ hm]
  have hslk : sl.val[k]! = ivs.val[k]! := by
    rw [hsl, List.getElem!_slice 0 todo.val k _ ⟨by simp; omega, by omega⟩]
    simp [Std.Array.to_slice]
  rw [hback s2, List.getElem!_setSlice!_middle _ _ 0 k ⟨by omega, by omega, by simp; omega⟩, Nat.sub_zero, hbyte,
    hs2 k (by omega), hb1 k (by omega), hb k (by omega), hslk, hivs k (by omega), ksByte,
    show (16 * (n + k) + m) / 16 = n + k by omega, show (16 * (n + k) + m) % 16 = m by omega]

/-! ## `ctr32` -/

theorem fromBE4 (a b c d : BitVec 8) (h : 8 * [a, b, c, d].length = 32) :
    (BitVec.fromBEBytes [a, b, c, d]).cast h = a ++ b ++ c ++ d := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_cast, BitVec.fromBEBytes, BitVec.toNat_cast]
  show (BitVec.fromLEBytes [d, c, b, a]).toNat = _
  have e : (BitVec.fromLEBytes [d, c, b, a]).toNat = (BitVec.fromLEBytes [d, c, b, a] : BitVec 32).toNat := rfl
  rw [e, ← BitVec.toNat_eq]
  simp only [BitVec.fromLEBytes, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul]
  bv_decide

/-- The counter `ivec`'s last four bytes hold, big-endian, is its block's low word. -/
theorem ivec_ctr (J : Quad32) (ivec : Std.Array U8 16#usize) (hiv : blockQ ivec = reverseBytesQuad32 J) :
    ivec.val[12]!.bv ++ ivec.val[13]!.bv ++ ivec.val[14]!.bv ++ ivec.val[15]!.bv = lane32 J 0 := by
  have hj : J = reverseBytesQuad32 (blockQ ivec) := by rw [hiv, reverseBytesQuad32_involutive]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [getLsbD_lane32, hj, getLsbD_reverseBytesQuad32 _ (by omega), blockQ, getLsbD_ofBytes _ (by omega)]
  simp only [BitVec.getLsbD_append, hk, decide_true, Bool.true_and]
  interval_cases k <;> simp

/-- One batch's bytes from `iter.start` on, XORed with the keystream. -/
theorem ctr32_inner_spec (alg : Algorithm) (kw : List (BitVec 32)) (J : Quad32) (n : Usize)
    (stream : Std.Array (Std.Array U8 16#usize) batchBlocksU)
    (hst : ∀ k < batchBlocks, ∀ m < 16, (stream.val[k]!).val[m]!.bv = ksByte alg kw J (16 * (batchBlocks * n.val + k) + m))
    (c0 : Slice (Std.Array U8 batchBytesU)) (hn : n.val < c0.length)
    (iter : core.ops.range.Range Usize) (chunks : Slice (Std.Array U8 batchBytesU))
    (hs : iter.start.val ≤ batchBytes) (he : iter.end.val = batchBytes) (hl : chunks.length = c0.length)
    (hother : ∀ q, q ≠ n.val → chunks.val[q]! = c0.val[q]!)
    (hdone : ∀ i < batchBytes, (chunks.val[n.val]!).val[i]!.bv = if i < iter.start.val then
      (c0.val[n.val]!).val[i]!.bv ^^^ ksByte alg kw J (batchBytes * n.val + i) else (c0.val[n.val]!).val[i]!.bv) :
    Schedule.ctr32_loop0_loop0 iter chunks n stream ⦃ r => r.length = c0.length ∧
      (∀ q, q ≠ n.val → r.val[q]! = c0.val[q]!) ∧
      ∀ i < batchBytes, (r.val[n.val]!).val[i]!.bv = (c0.val[n.val]!).val[i]!.bv ^^^ ksByte alg kw J (batchBytes * n.val + i) ⦄ := by
  unfold Schedule.ctr32_loop0_loop0
  apply loop.spec_decr_nat (fun x => batchBytes - x.1.start.val)
    (fun x => x.1.start.val ≤ batchBytes ∧ x.1.end.val = batchBytes ∧ x.2.length = c0.length ∧
      (∀ q, q ≠ n.val → x.2.val[q]! = c0.val[q]!) ∧
      ∀ i < batchBytes, (x.2.val[n.val]!).val[i]!.bv = if i < x.1.start.val then
        (c0.val[n.val]!).val[i]!.bv ^^^ ksByte alg kw J (batchBytes * n.val + i) else (c0.val[n.val]!).val[i]!.bv)
  · rintro ⟨it, ch⟩ ⟨hs, he, hl, ho, hd⟩
    simp only at hs he hl ho hd ⊢
    unfold Schedule.ctr32_loop0_loop0.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho', hst', hen⟩
      subst ho'
      step*
      have hnl : n.val < ch.val.length := by simp only [Slice.length] at hl hn; omega
      have hfin : (index_mut_back a3).val = ch.val.set n.val a3 := by simp [index_mut_back_post]
      have ha2 : a2 = ch.val[n.val]! := by rw [a2_post, getElem!_pos ch.val n.val hnl]
      have hi4 : i4 = (ch.val[n.val]!).val[it.start.val]! := by
        rw [i4_post, a1_post, getElem!_pos ch.val n.val hnl, getElem!_pos _ it.start.val (by simp; omega)]
      have hi3 : i3.bv = ksByte alg kw J (batchBytes * n.val + it.start.val) := by
        have h1 : i3 = (stream.val[it.start.val / 16]!).val[it.start.val % 16]! := by
          rw [i3_post, a_post, getElem!_pos stream.val (it.start.val / 16) (by simp; omega),
            getElem!_pos _ (it.start.val % 16) (by simp; omega)]
          simp only [i1_post, i2_post]
        rw [h1, hst _ (by omega) _ (by omega)]
        congr 1; omega
      have ha3 : ∀ i < batchBytes, a3.val[i]! = if i = it.start.val then i5 else (ch.val[n.val]!).val[i]! := by
        intro i hi
        rw [a3_post, ha2]
        split
        · rename_i h
          rw [h, Std.Array.set_val_eq, getElem!_pos _ _ (by simp; omega), List.getElem_set_self]
        · simp [Std.Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ‹_›)]
      refine ⟨by omega, by rw [hen]; omega, by simp [Slice.length, hfin] at hl ⊢; omega, ?_, ?_, by omega⟩
      · intro q hq
        rw [hfin, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hq), ← List.getElem!_eq_getElem?_getD]
        exact ho q hq
      · intro i hi
        rw [hfin, getElem!_pos _ n.val (by simp; omega), List.getElem_set_self, ha3 i hi]
        by_cases hie : i = it.start.val
        · rw [ite_eq_left hie, ite_eq_left (by omega)]
          refine Eq.trans i5_post1 ?_
          have h1 := hd _ hi
          rw [ite_eq_right (by omega)] at h1
          subst hie
          rw [← hi3, ← h1, hi4]
        · rw [ite_eq_right hie, hd i hi]
          by_cases hlt2 : i < it.start.val
          · rw [ite_eq_left hlt2, ite_eq_left (by omega)]
          · rw [ite_eq_right hlt2, ite_eq_right (by omega)]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      simp only [WP.spec_ok]
      refine ⟨hl, ho, fun i hi => ?_⟩
      rw [hd i hi, ite_eq_left (by omega)]
  · exact ⟨hs, he, hl, hother, hdone⟩

/-- Whole batches from `iter.start` on, each XORed with the keystream
of the counter blocks `keystream` makes for it. -/
theorem ctr32_loop0_spec (alg : Algorithm) (kw : List (BitVec 32)) (sch : Schedule) (hk : ScheduleIs alg kw sch)
    (J : Quad32) (ivec : Std.Array U8 16#usize) (hiv : blockQ ivec = reverseBytesQuad32 J)
    (c0 : Slice (Std.Array U8 batchBytesU)) (iter : core.ops.range.Range Usize) (ctr : U32)
    (chunks : Slice (Std.Array U8 batchBytesU))
    (hs : iter.start.val ≤ c0.length) (he : iter.end.val = c0.length) (hl : chunks.length = c0.length)
    (hc : ctr.bv = lane32 J 0 + BitVec.ofNat 32 (batchBlocks * iter.start.val))
    (hd : ∀ q < c0.length, ∀ i < batchBytes, (chunks.val[q]!).val[i]!.bv = if q < iter.start.val then
      (c0.val[q]!).val[i]!.bv ^^^ ksByte alg kw J (batchBytes * q + i) else (c0.val[q]!).val[i]!.bv) :
    Schedule.ctr32_loop0 iter sch ivec ctr chunks ⦃ r =>
      r.1.bv = lane32 J 0 + BitVec.ofNat 32 (batchBlocks * c0.length) ∧ r.2.length = c0.length ∧
      ∀ q < c0.length, ∀ i < batchBytes,
        (r.2.val[q]!).val[i]!.bv = (c0.val[q]!).val[i]!.bv ^^^ ksByte alg kw J (batchBytes * q + i) ⦄ := by
  unfold Schedule.ctr32_loop0
  apply loop.spec_decr_nat (fun x => c0.length - x.1.start.val)
    (fun x => x.1.start.val ≤ c0.length ∧ x.1.end.val = c0.length ∧ x.2.2.length = c0.length ∧
      x.2.1.bv = lane32 J 0 + BitVec.ofNat 32 (batchBlocks * x.1.start.val) ∧
      ∀ q < c0.length, ∀ i < batchBytes, (x.2.2.val[q]!).val[i]!.bv = if q < x.1.start.val then
        (c0.val[q]!).val[i]!.bv ^^^ ksByte alg kw J (batchBytes * q + i) else (c0.val[q]!).val[i]!.bv)
  · rintro ⟨it, ct, ch⟩ ⟨hs, he, hl, hc, hd⟩
    simp only at hs he hl hc hd ⊢
    unfold Schedule.ctr32_loop0.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho', hst', hen⟩
      subst ho'
      simp only [word.BATCH_SIZE]
      step with schedule_keystream_spec alg kw sch hk J ivec hiv (batchBlocks * it.start.val) ct hc batchBlocksU (by simp) as ⟨st, hstr⟩
      step as ⟨i, hi⟩
      step with ctr32_inner_spec alg kw J it.start st (fun k hk m hm => by
          rw [hstr k (by simpa using hk) m hm]) ch (by omega) { start := 0#usize, «end» := i } ch
        (by simp) (by simp [hi]) rfl (fun _ _ => rfl) (fun i _ => by simp) as ⟨ch1, hl1, ho1, hd1⟩
      step*
      refine ⟨by omega, by rw [hen]; omega, by omega, ?_, ?_, by omega⟩
      · rw [ctr1_post, core.num.U32.wrapping_add_bv_eq, hc, BitVec.add_assoc, hst']
        congr 1
        rw [show batchBlocks * (it.start.val + 1) = batchBlocks * it.start.val + batchBlocks by omega, BitVec.ofNat_add]
        congr 1
        apply BitVec.eq_of_toNat_eq
        simp [i1_post]
      · intro q hq m hm
        by_cases hqs : q = it.start.val
        · subst hqs
          rw [hd1 m hm, hd _ hq m hm, ite_eq_right (by omega), ite_eq_left (by omega)]
        · rw [ho1 q hqs, hd q hq m hm]
          by_cases hq2 : q < it.start.val
          · rw [ite_eq_left hq2, ite_eq_left (by omega)]
          · rw [ite_eq_right hq2, ite_eq_right (by omega)]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      simp only [WP.spec_ok]
      refine ⟨by rw [hc, show it.start.val = c0.length by omega], hl, fun q hq i hi => ?_⟩
      rw [hd q hq i hi, ite_eq_left (by omega)]
  · exact ⟨hs, he, hl, hc, hd⟩

/-- The bytes past the last whole chunk, from `iter.start` on, XORed with the
keystream of the last, possibly partial, batch. -/
theorem ctr32_loop1_spec (alg : Algorithm) (kw : List (BitVec 32)) (J : Quad32)
    (stream : Std.Array (Std.Array U8 16#usize) batchBlocksU) (base todo : Nat) (htodo : todo ≤ batchBlocks)
    (hst : ∀ k < todo, ∀ m < 16, (stream.val[k]!).val[m]!.bv = ksByte alg kw J (16 * (base + k) + m))
    (t0 : Slice U8) (ht : t0.length ≤ 16 * todo) (iter : core.ops.range.Range Usize) (tail : Slice U8)
    (hs : iter.start.val ≤ t0.length) (he : iter.end.val = t0.length) (hl : tail.length = t0.length)
    (hd : ∀ i < t0.length, tail.val[i]!.bv = if i < iter.start.val then
      t0.val[i]!.bv ^^^ ksByte alg kw J (16 * base + i) else t0.val[i]!.bv) :
    Schedule.ctr32_loop1 iter tail stream ⦃ r => r.length = t0.length ∧
      ∀ i < t0.length, r.val[i]!.bv = t0.val[i]!.bv ^^^ ksByte alg kw J (16 * base + i) ⦄ := by
  unfold Schedule.ctr32_loop1
  apply loop.spec_decr_nat (fun x => t0.length - x.1.start.val)
    (fun x => x.1.start.val ≤ t0.length ∧ x.1.end.val = t0.length ∧ x.2.length = t0.length ∧
      ∀ i < t0.length, x.2.val[i]!.bv = if i < x.1.start.val then
        t0.val[i]!.bv ^^^ ksByte alg kw J (16 * base + i) else t0.val[i]!.bv)
  · rintro ⟨it, tl⟩ ⟨hs, he, hl, hd⟩
    simp only at hs he hl hd ⊢
    unfold Schedule.ctr32_loop1.body
    have e0 : t0.length = t0.val.length := rfl
    have e1 : tl.length = tl.val.length := rfl
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho', hst', hen⟩
      subst ho'
      step*
      have hi3 : i3.bv = ksByte alg kw J (16 * base + it.start.val) := by
        have h1 : i3 = (stream.val[it.start.val / 16]!).val[it.start.val % 16]! := by
          rw [i3_post, a_post, getElem!_pos stream.val (it.start.val / 16) (by simp; omega),
            getElem!_pos _ (it.start.val % 16) (by simp; omega)]
          simp only [i1_post, i2_post]
        rw [h1, hst _ (by omega) _ (by omega)]
        congr 1; omega
      have hi4 : i4 = tl.val[it.start.val]! := by
        rw [i4_post, getElem!_pos tl.val it.start.val (by simp [Slice.length] at hl; omega)]
      refine ⟨by omega, by rw [hen]; omega, by simp [s_post, Slice.length] at hl ⊢; omega, ?_, by omega⟩
      intro i hi
      rw [s_post, Slice.set_val_eq]
      by_cases hie : i = it.start.val
      · subst hie
        rw [getElem!_pos _ _ (by simp [Slice.length] at hl ⊢; omega), List.getElem_set_self, ite_eq_left (by omega)]
        refine Eq.trans i5_post1 ?_
        have h1 := hd _ hi
        rw [ite_eq_right (by omega)] at h1
        rw [← hi3, ← h1, hi4]
      · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hie), ← List.getElem!_eq_getElem?_getD,
          hd i hi]
        by_cases hlt2 : i < it.start.val
        · rw [ite_eq_left hlt2, ite_eq_left (by omega)]
        · rw [ite_eq_right hlt2, ite_eq_right (by omega)]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      simp only [WP.spec_ok]
      refine ⟨hl, fun i hi => ?_⟩
      rw [hd i hi, ite_eq_left (by omega)]
  · exact ⟨hs, he, hl, hd⟩

theorem div_ceil_spec (a b : Usize) (hb : b.val ≠ 0) :
    core.num.Usize.div_ceil a b ⦃ r => r.val = (a.val + b.val - 1) / b.val ⦄ := by
  simp [core.num.Usize.div_ceil, hb]

/-- `ctr32` XORs GCTR's keystream from counter block `J` into `inout`, given
`ivec` holds `J`. -/
theorem ctr32_spec (alg : Algorithm) (kw : List (BitVec 32)) (sch : Schedule) (hk : ScheduleIs alg kw sch)
    (J : Quad32) (ivec : Std.Array U8 16#usize) (hiv : blockQ ivec = reverseBytesQuad32 J) (inout : Slice U8) :
    sch.ctr32 ivec inout ⦃ r => r.length = inout.length ∧
      ∀ j < inout.length, r.val[j]!.bv = inout.val[j]!.bv ^^^ ksByte alg kw J j ⦄ := by
  unfold Schedule.ctr32
  step*
  have hmax := Slice.length_ineq inout
  have hv : c0.bv ++ c1.bv ++ c2.bv ++ c3.bv = lane32 J 0 := by
    rw [← ivec_ctr J ivec hiv, c0_post, c1_post, c2_post, c3_post, getElem!_pos ivec.val 12 (by simp),
      getElem!_pos ivec.val 13 (by simp), getElem!_pos ivec.val 14 (by simp), getElem!_pos ivec.val 15 (by simp)]
  have hctr : ctr.bv = lane32 J 0 + BitVec.ofNat 32 (batchBlocks * (0#usize : Usize).val) := by
    rw [show (batchBlocks * (0#usize : Usize).val) = 0 from rfl, BitVec.add_zero, ← hv]
    exact ctr_post.trans (fromBE4 _ _ _ _ _)
  step with ctr32_loop0_spec alg kw sch hk J ivec hiv chunks { start := 0#usize, «end» := chunks.len } ctr chunks
    (by simp) (by simp [Slice.len, Slice.length]) rfl hctr (fun q _ i _ => by simp) as ⟨ctr1, chunks1, hc1, hl1, hd1⟩
  have htl : tail.length = inout.length - inout.length / batchBytes * batchBytes := by
    rw [Slice.length, chunks_post2]; simp [Slice.length]
  have hlen : ∀ t : Slice U8, t.length = tail.length →
      (chunks1.val.flatMap (·.val) ++ t.val).length ≤ Usize.max := by
    intro t ht
    have h1 := length_flatMapN chunks1.val
    simp only [List.length_append, h1, show (batchBytesU : Usize).val = batchBytes from rfl]
    simp only [Slice.length] at ht hl1 chunks_post htl ⊢
    omega
  step as ⟨b, hb⟩
  split
  · rename_i hbt
    have h0 : tail.length = 0 := by simpa [hbt] using hb
    simp only [WP.spec_ok]
    exact chunks_assemble (by decide) (ksByte alg kw J) inout chunks chunks1 tail tail chunks_post chunks_post1 chunks_post2 hl1 hd1 rfl
      (fun i hi => absurd hi (by omega)) _ (chunks_post3 _ _ (hlen tail rfl))
  · rename_i hbt
    have hne : tail.length ≠ 0 := by simpa [hb] using hbt
    have hshort : tail.length < batchBytes := by omega
    step with div_ceil_spec tail.len 16#usize (by decide) as ⟨i2, hi2⟩
    have hi2' : i2.val = (tail.length + 15) / 16 := by rw [hi2]; simp [Slice.length]
    step with schedule_keystream_spec alg kw sch hk J ivec hiv (batchBlocks * chunks.length) ctr1 hc1 i2 (by omega) as ⟨st, hst⟩
    step with ctr32_loop1_spec alg kw J st (batchBlocks * chunks.length) i2.val (by omega) hst tail (by omega)
      { start := 0#usize, «end» := tail.len } tail (by simp) (by simp [Slice.length]) rfl (fun i _ => by simp)
      as ⟨t1, ht1l, ht1⟩
    exact chunks_assemble (by decide) (ksByte alg kw J) inout chunks chunks1 tail t1 chunks_post chunks_post1 chunks_post2 hl1 hd1 ht1l
      (fun i hi => by rw [ht1 i hi, show 16 * (batchBlocks * chunks.length) + i = batchBytes * chunks.length + i by omega]; rfl) _
      (chunks_post3 _ _ (hlen t1 ht1l))

end rind.x86_64.low.x86_64.aes_nohw
