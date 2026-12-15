module
public import Rind.X86_64.AesNohwCipher
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd
set_option linter.dupNamespace false

/-! # Packing the SSE2 AES batch

A compact block takes one register. Each input or output loop visits
exactly the requested prefix of the eight registers. The transpose and
cipher work on the whole batch, including any unused positions.
-/

namespace rind.x86_64.low.x86_64.aes_nohw

/-- A compact input block overwrites the selected register, leaving the others alone. -/
theorem set_spec (b : Batch) (block : Std.Array core.core_arch.x86.__m128i 1#usize)
    (i : Usize) (hi : i.val < 8) :
    b.set block i ⦃ r => ∀ j < 8,
      r.compact j = if j = i.val then block.val[0]! else b.compact j ⦄ := by
  unfold Batch.set Batch.set_loop
  apply loop.spec_decr_nat (fun x => 1 - x.1.start.val)
    (fun x => x.1.start.val ≤ 1 ∧ x.1.end.val = 1 ∧
      (x.1.start.val = 0 → x.2 = b) ∧ (x.1.start.val = 1 → ∀ j < 8,
        x.2.compact j = if j = i.val then block.val[0]! else b.compact j))
  · rintro ⟨it, st⟩ ⟨hs, he, h0, h1⟩
    simp only at hs he h0 h1 ⊢
    unfold Batch.set_loop.body
    by_cases hlt : it.start.val < it.end.val
    · have hz : it.start.val = 0 := by omega
      rw [h0 hz]
      step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      step with Array.index_usize_spec block it.start (by simp; omega) as ⟨x, hx⟩
      simp only [word.BATCH_SIZE]
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step with Array.update_spec as ⟨a, ha⟩
      have hen' : it'.end.val = 1 := by rw [hen, he]
      have hn : i2.val = i.val := by scalar_tac
      have hx' : x = block.val[0]! := by rw [hx, getElem!_pos _ _ (by simp)]; simp [hz]
      refine ⟨by omega, hen', by intro; omega, ?_, by omega⟩
      intro _ j hj
      simp only [Batch.compact, ha, Array.set_val_eq, hn, hx']
      by_cases h : j = i.val
      · simp [h, hi]
      · simp [List.getElem!_eq_getElem?_getD, h, Ne.symm h]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      simpa only [WP.spec_ok] using h1 (by omega)
  · simp [word.BLOCK_WORDS]

/-- Read the complete register in slot `i`. -/
theorem get_spec (b : Batch) (i : Usize) (hi : i.val < 8) :
    b.get i ⦃ r => r.val[0]! = b.compact i.val ⦄ := by
  simp only [Batch.get, word.ZERO, word.splat, bind_ok, Batch.get_loop]
  apply loop.spec_decr_nat (fun x => 1 - x.1.start.val)
    (fun x => x.1.start.val ≤ 1 ∧ x.1.end.val = 1 ∧ (x.1.start.val = 1 → x.2.val[0]! = b.compact i.val))
  · rintro ⟨it, st⟩ ⟨hs, he, h1⟩
    simp only at hs he h1 ⊢
    unfold Batch.get_loop.body
    by_cases hlt : it.start.val < it.end.val
    · have hz : it.start.val = 0 := by omega
      step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      simp only [word.BATCH_SIZE]
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step with Array.index_usize_spec b.w i2 (by simp; scalar_tac) as ⟨x, hx⟩
      step with Array.update_spec as ⟨a, ha⟩
      have hen' : it'.end.val = 1 := by rw [hen, he]
      have hn : i2.val = i.val := by scalar_tac
      refine ⟨by omega, hen', ?_, by omega⟩
      intro _
      simp [Batch.compact, ha, Array.set_val_eq, hz, hx, hn, hi]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      simpa only [WP.spec_ok] using h1 (by omega)
  · simp [word.BLOCK_WORDS]

private theorem to_batch_loop_spec (input : Slice (Std.Array U8 16#usize)) (hn : input.val.length ≤ 8)
    (b : Batch) :
    to_batch_loop { start := 0#usize, «end» := input.len } input b ⦃ r =>
      ∀ i < input.val.length, r.compact i = loadBytes input.val[i]!.val ⦄ := by
  unfold to_batch_loop
  apply loop.spec_decr_nat (fun x => input.val.length - x.1.start.val)
    (fun x => x.1.start.val ≤ input.val.length ∧ x.1.end.val = input.val.length ∧
      ∀ i < x.1.start.val, x.2.compact i = loadBytes input.val[i]!.val)
  · rintro ⟨it, st⟩ ⟨hs, he, hst⟩
    simp only at hs he hst ⊢
    unfold to_batch_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst', hen⟩
      subst ho
      step with Slice.index_usize_spec input it.start (by scalar_tac) as ⟨a, ha⟩
      simp only [word.compact_block, bind_ok]
      step with set_spec st _ it.start (by omega) as ⟨o1, ho1⟩
      have hen' : it'.end.val = it.end.val := by rw [hen]
      refine ⟨by omega, by omega, ?_, by omega⟩
      intro i hi
      rw [ho1 i (by omega)]
      split
      · subst i
        rw [ha, getElem!_pos _ it.start.val (by omega)]
        simp [Std.Array.make]
      · exact hst i (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      intro i hi
      exact hst i (by omega)
  · simp

/-- Pack up to eight input blocks into their bit planes. -/
theorem to_batch_spec (input : Slice (Std.Array U8 16#usize)) (hn : input.val.length ≤ 8) :
    to_batch input ⦃ r => ∀ i < input.val.length, r.block i = loadBytes input.val[i]!.val ⦄ := by
  simp only [to_batch, word.BATCH_SIZE, EMPTY, word.ZERO, word.splat, bind_ok]
  step*
  step with to_batch_loop_spec input hn _ as ⟨out, hout⟩
  apply WP.spec_mono (transpose_spec out)
  intro r hr i hi
  rw [hr i (by omega), hout i hi]

private theorem from_batch_loop_spec (copy : Batch) (out : Slice (Std.Array U8 16#usize))
    (hn : out.val.length ≤ 8) :
    from_batch_loop { start := 0#usize, «end» := out.len } out copy ⦃ r =>
      r.val.length = out.val.length ∧ ∀ i < out.val.length, r.val[i]! = storeBytes (copy.compact i) ⦄ := by
  unfold from_batch_loop
  apply loop.spec_decr_nat (fun x => out.val.length - x.1.start.val)
    (fun x => x.1.start.val ≤ out.val.length ∧ x.1.end.val = out.val.length ∧
      x.2.val.length = out.val.length ∧ ∀ i < x.1.start.val, x.2.val[i]! = storeBytes (copy.compact i))
  · rintro ⟨it, st⟩ ⟨hs, he, hl, hst⟩
    simp only at hs he hl hst ⊢
    unfold from_batch_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst', hen⟩
      subst ho
      step with Slice.index_mut_usize_spec st it.start (by scalar_tac) as ⟨a, back, ha, hback⟩
      step with get_spec copy it.start (by omega) as ⟨c, hc⟩
      simp only [word.uncompact_block, bind_ok, WP.spec_ok, hc]
      have hen' : it'.end.val = it.end.val := by rw [hen]
      refine ⟨by omega, by omega, by simp [hback, hl], ?_, by omega⟩
      intro i hi
      simp only [hback, Slice.set_val_eq]
      by_cases hii : i = it.start.val
      · subst hii
        simp [show it.start.val < st.val.length by omega]
      · have hold := hst i (by omega)
        simpa [List.getElem!_eq_getElem?_getD, hii, Ne.symm hii] using hold
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      exact ⟨hl, fun i hi => hst i (by omega)⟩
  · simp

/-- Unpack as many blocks as the output slice holds. -/
theorem from_batch_spec (out : Slice (Std.Array U8 16#usize)) (b : Batch) (hn : out.val.length ≤ 8) :
    from_batch out b ⦃ r =>
      r.val.length = out.val.length ∧ ∀ i < out.val.length, r.val[i]! = storeBytes (b.block i) ⦄ := by
  simp only [from_batch, word.BATCH_SIZE]
  step*
  step with untranspose_spec b as ⟨t, ht⟩
  apply WP.spec_mono (from_batch_loop_spec t out hn)
  rintro r ⟨hl, hr⟩
  exact ⟨hl, fun i hi => by rw [hr i hi, ht i (by omega)]⟩

/-- The one-block entry point uses slot zero of the batch. -/
theorem encrypt_block_spec (s : Schedule) (block : Std.Array U8 16#usize)
    (alg : Algorithm) (hn : s.rounds.val = nr alg) :
    s.encrypt_block block ⦃ r =>
      r = storeBytes (evalCipher alg (loadBytes block.val) (s.roundKeys 0)) ⦄ := by
  unfold Schedule.encrypt_block
  simp only [lift, bind_ok]
  step with to_batch_spec as ⟨b, hb⟩
  have hb0 : b.block 0 = loadBytes block.val := by
    simpa [Array.to_slice, Array.make] using hb 0 (by simp [Array.to_slice, Array.make])
  step with encrypt_batch_spec s b alg hn as ⟨b1, hb1⟩
  simp only [Array.to_slice_mut]
  step with from_batch_spec as ⟨o, hol, ho⟩
  have hl1 : o.val.length = 1 := by simpa [Array.to_slice, Array.make] using hol
  have ho0 : o.val[0]! = storeBytes (b1.block 0) := ho 0 (by simp [Array.to_slice, Array.make])
  step with Array.index_usize_spec as ⟨r, hr⟩
  have hfs : (Std.Array.from_slice (Std.Array.make 1#usize [block]) o).val = o.val := by
    simp [Std.Array.from_slice, hl1]
  have : r = o.val[0]! := by
    rw [hr]; simp only [hfs]; rw [getElem!_pos o.val 0 (by omega)]
  rw [this, ho0, hb1 0 (by omega), hb0]

/-- The reverse cipher overwrites the single block borrowed by `from_mut`. -/
theorem decrypt_block_spec (s : Schedule) (block : Std.Array U8 16#usize)
    (alg : Algorithm) (hn : s.rounds.val = nr alg) :
    s.decrypt_block block ⦃ r =>
      r = storeBytes (eqInvCipher alg (loadBytes block.val)
        (eqInvRoundKeys alg ((s.roundKeys 0).take (nr alg + 1)))) ⦄ := by
  simp only [Schedule.decrypt_block, core.slice.raw.from_mut, bind_ok, uncurry_apply_pair]
  step with to_batch_spec as ⟨b, hb⟩
  have hb0 : b.block 0 = loadBytes block.val := by simpa using hb 0 (by simp)
  step with decrypt_batch_spec s b alg hn as ⟨b1, hb1⟩
  step with from_batch_spec as ⟨o, hol, ho⟩
  have ho0 := ho 0 (by simp)
  rw [← hb0, ← hb1 0 (by omega), ← ho0]
  cases h : o.val <;> simp_all

end rind.x86_64.low.x86_64.aes_nohw
