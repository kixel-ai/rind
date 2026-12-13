module
public import Rind.X86_64.AesNohwBatch
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale
set_option linter.dupNamespace false

/-! # The SSE2 batch cipher

Each bit position follows its own FIPS 197 cipher. Decryption walks
the same keys backwards, applying InvMixColumns after the key addition.
-/

namespace rind.x86_64.low.x86_64.aes_nohw

instance : Inhabited Batch := ⟨{ w := Std.Array.repeat 8#usize 0#128 }⟩

/-- The round keys a schedule holds for block `i` of a batch. -/
def Schedule.roundKeys (s : Schedule) (i : Nat) : List Quad32 :=
  s.keys.val.map (·.block i)

theorem roundKeys_get (s : Schedule) (i r : Nat) (hr : r < 15) :
    (s.roundKeys i)[r]! = (s.keys.val[r]!).block i := by
  have hl : r < s.keys.val.length := by simpa using hr
  rw [getElem!_pos s.keys.val r hl, Schedule.roundKeys, getElem!_pos _ r (by simpa using hl)]
  simp

/-- Rounds `iter.start` to `rounds - 1`, of a batch whose first `iter.start - 1` are done. -/
theorem encrypt_batch_loop_spec (s : Schedule) (init : Nat → Quad32)
    (iter : core.ops.range.Range Usize) (b : Batch)
    (hr : s.rounds.val ≤ 14) (h1 : 1 ≤ iter.start.val) (hs : iter.start.val ≤ s.rounds.val)
    (he : iter.end.val = s.rounds.val)
    (hb : ∀ i < 8, b.block i = evalRounds (init i) (s.roundKeys i) (iter.start.val - 1)) :
    Schedule.encrypt_batch_loop iter s.keys b ⦃ r =>
      ∀ i < 8, r.block i = evalRounds (init i) (s.roundKeys i) (s.rounds.val - 1) ⦄ := by
  unfold Schedule.encrypt_batch_loop
  apply loop.spec_decr_nat (fun x => s.rounds.val - x.1.start.val)
    (fun x => 1 ≤ x.1.start.val ∧ x.1.start.val ≤ s.rounds.val ∧ x.1.end.val = s.rounds.val ∧
      ∀ i < 8, x.2.block i = evalRounds (init i) (s.roundKeys i) (x.1.start.val - 1))
  · rintro ⟨it, st⟩ ⟨h1, hs, he, hst⟩
    simp only at h1 hs he hst ⊢
    unfold Schedule.encrypt_batch_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst', hen⟩
      subst ho
      step with sub_bytes_block st as ⟨b1, hb1⟩
      step with shift_rows_block b1 as ⟨b2, hb2⟩
      step with mix_columns_block b2 as ⟨b3, hb3⟩
      step with Array.index_usize_spec s.keys it.start (by simp; omega) as ⟨k, hk⟩
      step with add_round_key_block b3 k as ⟨b4, hb4⟩
      have hen' : it'.end.val = it.end.val := by rw [hen]
      refine ⟨by omega, by omega, by omega, ?_, by omega⟩
      intro i hi
      have hn : it'.start.val - 1 = (it.start.val - 1) + 1 := by omega
      rw [hb4 i hi, hb3 i hi, hb2 i hi, hb1 i hi, hst i hi, hn, evalRounds, evalRound,
        show it.start.val - 1 + 1 = it.start.val by omega, roundKeys_get s i _ (by omega), hk,
        getElem!_pos s.keys.val it.start.val (by simp; omega)]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      have hN : it.start.val = s.rounds.val := by omega
      simpa [hN] using hst
  · exact ⟨h1, hs, he, hb⟩

/-- `encrypt_batch` is the cipher on all eight blocks, under the schedule's round keys. -/
theorem encrypt_batch_spec (s : Schedule) (b : Batch) (alg : Algorithm) (hn : s.rounds.val = nr alg) :
    s.encrypt_batch b ⦃ r =>
      ∀ i < 8, r.block i = evalCipher alg (b.block i) (s.roundKeys i) ⦄ := by
  have h1 : 1 ≤ s.rounds.val := by rw [hn]; cases alg <;> decide
  have hr : s.rounds.val ≤ 14 := by rw [hn]; cases alg <;> decide
  unfold Schedule.encrypt_batch
  step with Array.index_usize_spec s.keys 0#usize (by simp) as ⟨k0, hk0⟩
  step with add_round_key_block b k0 as ⟨b1, hb1⟩
  step with encrypt_batch_loop_spec s (fun i => b.block i ^^^ (s.roundKeys i)[0]!)
    { start := 1#usize, «end» := s.rounds } b1 hr (by show 1 ≤ (1#usize).val; decide) (by simpa using h1) rfl (by
      intro i hi
      simp only [show (1#usize).val - 1 = 0 from rfl, evalRounds]
      rw [hb1 i hi, roundKeys_get s i 0 (by omega), hk0, getElem!_pos s.keys.val 0 (by simp)]
      ) as ⟨b2, hb2⟩
  step with sub_bytes_block b2 as ⟨b3, hb3⟩
  step with shift_rows_block b3 as ⟨b4, hb4⟩
  step with Array.index_usize_spec s.keys s.rounds (by simp; omega) as ⟨kn, hkn⟩
  apply WP.spec_mono (add_round_key_block b4 kn)
  intro r hrr i hi
  rw [hrr i hi, hb4 i hi, hb3 i hi, hb2 i hi, evalCipher, ← hn, roundKeys_get s i s.rounds.val (by omega), hkn,
    getElem!_pos s.keys.val s.rounds.val (by simp; omega)]

/-- The reverse iterator visits exactly the middle keys, last to first. -/
theorem decrypt_batch_loop_spec (mid : Slice Batch) (b : Batch) :
    Schedule.decrypt_batch_loop ⟨⟨mid, 0⟩⟩ b ⦃ r => ∀ i < 8, r.block i =
      (mid.val.map (·.block i)).reverse.foldl invRound (b.block i) ⦄ := by
  unfold Schedule.decrypt_batch_loop
  apply loop.spec_decr_nat (fun x => x.1.iter.slice.val.length)
    (fun x => x.1.iter.i = 0 ∧ ∀ i < 8,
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

/-- Inclusive indexing selects the first round key through the last. -/
private theorem selected_keys (s : Schedule) (hr : s.rounds.val ≤ 14) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.ops.range.RangeToInclusiveUsize.Insts.CoreSliceIndexSliceIndexSliceSlice Batch))
      s.keys { «end» := s.rounds } ⦃ keys => keys.val = s.keys.val.take (s.rounds.val + 1) ⦄ := by
  change core.ops.range.RangeToInclusiveUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index
    ⟨s.rounds⟩ s.keys.to_slice ⦃ _ ⦄
  unfold core.ops.range.RangeToInclusiveUsize.Insts.CoreSliceIndexSliceIndexSliceSlice.index
  step as ⟨n, hn⟩
  apply WP.spec_mono (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec _ _
    (by simp [Std.Array.to_slice, Slice.length]; omega))
  rintro keys ⟨hk, -⟩
  rw [hk]
  simp [List.slice, hn]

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

/-- The same schedule suffices for FIPS 197's equivalent inverse cipher.
The unused keys in a shorter key schedule never enter the fold. -/
theorem decrypt_batch_spec (s : Schedule) (b : Batch) (alg : Algorithm) (hn : s.rounds.val = nr alg) :
    s.decrypt_batch b ⦃ r => ∀ i < 8, r.block i = eqInvCipher alg (b.block i)
      (eqInvRoundKeys alg ((s.roundKeys i).take (nr alg + 1))) ⦄ := by
  have h1 : 1 ≤ nr alg := by cases alg <;> decide
  have hr : nr alg ≤ 14 := by cases alg <;> decide
  unfold Schedule.decrypt_batch
  apply WP.spec_bind (selected_keys s (by omega))
  intro ks hks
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

end rind.x86_64.low.x86_64.aes_nohw
