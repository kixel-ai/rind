module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.Mixing
public import Rind.Argon2.BlakeSpec
public import Rind.Loop
@[expose] public section
open Aeneas Aeneas.Std Result rind.Loop

namespace Rind.Argon2
open rind.argon2.mid.blake2b

-- Both extracted decoding loops reduce to this term. Only their sizes differ.
private def decode {n b : Usize} (block : Std.Array U8 b) (init : Std.Array U64 n) :=
  loop (fun (it, m) => do
    let (o, it') ← core.iter.range.IteratorRange.next core.iter.range.StepUsize it
    match o with
    | none => ok (.done m)
    | some i =>
      let (dst, back) ← lift (Array.to_slice_mut (Array.repeat 8#usize 0#u8))
      let first ← 8#usize * i
      let stop ← first + 8#usize
      let src ← core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) block ⟨first, stop⟩
      let bytes ← core.slice.Slice.copy_from_slice core.marker.CopyU8 dst src
      let w ← lift (core.num.U64.from_le_bytes (back bytes))
      let m' ← Array.update m i w
      ok (.cont (it', m'))) (⟨0#usize, n⟩, init)

private theorem decode_spec {n b : Usize} (block : Std.Array U8 b) (init : Std.Array U64 n)
    (hb : b.val = 8 * n.val) :
    decode block init ⦃ r => r = leWords n block.val ⦄ := by
  unfold decode
  apply range_loop' n.val (fun k m => ∀ j < k, m.val[j]! = (leWords n block.val).val[j]!)
    _ _ _ _ _ rfl (by simp) (by simp)
  intro it m he hs hm
  by_cases hlt : it.start.val < it.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec it hlt as ⟨o, it', ho, hi, hend⟩
    subst ho
    simp only [lift, bind_ok, Array.to_slice_mut]
    step as ⟨first, hf⟩
    step as ⟨stop, hstop⟩
    step as ⟨src, hsrc, hlen⟩
    step as ⟨bytes, hbytes⟩
    step as ⟨m', hm'⟩
    refine ⟨by rw [hend, he], hi, by omega, ?_⟩
    intro j hj
    rw [hm', Array.set_val_eq]
    by_cases hj' : it.start.val = j
    · subst j
      rw [getElem!_set_self _ _ _ (by simp; omega), leWords, Array.make_val,
        getElem!_pos _ _ (by simp; omega), List.getElem_ofFn]
      apply UScalar.eq_of_val_eq
      have hw := core.num.U64.from_le_bytes.step_spec ((Array.repeat 8#usize 0#u8).from_slice bytes)
      simp only [lift, WP.spec_ok] at hw
      have hl : bytes.val.length = 8 := by rw [hbytes]; change src.length = 8; omega
      have hw' := rind.spec.val_of_fromLEBytes _ _ hw
      rw [Array.from_slice_val _ _ hl, hbytes, hsrc, List.slice, hstop,
        Nat.add_sub_cancel_left, hf] at hw'
      simp only [Array.to_slice, Slice.from_val] at hw'
      dsimp only
      rw [hbytes, ← hw']
      simp
    · rw [getElem!_set_ne _ _ _ _ hj', hm j (by omega)]
  · step with core.iter.range.IteratorRange.next_Usize_none_spec it (by omega) as ⟨o, _, ho, _⟩
    subst ho
    simp only [WP.spec_ok]
    apply Std.Array.ext
    apply List.ext_getElem (by simp)
    intro j hj hj'
    rw [← getElem!_pos m.val j hj, ← getElem!_pos (leWords n block.val).val j hj']
    exact hm j (by simp at hj; omega)

theorem block_from_le_bytes_spec (bytes : Std.Array U8 1024#usize) :
    rind.argon2.mid.argon2.block_from_le_bytes bytes ⦃ r => r = leWords 128#usize bytes.val ⦄ :=
  decode_spec bytes rind.argon2.low.generic.argon2.Argon2Block.ZERO (by decide)

private theorem sigma_eq : SIGMA.val = Blake.sigmas := by unfold SIGMA; rfl

private theorem sigma_bounds : ∀ s ∈ Blake.sigmas, ∀ i ∈ s.val, i.val < 16 := by decide

private theorem rounds_spec (m v : State) :
    compress_loop1 ⟨0#usize, 12#usize⟩ m v ⦃ r =>
      r = Blake.sigmas.foldl (fun x s => blakeRound x m s) v ⦄ := by
  unfold compress_loop1
  apply range_loop' 12 (fun k x =>
      x = (SIGMA.val.take k).foldl (fun x s => blakeRound x m s) v)
    _ _ _ _ _ rfl (by simp) (by simp)
  intro it x he hs hx
  unfold compress_loop1.body
  by_cases hlt : it.start.val < it.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec it hlt as ⟨o, it', ho, hi, hend⟩
    subst ho
    simp only
    step as ⟨s, hs'⟩
    have hmem : s ∈ Blake.sigmas := by rw [← sigma_eq, hs']; exact List.getElem_mem _
    have hbound (i : Usize) (hi : i.val < 16) : (index s i).val < 16 := by
      apply sigma_bounds s hmem
      rw [index, getElem!_pos _ _ (by simp; omega)]
      exact List.getElem_mem _
    simp only [blake2b_round_spec x m s hbound, bind_ok, WP.spec_ok]
    refine ⟨by rw [hend, he], hi, by omega, ?_⟩
    rw [hi, List.take_add_one, List.getElem?_eq_getElem (by simp; omega),
      Option.toList_some, List.foldl_append, ← hx, hs']
    rfl
  · step with core.iter.range.IteratorRange.next_Usize_none_spec it (by omega) as ⟨o, _, ho, _⟩
    subst ho
    simp only [WP.spec_ok]
    rw [hx, List.take_of_length_le (by simp; omega), sigma_eq]

private theorem feed_spec (h : Blake.Chain) (v : State) :
    compress_loop2 ⟨0#usize, 8#usize⟩ h v ⦃ r => r = Blake.feedForward h v ⦄ := by
  unfold compress_loop2
  apply range_loop' 8 (fun k x => ∀ j < 8, x.val[j]! =
      if j < k then (Blake.feedForward h v).val[j]! else h.val[j]!)
    _ _ _ _ _ rfl (by simp) (by simp)
  intro it x he hs hx
  unfold compress_loop2.body
  by_cases hlt : it.start.val < it.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec it hlt as ⟨o, it', ho, hi, hend⟩
    subst ho
    simp only [lift, bind_ok]
    step as ⟨lo, hlo⟩
    step as ⟨i, hi'⟩
    step as ⟨high, hhigh⟩
    step as ⟨old, hold⟩
    step as ⟨next, hnext⟩
    refine ⟨by rw [hend, he], hi, by omega, ?_⟩
    intro j hj
    rw [hnext, Array.set_val_eq]
    by_cases h : it.start.val = j
    · subst j
      rw [getElem!_set_self _ _ _ (by simp; omega), ite_eq_left (by omega),
        Blake.feedForward, Array.make_val, getElem!_pos _ _ (by simp; omega), List.getElem_ofFn,
        hold, hlo, hhigh, ← getElem!_pos x.val, ← getElem!_pos v.val, ← getElem!_pos v.val,
        hx _ hj, ite_eq_right (by omega), hi']
    · rw [getElem!_set_ne _ _ _ _ h, hx j hj]
      split_ifs <;> first | rfl | omega
  · step with core.iter.range.IteratorRange.next_Usize_none_spec it (by omega) as ⟨o, _, ho, _⟩
    subst ho
    simp only [WP.spec_ok]
    apply Std.Array.ext
    apply List.ext_getElem (by simp)
    intro j hj hj'
    rw [← getElem!_pos x.val j hj, ← getElem!_pos (Blake.feedForward h v).val j hj',
      hx j (by simp at hj; omega), ite_eq_left (by simp at hj; omega)]

theorem blake_iv : IV = Blake.iv := by unfold IV; rfl

/-- RFC 7693's F for any chaining value, 128-bit byte count and final flag. -/
theorem blake2b_compress_spec (h : Blake.Chain) (block : Std.Array U8 128#usize)
    (t : U128) (last : Bool) :
    compress h block t last ⦃ r => r = Blake.compress h block.val t last ⦄ := by
  have read : compress_loop0 ⟨0#usize, 16#usize⟩ block (Array.repeat 16#usize 0#u64)
      ⦃ m => m = leWords 16#usize block.val ⦄ :=
    decode_spec block _ (by decide)
  unfold compress
  step with read as ⟨m, hm⟩
  step as ⟨dst, back, _, hlen, hb⟩
  simp only [lift, bind_ok]
  step as ⟨lo, hlo⟩
  step as ⟨dst', back', _, hlen', hb'⟩
  step as ⟨hi, hhi⟩
  have hv : back' hi = Std.Array.make 16#usize (h.val ++ Blake.iv.val) := by
    apply Std.Array.ext
    rw [hb', hb, hhi, hlo, blake_iv, Array.make_val]
    simp [Array.to_slice, List.setSlice!, List.take_of_length_le]
  rw [hv]
  step as ⟨w, hw⟩
  step as ⟨v, hv⟩
  step as ⟨upper, _, hu⟩
  step as ⟨w', hw'⟩
  step as ⟨v', hv'⟩
  have hmask : core.num.U64.wrapping_neg (core.convert.num.FromU64Bool.from last) =
      ok (if last then 0xffffffffffffffff#u64 else 0#u64) := by cases last <;> rfl
  simp only [hmask, bind_ok]
  step as ⟨w'', hw''⟩
  step as ⟨a, ha⟩
  have ha' : a = Blake.working h t last := by
    rw [ha, hw'', ← getElem!_pos v'.val, hv', hw', ← getElem!_pos v.val, hv, hw,
      ← getElem!_pos (Std.Array.make 16#usize (h.val ++ Blake.iv.val)).val]
    simp only [Blake.working, word, UScalar.cast, hu]
    rfl
  have hsig : SIGMA.to_slice.len = 12#usize := by apply UScalar.eq_of_val_eq; simp
  rw [hsig, ha', hm]
  step with rounds_spec _ _ as ⟨v, hv⟩
  rw [hv]
  exact feed_spec _ _

end Rind.Argon2
