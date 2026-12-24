module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.Traversal
@[expose] public section
open Aeneas Aeneas.Std Result rind.Loop

namespace Rind.Argon2
open rind.argon2 rind.argon2.low.generic.argon2

/-- The inner loop in Argon2id's last step computes a wordwise block xor. -/
theorem xor_spec (x y : Argon2Block) :
    mid.argon2.argon2id_loop0_loop0 ⟨0#usize, 128#usize⟩ x y ⦃ r => r = low.argon2Xor x y ⦄ := by
  unfold mid.argon2.argon2id_loop0_loop0
  apply range_loop' 128 (fun k p => p.2 = y ∧ ∀ j < 128, p.1.val[j]! =
      if j < k then x.val[j]! ^^^ y.val[j]! else x.val[j]!)
    _ _ _ _ _ rfl (by simp) (by simp)
  rintro it ⟨acc, block⟩ he hs ⟨hy, hacc⟩
  simp only at hy hacc ⊢
  subst block
  unfold mid.argon2.argon2id_loop0_loop0.body
  by_cases hlt : it.start.val < it.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec it hlt as ⟨o, it', ho, hi, hend⟩
    subst ho
    simp only [lift, bind_ok]
    step as ⟨b, hb⟩
    step as ⟨a, ha⟩
    step as ⟨next, hn⟩
    refine ⟨by rw [hend, he], hi, by omega, ?_⟩
    intro j hj
    rw [hn, Array.set_val_eq]
    by_cases h : it.start.val = j
    · subst j
      rw [getElem!_set_self _ _ _ (by simp; omega), ite_eq_left (by omega),
        ha, hb, ← getElem!_pos acc.val, ← getElem!_pos y.val, hacc _ hj, ite_eq_right (by omega)]
    · rw [getElem!_set_ne _ _ _ _ h, hacc j hj]
      split_ifs <;> first | rfl | omega
  · step with core.iter.range.IteratorRange.next_Usize_none_spec it (by omega) as ⟨o, _, ho, _⟩
    subst ho
    simp only [WP.spec_ok]
    apply Std.Array.ext
    rw [low.argon2Xor, Array.make_val]
    apply List.ext_getElem (by simp)
    intro j hj hj'
    have hj128 : j < 128 := by simpa using hj
    rw [← getElem!_pos acc.val j hj, hacc j hj128, ite_eq_left (by omega),
      List.getElem_zipWith, ← getElem!_pos x.val, ← getElem!_pos y.val]

/-- The complete traversal guarantees that every last-column read is set. -/
theorem final_block_spec {geometry : mid.argon2.Geometry} (hv : Valid geometry)
    {memory : Argon2Memory} (h : Holds geometry memory (fun _ => geometry.lane_len.val))
    (lanes : Usize) (hl : lanes.val = geometry.lanes.val) :
    mid.argon2.argon2id_loop0 ⟨0#usize, lanes⟩ geometry.lane_len memory Argon2Block.ZERO
      ⦃ r => r = finalBlock (visible geometry memory) lanes.val geometry.lane_len.val ⦄ := by
  have hlen := hv.lane_len
  have hseg := hv.segment
  unfold mid.argon2.argon2id_loop0
  apply range_loop lanes.val (fun k x => x = finalBlock (visible geometry memory) k geometry.lane_len.val)
    _ _ _ _ rfl (by simp) (by simp [finalBlock, Argon2Block.ZERO])
  intro it acc he hs hacc
  unfold mid.argon2.argon2id_loop0.body
  by_cases hlt : it.start.val < it.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec it hlt as ⟨o, it', ho, hi, hend⟩
    subst ho
    simp only [Argon2Memory.block]
    step as ⟨col, hcol⟩
    step with count_spec h (lane := it.start) (by omega) as ⟨n, hn⟩
    have hc : col < n := by scalar_tac
    simp only [massert, hc, ite_true, bind_ok]
    step with xor_spec _ _ as ⟨next, hnext⟩
    refine ⟨by rw [hend, he], hi, by omega, ?_⟩
    rw [hi, hnext, hcol, hacc, finalBlock, finalBlock, List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil, visible_at h (l := it.start.val) (by omega) (by omega)]
  · step with core.iter.range.IteratorRange.next_Usize_none_spec it (by omega) as ⟨o, _, ho, _⟩
    subst ho
    simp only [WP.spec_ok]
    rwa [show it.start.val = lanes.val by omega] at hacc

/-- The final H′ reads all 128 words of the xor in little-endian order. -/
theorem block_to_le_bytes_spec (block : Argon2Block) :
    mid.argon2.block_to_le_bytes block ⦃ bytes => bytes.val = blockBytes block ⦄ := by
  unfold mid.argon2.block_to_le_bytes mid.argon2.block_to_le_bytes_loop
  apply range_loop' 128 (fun k p => p.1 = block ∧
    p.2.val.take (8 * k) = (block.val.take k).flatMap fun w => w.bv.toLEBytes.map (@UScalar.mk .U8))
    _ _ _ _ _ rfl (by simp) (by simp)
  rintro it ⟨b, dst⟩ he hs ⟨hb, hw⟩
  simp only at hb hw ⊢
  subst b
  unfold mid.argon2.block_to_le_bytes_loop.body
  by_cases hlt : it.start.val < it.end.val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec it hlt as ⟨o, it', ho, hi, hend⟩
    subst ho
    simp only
    step as ⟨start, hstart⟩
    step as ⟨stop, hstop⟩
    step as ⟨s, back, _, hlen, hback⟩
    step as ⟨w, hword⟩
    step as ⟨a, ha⟩
    simp only [lift, bind_ok]
    step as ⟨written, hcopy⟩
    refine ⟨by rw [hend, he], hi, by omega, ?_⟩
    have ht := rind.spec.take_setSlice! dst.val a.val start.val (by simp; omega)
    simp only [show a.val.length = 8 from a.property] at ht
    rw [hback, hcopy, Array.val_to_slice, hi, Nat.mul_succ, ← hstart, ht, hstart, hw, ha, hword,
      List.take_add_one, List.getElem?_eq_getElem (by simp; omega), Option.toList_some,
      List.flatMap_append, List.flatMap_singleton]
  · step with core.iter.range.IteratorRange.next_Usize_none_spec it (by omega) as ⟨o, _, ho, _⟩
    subst ho
    simp only [WP.spec_ok]
    rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)] at hw
    exact hw

end Rind.Argon2
