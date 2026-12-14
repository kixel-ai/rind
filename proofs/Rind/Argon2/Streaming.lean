module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.Compression
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Rind.Argon2
open rind.argon2.mid.blake2b

/-- A final update that fits the pending block leaves it uncompressed, even
when it fills the block exactly. An empty update preserves a full block. -/
theorem update_buffered_spec (ctx : Blake2b) (data : Slice U8)
    (h : ctx.used.val + data.length ≤ 128) :
    ctx.update data ⦃ next =>
      next.h = ctx.h ∧ next.t = ctx.t ∧ next.out_len = ctx.out_len ∧
      next.used.val = ctx.used.val + data.length ∧
      next.buf.val.take next.used.val = ctx.buf.val.take ctx.used.val ++ data.val ⦄ := by
  unfold Blake2b.update Blake2b.update_loop
  rw [loop]
  dsimp only
  unfold Blake2b.update_loop.body
  by_cases he : data.length = 0
  · have hd : data.val = [] := List.eq_nil_of_length_eq_zero he
    simp [core.slice.Slice.is_empty, hd, Slice.length]
  have hu : ctx.used ≠ 128#usize := by scalar_tac
  simp only [core.slice.Slice.is_empty, he, decide_false, bind_ok, Bool.false_eq_true,
    ite_false, hu, BLOCK_LEN]
  step as ⟨room, hr⟩
  step as ⟨take, ht⟩
  have ht' : take.val = data.length := by
    rw [ht, core.cmp.impls.OrdUsize.min_val, hr, Slice.len_val]
    omega
  step as ⟨used, hused⟩
  step as ⟨p, _, hlen, hback⟩
  obtain ⟨dst, back⟩ := p
  simp only at hlen hback ⊢
  step as ⟨src, hsrc, hsl⟩
  step with core.slice.Slice.copy_from_slice.step_spec _ dst src (by omega) as ⟨written, hw⟩
  step as ⟨rest, _, hrest⟩
  have hempty : rest.length = 0 := by omega
  rw [loop]
  simp only [hempty, decide_true, ite_true, bind_ok, WP.spec_ok, true_and, hused, ht',
    hback, hw, hsrc]
  simp [Slice.length, rind.spec.take_setSlice!, h]

theorem blake2b_new_spec (n : Usize) (hn : 0 < n.val) (hm : n.val ≤ 64) :
    Blake2b.new n ⦃ ctx => Hashes ctx n.val [] ⦄ := by
  have hcast : UScalar.cast .U64 n = ⟨BitVec.ofNat 64 n.val⟩ := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]; rfl
  unfold Blake2b.new
  simp only [massert, MAX_OUT_LEN, show n > 0#usize by scalar_tac, show n ≤ 64#usize by scalar_tac,
    ite_true, lift, bind_ok, blake_iv, hcast]
  step as ⟨x, hx⟩
  step as ⟨h, hh⟩
  refine ⟨rfl, by simp, ?_⟩
  intro tail
  rw [hh, hx, ← getElem!_pos Blake.iv.val]
  rfl

private theorem nonfinal (h : Blake.Chain) (t : U128) (block rest : List U8)
    (hb : block.length = 128) (hr : rest ≠ []) :
    Blake.blocks h t (block ++ rest) =
      Blake.blocks (Blake.compress h block (Blake.advance t 128) false) (Blake.advance t 128) rest := by
  rw [Blake.blocks, ite_eq_right (by simp [hb, hr]),
    ← hb, List.take_left, List.drop_left]

private theorem advance_eq (t : U128) (i : Usize) :
    core.num.U128.wrapping_add t (UScalar.cast .U128 i) = Blake.advance t i.val := by
  have h : UScalar.cast .U128 i = ⟨BitVec.ofNat 128 i.val⟩ := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]; rfl
  rw [h]
  rfl

/-- Each call extends the transcript by the whole slice, regardless of how
many block boundaries it crosses or whether the previous block was full. -/
theorem blake2b_update_spec {ctx : Blake2b} {n : Nat} {msg : List U8}
    (h : Hashes ctx n msg) (data : Slice U8) :
    ctx.update data ⦃ next => Hashes next n (msg ++ data.val) ⦄ := by
  unfold Blake2b.update Blake2b.update_loop
  apply loop.spec_decr_nat (fun x => x.2.length)
    (fun x => x.1.out_len.val = n ∧ x.1.used.val ≤ 128 ∧ ∀ tail,
      Blake.blocks x.1.h x.1.t (x.1.buf.val.take x.1.used.val ++ (x.2.val ++ tail)) =
        Blake.blocks (Blake.initial n) 0#u128 ((msg ++ data.val) ++ tail))
  · rintro ⟨c, d⟩ ⟨hn, hu, hc⟩
    simp only at hn hu hc ⊢
    unfold Blake2b.update_loop.body
    by_cases he : d.length = 0
    · have hd : d.val = [] := List.eq_nil_of_length_eq_zero he
      simp only [core.slice.Slice.is_empty, he, decide_true, bind_ok, ite_true, WP.spec_ok]
      exact ⟨hn, hu, by simpa only [hd, List.nil_append] using hc⟩
    simp only [core.slice.Slice.is_empty, he, decide_false, bind_ok, Bool.false_eq_true,
      ite_false, BLOCK_LEN]
    apply WP.spec_bind (Pₘ := fun (a, t, used) =>
      used.val < 128 ∧ ∀ tail, Blake.blocks a t (c.buf.val.take used.val ++ (d.val ++ tail)) =
        Blake.blocks (Blake.initial n) 0#u128 ((msg ++ data.val) ++ tail))
    · split
      · rename_i hfull
        simp only [lift, bind_ok]
        step with blake2b_compress_spec _ _ _ _ as ⟨a, ha⟩
        refine ⟨by decide, fun tail => ?_⟩
        have hr := hc tail
        have hl : c.buf.val.length = 128 := c.buf.property
        have hd : d.val ++ tail ≠ [] := by
          intro eq
          rw [List.append_eq_nil_iff] at eq
          exact he (by simp [Slice.length, eq.1])
        rw [hfull, List.take_of_length_le (by exact le_of_eq hl), nonfinal _ _ _ _ hl hd] at hr
        rw [ha, advance_eq]
        exact hr
      · rename_i hne
        simp only [WP.spec_ok]
        exact ⟨by scalar_tac, hc⟩
    · rintro ⟨a, t, used⟩ ⟨hu', ha⟩
      step as ⟨room, hr⟩
      step as ⟨take, ht⟩
      have ht' : take.val = min (128 - used.val) d.length := by
        rw [ht, core.cmp.impls.OrdUsize.min_val, hr, Slice.len_val]
      step as ⟨stop, hs⟩
      step as ⟨dst, back, _, hlen, hb⟩
      step as ⟨src, hsrc, hsl⟩
      step with core.slice.Slice.copy_from_slice.step_spec _ dst src (by omega) as ⟨written, hw⟩
      step as ⟨rest, hrest, hrl⟩
      refine ⟨hn, by omega, ?_, by omega⟩
      intro tail
      change src.val.length = take.val at hsl
      rw [← ha, hb, hw, hs, ← hsl,
        rind.spec.take_setSlice! _ _ _ (by simp; omega), hsrc, hrest]
      rw [List.slice, List.drop_zero, Nat.sub_zero, List.append_assoc,
        ← List.append_assoc (d.val.take take.val), List.take_append_drop]
  · refine ⟨h.1, h.2.1, fun tail => ?_⟩
    rw [h.2.2, List.append_assoc]

private theorem word_prefix (h : Blake.Chain) (off k : Nat) (ho : off < 64)
    (ha : off % 8 = 0) (hk : k ≤ 8) :
    (Blake.bytes h).take (off + k) = (Blake.bytes h).take off ++
      (((h.val[off / 8]!).bv.toLEBytes.map (@UScalar.mk .U8)).take k) := by
  let f := fun w : U64 => w.bv.toLEBytes.map (@UScalar.mk .U8)
  have hi : off / 8 < h.val.length := by simp; omega
  have hl : ((h.val.take (off / 8)).flatMap f).length = off := by
    have len (words : List U64) : (words.flatMap f).length = words.length * 8 := by
      simp [f, List.length_flatMap, List.sum_replicate]
    rw [len, List.length_take]; omega
  have hd : (Blake.bytes h).drop off = (h.val.drop (off / 8)).flatMap f := by
    have hs := congrArg (List.flatMap f) (List.take_append_drop (off / 8) h.val)
    rw [List.flatMap_append] at hs
    change (h.val.flatMap f).drop off = _
    rw [← hs, List.drop_left' hl]
  rw [List.take_add, hd, List.drop_eq_getElem_cons hi, List.flatMap_cons,
    List.take_append_of_le_length (by simp [f]; omega), getElem!_pos h.val _ hi]

private theorem write_digest (h : Blake.Chain) (out : Slice U8) (hlen : out.length ≤ 64) :
    Blake2b.finish_loop h out 0#usize ⦃ r =>
      r.length = out.length ∧ r.val = (Blake.bytes h).take out.length ⦄ := by
  unfold Blake2b.finish_loop
  apply loop.spec_decr_nat (fun x => out.length - x.2.val)
    (fun x => x.1.length = out.length ∧ x.2.val ≤ out.length ∧
      (x.2.val < out.length → x.2.val % 8 = 0) ∧
      x.1.val.take x.2.val = (Blake.bytes h).take x.2.val)
  · rintro ⟨dst, off⟩ ⟨hl, ho, ha, hw⟩
    simp only at hl ho ha hw ⊢
    unfold Blake2b.finish_loop.body
    simp only [UScalar.lt_equiv, Slice.len_val, hl]
    split
    · rename_i hlt
      step as ⟨left, hs⟩
      step as ⟨take, ht⟩
      have ht' : take.val = min (out.length - off.val) 8 := by
        rw [ht, core.cmp.impls.OrdUsize.min_val, hs, Slice.len_val, hl]; rfl
      step as ⟨stop, he⟩
      step as ⟨s, back, _, hsl, hb⟩
      step as ⟨i, hi⟩
      step as ⟨w, hw'⟩
      step as ⟨bytes, hbytes⟩
      step as ⟨src, hsrc, hsrcl⟩
      step with core.slice.Slice.copy_from_slice.step_spec _ s src (by omega) as ⟨written, hc⟩
      rw [hb, hc, Slice.setSlice!_length, Slice.setSlice!_val]
      refine ⟨hl, by omega, fun _ => by have := ha hlt; omega, ?_, by omega⟩
      change src.val.length = take.val at hsrcl
      have htake := rind.spec.take_setSlice! dst.val src.val off.val
        (by change off.val + src.val.length ≤ dst.length; omega)
      rw [hsrcl] at htake
      rw [he, htake, hw, hsrc, Array.val_to_slice, hbytes, hw', ← getElem!_pos h.val, hi,
        word_prefix h _ _ (by omega) (ha hlt) (by omega)]
      simp [List.slice]
    · rename_i hge
      have he : off.val = out.length := by omega
      rw [he, List.take_of_length_le (by exact le_of_eq hl)] at hw
      simp only [WP.spec_ok]
      exact ⟨hl, hw⟩
  · simp

theorem set_tail {α : Type} (r s : List α) (i : Nat) (hs : i + s.length = r.length) :
    r.setSlice! i s = r.take i ++ s := by
  rw [← rind.spec.take_setSlice! r s i (by omega), List.take_of_length_le (by simp; omega)]

/-- Zero padding is confined to the last block. The final counter excludes
that padding, and the result contains exactly the requested digest bytes. -/
theorem blake2b_finish_spec {ctx : Blake2b} {n : Nat} {msg : List U8}
    (h : Hashes ctx n msg) (out : Slice U8) (hlen : out.length = n) (hn : n ≤ 64) :
    ctx.finish out ⦃ r => r.length = n ∧ r.val = Blake.hash n msg ⦄ := by
  obtain ⟨hc, hu, hblocks⟩ := h
  have he : out.len = ctx.out_len := by apply UScalar.eq_of_val_eq; rw [Slice.len_val, hlen, hc]
  unfold Blake2b.finish
  simp only [massert, he, ite_true, lift, bind_ok, advance_eq]
  step as ⟨dst, back, _, hl, hb⟩
  step with core.slice.Slice.fill.spec core.clone.CloneU8 dst 0#u8
    (by simp [WP.spec_ok]) as ⟨pad, _, hp⟩
  step with blake2b_compress_spec _ _ _ _ as ⟨a, ha⟩
  have hr := hblocks []
  have hl' : (ctx.buf.val.take ctx.used.val).length = ctx.used.val := by simp; omega
  rw [List.append_nil, List.append_nil, Blake.blocks, ite_eq_left (by rw [hl']; exact hu), hl'] at hr
  rw [hb, hp, hl, set_tail _ _ _ (by simp; omega), hr] at ha
  rw [ha]
  simpa only [hlen, Blake.hash] using write_digest _ out (by omega)

end Rind.Argon2
