module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.Funs
public import Rind.Bytes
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

end Rind.Argon2
