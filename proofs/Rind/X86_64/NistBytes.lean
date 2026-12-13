module
public import Rind.X86_64.Nist.Funs
public import Rind.X86_64.NistField
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.nist

set_option exponentiation.threshold 576

namespace rind.x86_64

/-- Each successive little-endian word consumes the next eight bytes
from the right-hand end of the big-endian input. -/
private theorem words_of_chunks (b : List U8) (w : List U64)
    (fits : 8 * w.length ≤ b.length)
    (hw : ∀ j < w.length, w[j]!.val =
      beNat (b.slice (8 * (w.length - 1 - j)) (8 * (w.length - j)))) :
    wordsNat w = beNat (b.slice 0 (8 * w.length)) := by
  induction w with
  | nil => simp [wordsNat, beNat, leNat, List.slice]
  | cons d ds ih =>
    have hlen : 8 * (ds.length + 1) ≤ b.length := fits
    have hd := hw 0 (by simp)
    simp only [List.getElem!_cons_zero, List.length_cons, Nat.add_sub_cancel, Nat.sub_zero] at hd
    have tail := ih (by omega) (by
      intro j hj
      have h := hw (j + 1) (by simp; omega)
      simp only [List.getElem!_cons_succ, List.length_cons] at h
      convert h using 3 <;> omega)
    have hjoin := slice_append_slice b 0 (8 * ds.length) (8 * (ds.length + 1))
      (by omega) (by omega)
    rw [List.length_cons, ← hjoin, beNat_append, length_slice _ _ _ hlen,
      show 8 * (ds.length + 1) - 8 * ds.length = 8 by omega]
    simp only [wordsNat, List.map_cons, Nat.ofDigits_cons]
    change d.val + 2^64 * wordsNat ds = _
    rw [hd, tail]
    ring

private theorem pad_beNat (s : List U8) (n : ℕ) (h : s.length ≤ n) :
    beNat ((List.replicate n 0#u8).setSlice! (n - s.length) s) = beNat s := by
  have hrest : n - (n - s.length) = s.length := by omega
  simp only [List.setSlice!, List.length_replicate, hrest, Nat.min_self,
    List.take_length, List.take_replicate, List.drop_replicate]
  simp [beNat_append, beNat, leNat, Nat.sub_add_cancel h]

namespace P521

theorem be_to_u64x9_loop_spec (b : Std.Array U8 72#usize) (iter : core.ops.range.Range Std.Usize)
    (r : Std.Array U64 9#usize)
    (hs : iter.start.val ≤ 9) (he : iter.end.val = 9)
    (hr : ∀ i < iter.start.val, (r.val[i]!).val = beNat (b.val.slice (8 * (8 - i)) (8 * (9 - i)))) :
    mid.util.big_endian_to_u64x9_loop iter b r ⦃ r' =>
      ∀ i < 9, (r'.val[i]!).val = beNat (b.val.slice (8 * (8 - i)) (8 * (9 - i))) ⦄ := by
  unfold mid.util.big_endian_to_u64x9_loop
  apply loop.spec_decr_nat (fun x => 9 - x.1.start.val)
    (fun x => x.1.start.val ≤ 9 ∧ x.1.end.val = 9 ∧
      ∀ i < x.1.start.val, (x.2.val[i]!).val = beNat (b.val.slice (8 * (8 - i)) (8 * (9 - i))))
  · rintro ⟨it, r⟩ ⟨hs, he, hr⟩
    simp only at hs he hr ⊢
    unfold mid.util.big_endian_to_u64x9_loop.body
    step as ⟨o, iter1, ho, he1⟩
    split_ifs at ho with hlt
    · obtain ⟨rfl, hst⟩ := ho
      simp only
      step*
      · rcases r1 with a | _
        · exact ⟨a, rfl⟩
        · exact absurd (by rw [b1_post1, i4_post, i2_post, i3_post, i1_post, i_post]; omega) r1_post
      · subst r1_post
        obtain ⟨hab, -⟩ := r1_post
        have hi : i5.val = beNat (b.val.slice (8 * (8 - it.start.val)) (8 * (9 - it.start.val))) := by
          rw [val_of_fromBEBytes _ i5 i5_post, hab, b1_post, i2_post, i1_post, i_post, i4_post,
            i3_post, Array.val_to_slice]
          congr 2 <;> omega
        refine ⟨by omega, by simp [he1, he], ?_, by omega⟩
        intro j hj
        rw [a1_post, Std.Array.set_val_eq]
        by_cases hjs : j = it.start.val
        · subst hjs
          simp_lists [hi]
        · have h := hr j (by omega)
          simp_lists at h ⊢
          exact h
    · obtain ⟨rfl, hst⟩ := ho
      simp only [WP.spec_ok]
      intro i hi
      exact hr i (by omega)
  · exact ⟨hs, he, hr⟩

@[step]
theorem be_to_u64x9_spec (b : Std.Array U8 72#usize) :
    mid.util.big_endian_to_u64x9 b ⦃ w => wordsNat w.val = beNat b.val ⦄ := by
  unfold mid.util.big_endian_to_u64x9
  apply WP.spec_mono (be_to_u64x9_loop_spec b _ _ (by simp) (by simp) (by simp))
  intro w hw
  have eq := words_of_chunks b.val w.val (by simp) (by simpa using hw)
  simpa [List.slice, List.take_of_length_le (show b.val.length ≤ 72 from b.property.le)] using eq

/-- Reading a short big-endian chunk pads it on the left with zeroes. -/
theorem be_short_spec (s : Slice U8) (h : s.length < 72) :
    mid.util.big_endian_slice_any_size_to_u64x9 s ⦃ o => ∃ w, o = some w ∧ wordsNat w.val = beNat s.val ⦄ := by
  have hn : s.len ≠ 72#usize := by
    intro eq
    have := congrArg UScalar.val eq
    change s.length = 72 at this
    omega
  unfold mid.util.big_endian_slice_any_size_to_u64x9
  simp only [core.array.TryFromSharedArraySlice.try_from, dite_eq_right hn, bind_ok]
  step as ⟨width, hwidth⟩
  have lt : s.len < width := by scalar_tac
  simp only [lt, ite_true]
  unfold mid.util.big_endian_slice_any_size_to_u64x9.add_leading_zeroes
  step as ⟨size, hsize⟩
  step as ⟨offset, hoffset⟩
  step as ⟨pair, hp, hl, back⟩
  rcases pair with ⟨part, restore⟩
  simp only at hp hl back ⊢
  step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 part s (by scalar_tac) as ⟨copied, hcopy⟩
  step with be_to_u64x9_spec as ⟨w, hw⟩
  refine ⟨w, rfl, ?_⟩
  rw [hw, back, hcopy, hoffset, hsize]
  apply pad_beNat _ _ h.le

end P521

end rind.x86_64
