module
public import Rind.X86_64.Funs
import Rind.X86_64.Ed25519
import Rind.X86_64.Generated.S2nBignum
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

namespace rind.x86_64

/-- The four words that the comparison reads encode the two blocks. -/
@[step]
theorem ct_compare_16_spec (a b : Std.Array U8 16#usize) :
    low.x86_64.cpu.ct_compare_16 a b ⦃ r => (r.val = 0 ↔ a.val = b.val) ⦄ := by
  apply WP.spec_mono (ct_compare_16_generated a b)
  intro r hr
  rw [hr]
  constructor
  · intro ⟨hlo, hhi⟩
    have hlo' := leNat_inj _ _ (by simp) hlo
    have hhi' := leNat_inj _ _ (by simp) hhi
    calc a.val = a.val.take 8 ++ a.val.drop 8 := (List.take_append_drop _ _).symm
      _ = b.val.take 8 ++ b.val.drop 8 := by rw [hlo', hhi']
      _ = b.val := List.take_append_drop _ _
  · intro h
    simp [h]

/-- The accumulator fits in the low byte, and its input spans have equal length. -/
@[step]
theorem ct_compare_bytes_spec (a b : Slice U8) :
    low.x86_64.cpu.ct_compare_bytes a b ⦃ r =>
      (r.val = 0 ↔ a.val.take (min a.length b.length) = b.val.take (min a.length b.length)) ⦄ := by
  apply WP.spec_mono (ct_compare_bytes_generated a b)
  intro r ⟨raw, hval, hbound, hcmp⟩
  have hab : (a.val.take (min a.length b.length)).length =
      (b.val.take (min a.length b.length)).length := by
    rw [List.length_take, List.length_take]
    exact (Nat.min_eq_left (Nat.min_le_left _ _)).trans (Nat.min_eq_left (Nat.min_le_right _ _)).symm
  rw [hval, Nat.mod_eq_of_lt hbound, hcmp]
  exact ⟨leNat_inj _ _ hab, congrArg leNat⟩

theorem ct_equal_diff (d : Usize) (p : Prop) [Decidable p] (hd : d.val = 0 ↔ p) :
    decide (d = 0#usize) = decide p := by
  rw [decide_eq_decide, ← hd]
  constructor
  · intro h; rw [h]; rfl
  · intro h; scalar_tac

/-- `ct_equal` returns whether its slices are equal. -/
theorem ct_equal_spec (h : low.entry.Entry.assert_held = ok ()) (x y : Slice U8) :
    low.generic.ct_equal.ct_equal x y ⦃ b => b = decide (x.val = y.val) ⦄ := by
  unfold low.generic.ct_equal.ct_equal
  rw [h, bind_ok]
  have hx : (Slice.len x).val = x.length := Slice.len_val x
  have hy : (Slice.len y).val = y.length := Slice.len_val y
  by_cases hl : x.length = y.length
  · have hne : (Slice.len x != Slice.len y) = false := by
      simp only [bne_eq_false_iff_eq]; exact UScalar.eq_of_val_eq (by rw [hx, hy, hl])
    simp only [hne, Bool.false_eq_true, ite_false]
    have hbytes : ∀ r : U8, (r.val = 0 ↔ x.val.take (min x.length y.length) =
        y.val.take (min x.length y.length)) → (r.val = 0 ↔ x.val = y.val) := by
      intro r hr
      rw [hr, ← hl, Nat.min_self, List.take_of_length_le (by simp [Slice.length]),
        List.take_of_length_le (by simp [Slice.length, hl])]
    step with core.array.TryFromArrayCopySlice.try_from.step 16#usize core.marker.CopyU8 x as ⟨r⟩
    step with core.array.TryFromArrayCopySlice.try_from.step 16#usize core.marker.CopyU8 y as ⟨r1⟩
    split
    · rename_i a1 ha1
      split
      · rename_i b1 hb1
        step as ⟨d, hd⟩
        obtain ⟨ha, -⟩ := ha1
        obtain ⟨hb, -⟩ := hb1
        apply ct_equal_diff
        rw [hd, ha, hb]
      · step as ⟨c, hc⟩
        apply ct_equal_diff
        rw [← hbytes c hc]
        rw [core.convert.num.FromUsizeU8.from_val_eq]
    · step as ⟨c, hc⟩
      apply ct_equal_diff
      rw [← hbytes c hc]
      rw [core.convert.num.FromUsizeU8.from_val_eq]
  · have hne : (Slice.len x != Slice.len y) = true := by
      simp only [bne_iff_ne, ne_eq]; intro he; apply hl; rw [← hx, ← hy, he]
    simp only [hne, ite_true, WP.spec_ok]
    symm; rw [decide_eq_false_iff_not]
    intro he; apply hl; simp [Slice.length, he]

end rind.x86_64
