module
public import Rind.Armv7.Nist.P521.Lookup
public import Rind.Armv7.Nist.P521.Coordinates
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! Both infinity tests operate on the reduced words. In particular the
nineteen all-ones digits are another representation of zero. -/

namespace rind.armv7.nist.P521
open low.generic.limb32
set_option exponentiation.threshold 768

private theorem next_zero (l : List U64) (i : Nat) (hi : i < l.length) :
    wordsNat (l.take (i + 1)) = 0 ↔ wordsNat (l.take i) = 0 ∧ l[i].val = 0 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
  simp only [wordsNat, List.map_append, Nat.ofDigits_append, List.map_singleton, Nat.ofDigits_cons, Nat.ofDigits_nil]
  simp

private theorem nonzero_loop (it : core.slice.iter.Iter U64) (x : Words)
    (ht : it.slice.val = x.val) (hi : it.i = 0) :
    p521.nonzero_loop it 0#u64 ⦃ r => r.val = 0 ↔ wordsNat x.val = 0 ⦄ := by
  unfold p521.nonzero_loop
  apply loop.spec_decr_nat (fun q => 9 - q.1.i)
    (fun q => q.1.slice.val = x.val ∧ q.1.i ≤ 9 ∧
      (q.2.val = 0 ↔ wordsNat (x.val.take q.1.i) = 0))
  · rintro ⟨it, a⟩ ⟨ht, hi, ha⟩
    simp only at ht hi ha ⊢
    unfold p521.nonzero_loop.body
    simp only [core.slice.iter.IteratorSliceIter.next]
    have hsl : it.slice.len.val = 9 := by simp [Slice.len, ht]
    split
    · rename_i hlt
      have hget : it.slice[it.i] = x.val[it.i]'(by simp; omega) := by
        change it.slice.val[it.i] = _
        simp only [ht]
      simp only [lift, bind_ok]
      apply (WP.spec_ok _).mpr
      dsimp only
      refine ⟨⟨ht, by omega, ?_⟩, by omega⟩
      rw [next_zero _ _ (by simp; omega), UScalar.val_or, Nat.or_eq_zero_iff, ha, hget]
    · rw [List.take_of_length_le (by simp; omega)] at ha
      simpa [WP.spec_ok] using ha
  · simp [ht, hi, wordsNat]

theorem nonzero_spec {x : Fe521} {a : F} (hx : Encoded x a) :
    p521.nonzero x ⦃ r => r.val = if a = 0 then 0 else 1 ⦄ := by
  unfold p521.nonzero
  step with words_spec hx as ⟨w, hw⟩
  simp only [SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  step with nonzero_loop ⟨.from w.val (by scalar_tac), 0⟩ w (by simp) rfl as ⟨d, hd⟩
  simp only [core.num.U64.wrapping_neg, low.ct.opaque, U64.Insts.RindLowCtOpaque.opaque,
    U8.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u64, low.ct.opaque_u32, lift, bind_ok]
  step as ⟨i, _, hi⟩
  have h : i.bv = if a = 0 then 0#64 else 1#64 := by
    refine hi.trans ?_
    have he := congrArg (· ^^^ 1#64) (is_zero_bv d.bv)
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at he
    have hz : d.bv = 0#64 ↔ a = 0 := by
      rw [BitVec.toNat_eq, UScalar.bv_toNat, BitVec.toNat_zero, hd, hw, ZMod.val_eq_zero]
    simp only [hz] at he
    split_ifs at he ⊢ <;> exact he
  simp only [UScalar.cast_val_eq, UScalarTy.numBits, ← UScalar.bv_toNat i, h]
  split <;> rfl

theorem public_zero_spec {x : Fe521} {a : F} (hx : Encoded x a) :
    p521.public_is_zero x ⦃ r => r ↔ a = 0 ⦄ := by
  unfold p521.public_is_zero
  step with words_spec hx as ⟨w, hw⟩
  let z := Array.repeat 9#usize 0#u64
  have he : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 w z =
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU64 w.to_slice z.to_slice := by
    simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq, Array.val_to_slice]
  rw [he]
  apply WP.spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec _ _ _ (fun x y => by simp [liftFun2]))
  intro r hr
  rw [hr, Slice.eq_iff, Array.val_to_slice, Array.val_to_slice,
    ← wordsNat_inj _ _ (by simp), hw, show wordsNat z.val = 0 by rfl, ZMod.val_eq_zero]

end rind.armv7.nist.P521
