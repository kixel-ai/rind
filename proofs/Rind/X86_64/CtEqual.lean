module
public import Rind.X86_64.CtEqualBindings
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# The constant-time compare on x86_64

`low::generic::ct_equal` compares two slices through `ct_compare_16`, for
16-byte ones, whose contract `CtEqualBindings.lean` holds, or
`ct_compare_bytes`, proven here over its translation, whose only opaque step is
`low::ct::opaque`'s barrier, the identity. `admin/prove` copies this file for
AArch64 and the portable backend, each over its own `CtEqualBindings.lean`, and
for Argon2's shared translation. Armv7 proves the same results over its own
generated contracts.
-/

namespace rind.x86_64

theorem val_eq_zero {ty : UScalarTy} (x : UScalar ty) : x.val = 0 ↔ x.bv = 0#_ := by
  rw [UScalar.val, BitVec.toNat_eq, BitVec.toNat_zero]

theorem or_eq_zero (x y : U8) : (x ||| y).val = 0 ↔ x.val = 0 ∧ y.val = 0 := by
  rw [val_eq_zero, val_eq_zero, val_eq_zero, UScalar.bv_or]
  exact BitVec.or_eq_zero_iff

theorem xor_eq_zero (x y : U8) : (x ^^^ y).val = 0 ↔ x = y := by
  rw [val_eq_zero, UScalar.bv_xor, U8.eq_equiv_bv_eq]
  exact BitVec.xor_eq_zero_iff

/-- `low::ct::opaque` returns the byte it hides. -/
theorem opaque_u8 (x : U8) : low.ct.opaque U8.Insts.RindLowCtOpaque x = ok x := by
  simp only [low.ct.opaque, U8.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u32, lift, bind_ok]
  congr 1
  apply UScalar.eq_of_val_eq
  scalar_tac

/-- Prefixes agree on one byte more exactly when they agree and so does that
byte. -/
theorem take_succ_eq_iff {x y : List U8} {i : Nat} (hx : i < x.length) (hy : i < y.length) :
    x.take (i + 1) = y.take (i + 1) ↔ x.take i = y.take i ∧ x[i] = y[i] := by
  rw [List.take_succ_eq_append_getElem hx, List.take_succ_eq_append_getElem hy]
  constructor
  · intro h
    have := List.append_inj' h rfl
    exact ⟨this.1, by simpa using this.2⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

/-- Two slices' zipped iterators, both at `i`, give the bytes there while each
slice has one. -/
theorem zip_next_spec (a b : Slice U8) (i : Nat) (ha : i ≤ a.length) (hb : i ≤ b.length) :
    core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      (core.iter.traits.iterator.IteratorSliceIter U8) (core.iter.traits.iterator.IteratorSliceIter U8)
      ⟨⟨a, i⟩, ⟨b, i⟩⟩ ⦃ o z =>
        match o with
        | none => i = min a.length b.length
        | some p => z = ⟨⟨a, i + 1⟩, ⟨b, i + 1⟩⟩ ∧ i < a.length ∧ i < b.length ∧
            a.val[i]? = some p.1 ∧ b.val[i]? = some p.2 ⦄ := by
  unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
  simp only [core.slice.iter.IteratorSliceIter.next, Slice.len_val]
  by_cases ha' : i < a.length
  · by_cases hb' : i < b.length
    · simp [ha', hb']
      exact ⟨rfl, rfl⟩
    · simp only [Slice.length] at *
      simp [ha', hb']
      omega
  · simp only [Slice.length] at *
    simp [ha']
    omega

/-- `ct_compare_bytes` returns zero exactly when the bytes up to the shorter
length are equal. -/
@[step]
theorem ct_compare_bytes_spec (a b : Slice U8) :
    low.generic.ct_equal.ct_compare_bytes a b ⦃ r =>
      (r.val = 0 ↔ a.val.take (min a.length b.length) = b.val.take (min a.length b.length)) ⦄ := by
  unfold low.generic.ct_equal.ct_compare_bytes
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.zip.trait_default,
    core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  unfold low.generic.ct_equal.ct_compare_bytes_loop
  apply loop.spec_decr_nat (fun x => a.length - x.1.fst.i)
    (fun x => ∃ i, x.1 = ⟨⟨a, i⟩, ⟨b, i⟩⟩ ∧ i ≤ a.length ∧ i ≤ b.length ∧
      (x.2.val = 0 ↔ a.val.take i = b.val.take i))
  · rintro ⟨_, diff⟩ ⟨i, rfl, hia, hib, hd⟩
    simp only at hd ⊢
    unfold low.generic.ct_equal.ct_compare_bytes_loop.body
    apply WP.spec_bind (zip_next_spec a b i hia hib)
    rintro ⟨_ | ⟨x, y⟩, z⟩ h
    · simp only [WP.uncurry'] at h
      refine (WP.spec_ok _).mpr ?_
      show diff.val = 0 ↔ _
      rw [hd, ← h]
    · simp only [WP.uncurry'] at h
      obtain ⟨rfl, ha, hb, hx, hy⟩ := h
      simp only [lift, bind_ok, opaque_u8]
      refine (WP.spec_ok _).mpr ⟨⟨i + 1, rfl, ha, hb, ?_⟩, ?_⟩
      · show (diff ||| (x ^^^ y)).val = 0 ↔ _
        rw [or_eq_zero, xor_eq_zero, hd, take_succ_eq_iff ha hb]
        rw [List.getElem?_eq_getElem ha, Option.some.injEq] at hx
        rw [List.getElem?_eq_getElem hb, Option.some.injEq] at hy
        rw [hx, hy]
      · show a.length - (i + 1) < a.length - i
        omega
  · exact ⟨0, rfl, Nat.zero_le _, Nat.zero_le _, by simp⟩

/-- The flag `low::ct::is_zero` folds a word to: its top bit, after an OR
with its negation, is set exactly when the word is nonzero. -/
theorem bv_flag {w : Nat} (hw : w = 32 ∨ w = 64) (x : BitVec w) :
    ((x ||| -x) >>> (w - 1) ^^^ 1#w) &&& 1#w = 1#w ↔ x = 0#w := by
  have hmsb : ((x ||| -x) >>> (w - 1)).getLsbD 0 = (x ||| -x).msb := by
    rw [BitVec.getLsbD_ushiftRight, BitVec.msb_eq_getLsbD_last]; simp
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD, BitVec.getLsbD_xor, hmsb, BitVec.msb_or, BitVec.msb_neg]
  by_cases h0 : x = 0#w
  · subst h0; rcases hw with rfl | rfl <;> decide
  · by_cases hm : x = BitVec.intMin w
    · subst hm; rcases hw with rfl | rfl <;> simp [h0, BitVec.msb_intMin]
    · have h0' : (x != 0#w) = true := bne_iff_ne.mpr h0
      have hm' : (x != BitVec.intMin w) = true := bne_iff_ne.mpr hm
      simp only [h0', hm', Bool.true_and, Bool.true_xor, Bool.or_not_self, iff_false_intro h0]
      rcases hw with rfl | rfl <;> decide

/-- `low::ct::is_zero`'s result, 1 for zero and 0 otherwise. -/
theorem is_zero_bv (x : BitVec 64) :
    ((x ||| -x) >>> 63) ^^^ 1#64 = if x = 0#64 then 1#64 else 0#64 := by
  have hlt : ((x ||| -x) >>> 63).toNat < 2 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := (x ||| -x).isLt; omega
  have hf := bv_flag (w := 64) (Or.inr rfl) x
  have hs : (x ||| -x) >>> 63 = 0#64 ∨ (x ||| -x) >>> 63 = 1#64 := by
    rcases (by omega : ((x ||| -x) >>> 63).toNat = 0 ∨ ((x ||| -x) >>> 63).toNat = 1) with h | h
    · left; exact BitVec.eq_of_toNat_eq (by simp [h])
    · right; exact BitVec.eq_of_toNat_eq (by simp [h])
  rcases hs with h | h <;> rw [h] at hf ⊢ <;> split <;> simp_all

/-- `low::ct::is_zero` returns 1 for zero and 0 otherwise, through barriers
that are the values they pass on. -/
@[step]
theorem is_zero_spec (x : U64) :
    low.ct.is_zero x ⦃ r => r.val = if x.val = 0 then 1 else 0 ⦄ := by
  simp only [low.ct.is_zero, core.num.U64.wrapping_neg, low.ct.opaque, U64.Insts.RindLowCtOpaque.opaque,
    low.ct.opaque_u64, lift, bind_ok]
  step as ⟨i3, _, hi3⟩
  have h : (i3 ^^^ 1#u64).bv = if x.bv = 0#64 then 1#64 else 0#64 := by
    simp only [UScalar.bv_xor, hi3]
    simpa using is_zero_bv x.bv
  have hx : x.val = 0 ↔ x.bv = 0#64 := by
    rw [UScalar.val, BitVec.toNat_eq, BitVec.toNat_zero]
  rw [UScalar.val, h]
  by_cases h0 : x.bv = 0#64 <;> simp [h0, hx]

/-- `ct_equal_word`'s fold of its difference word `d` returns 1 exactly when
`d` is zero. -/
theorem ct_equal_diff (d : Usize) (p : Prop) [Decidable p] (hd : d.val = 0 ↔ p) :
    (do
      let i2 ← lift (UScalar.cast .U64 d)
      low.ct.is_zero i2 : Result U64) ⦃ r => r.val = if p then 1 else 0 ⦄ := by
  simp only [lift, bind_ok]
  step as ⟨r, hr⟩
  have hc : (UScalar.cast .U64 d).val = d.val :=
    UScalar.cast_val_mod_pow_greater_numBits_eq _ d (by
      rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h])
  rw [hr, hc]
  by_cases hp : p <;> simp [hp, hd]

/-- `ct_equal_word` returns 1 if its slices are equal, else 0. -/
theorem ct_equal_word_spec (h : low.entry.Entry.assert_held = ok ()) (x y : Slice U8) :
    low.generic.ct_equal.ct_equal_word x y ⦃ r => r.val = if x.val = y.val then 1 else 0 ⦄ := by
  unfold low.generic.ct_equal.ct_equal_word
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
    step with rind.spec.try_from_shared_spec 16#usize x as ⟨r⟩
    step with rind.spec.try_from_shared_spec 16#usize y as ⟨r1⟩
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
    simp only [hne, ite_true, bind_ok]
    apply ct_equal_diff
    constructor
    · intro h1; simp at h1
    · intro he; exact absurd (by simp [Slice.length, he]) hl

/-- `ct_equal` returns whether its slices are equal. -/
theorem ct_equal_spec (h : low.entry.Entry.assert_held = ok ()) (x y : Slice U8) :
    low.generic.ct_equal.ct_equal x y ⦃ b => b = decide (x.val = y.val) ⦄ := by
  unfold low.generic.ct_equal.ct_equal
  step with ct_equal_word_spec h x y as ⟨w, hw⟩
  simp only [low.ct.into_public, bind_ok, WP.spec_ok]
  by_cases he : x.val = y.val
  · simp only [he, ite_true] at hw; simp only [he, decide_true, decide_eq_true_eq]; scalar_tac
  · simp only [he, ite_false] at hw; simp only [he, decide_false, decide_eq_false_iff_not]; scalar_tac

end rind.x86_64
