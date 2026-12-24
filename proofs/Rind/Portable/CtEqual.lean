module
public import Rind.Portable.Funs
public import Rind.Bytes
public import Rind.Slice
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# The constant-time compares on the portable backend

`low::generic::ct_equal` compares two slices through `ct_compare_16`, for
16-byte ones, or `ct_compare_bytes`. Here we prove the contracts over their
translation, whose only opaque step is `low::ct::opaque`'s barrier, the
identity. On x86_64 and AArch64 the contracts come from Lean proofs of the
emitted assembly.
-/

namespace rind.portable

theorem val_eq_zero {ty : UScalarTy} (x : UScalar ty) : x.val = 0 ↔ x.bv = 0#_ := by
  rw [UScalar.val, BitVec.toNat_eq, BitVec.toNat_zero]

theorem or_eq_zero (x y : U8) : (x ||| y).val = 0 ↔ x.val = 0 ∧ y.val = 0 := by
  rw [val_eq_zero, val_eq_zero, val_eq_zero, UScalar.bv_or]
  exact BitVec.or_eq_zero_iff

theorem xor_eq_zero (x y : U8) : (x ^^^ y).val = 0 ↔ x = y := by
  rw [val_eq_zero, UScalar.bv_xor, U8.eq_equiv_bv_eq]
  exact BitVec.xor_eq_zero_iff

/-- Base-256 digits of one length that read as the same number are the same. -/
theorem ofDigits_inj : ∀ {l1 l2 : List Nat}, l1.length = l2.length →
    (∀ d ∈ l1, d < 256) → (∀ d ∈ l2, d < 256) →
    Nat.ofDigits 256 l1 = Nat.ofDigits 256 l2 → l1 = l2
  | [], [], _, _, _, _ => rfl
  | a :: xs, b :: ys, hl, h1, h2, h => by
    simp only [Nat.ofDigits_cons] at h
    have ha := h1 a (by simp)
    have hb := h2 b (by simp)
    have e : a = b := by omega
    subst e
    rw [ofDigits_inj (l1 := xs) (l2 := ys) (by simpa using hl) (fun d hd => h1 d (by simp [hd]))
      (fun d hd => h2 d (by simp [hd])) (by omega)]

/-- Bytes of one length that read as the same little-endian number are the
same. -/
theorem fromLEBytes_inj {a b : List U8} (hl : a.length = b.length)
    (h : (BitVec.fromLEBytes (a.map (·.bv))).toNat = (BitVec.fromLEBytes (b.map (·.bv))).toNat) :
    a = b := by
  rw [spec.toNat_fromLEBytes, spec.toNat_fromLEBytes, List.map_map, List.map_map] at h
  have := ofDigits_inj (by simpa using hl) (by simp; intro u _; scalar_tac)
    (by simp; intro u _; scalar_tac) h
  exact List.map_injective_iff.2 (fun x y hxy => by
    rw [U8.eq_equiv_bv_eq]; exact BitVec.eq_of_toNat_eq hxy) this

/-- A value of twice `n` bits is zero exactly when both its halves are. -/
theorem halves_eq_zero {n : Nat} (x : BitVec (2 * n)) :
    x.setWidth n = 0#n ∧ (x >>> n).setWidth n = 0#n ↔ x = 0#(2 * n) := by
  have hx := x.isLt
  simp only [BitVec.toNat_eq, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_zero,
    Nat.shiftRight_eq_div_pow]
  have hp : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [two_mul, Nat.pow_add]
  rw [hp] at hx
  constructor
  · rintro ⟨h1, h2⟩
    rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hx)] at h2
    rw [← Nat.div_add_mod x.toNat (2 ^ n), h1, h2]; simp
  · intro h; simp [h]

/-- `ct_compare_16`'s fold of 128 bits into 32 is zero exactly when they are. -/
theorem fold_eq_zero (d : BitVec 128) :
    ((d.setWidth 64 ||| (d >>> 64).setWidth 64).setWidth 32 |||
      ((d.setWidth 64 ||| (d >>> 64).setWidth 64) >>> 32).setWidth 32) = 0#32 ↔ d = 0#128 := by
  rw [BitVec.or_eq_zero_iff, halves_eq_zero (n := 32), BitVec.or_eq_zero_iff,
    halves_eq_zero (n := 64) d]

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

/-- `ct_compare_16` returns zero exactly when the blocks are equal. -/
@[step]
theorem ct_compare_16_spec (a b : Std.Array U8 16#usize) :
    low.portable.cpu.ct_compare_16 a b ⦃ r => (r.val = 0 ↔ a.val = b.val) ⦄ := by
  unfold low.portable.cpu.ct_compare_16
  simp only [lift, bind_ok, low.ct.opaque, U64.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u64]
  step as ⟨i3, _, hi3⟩
  step as ⟨i7, _, hi7⟩
  have la : a.val.length = 16 := a.property
  have lb : b.val.length = 16 := b.property
  have hw : 32 ≤ UScalarTy.Usize.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
  have hxy : (core.num.U128.from_le_bytes a).bv = (core.num.U128.from_le_bytes b).bv ↔
      a.val = b.val := by
    have ha := core.num.U128.from_le_bytes.step_spec a
    have hb := core.num.U128.from_le_bytes.step_spec b
    simp only [lift, WP.spec_ok] at ha hb
    constructor
    · intro h
      apply fromLEBytes_inj (by rw [la, lb])
      rw [ha, hb] at h
      have := congrArg BitVec.toNat h
      rwa [BitVec.toNat_cast, BitVec.toNat_cast] at this
    · intro h
      obtain rfl : a = b := (Array.eq_iff a b).2 h
      rfl
  generalize hd : (core.num.U128.from_le_bytes a ^^^ core.num.U128.from_le_bytes b).bv = d
  have hd0 : d = 0#128 ↔ a.val = b.val := by
    rw [← hxy, ← hd, UScalar.bv_xor]
    exact BitVec.xor_eq_zero_iff
  rw [← hd0, ← fold_eq_zero]
  have hr : ∀ s : U32, (UScalar.cast .Usize s).val = 0 ↔ UScalar.bv s = 0#32 := by
    intro s
    rw [UScalar.cast_val_mod_pow_greater_numBits_eq _ s hw]
    exact val_eq_zero s
  simp only [hr, UScalar.bv_or, UScalar.cast_bv_eq, hi3, hi7, hd]
  rfl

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
    low.portable.cpu.ct_compare_bytes a b ⦃ r =>
      (r.val = 0 ↔ a.val.take (min a.length b.length) = b.val.take (min a.length b.length)) ⦄ := by
  unfold low.portable.cpu.ct_compare_bytes
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.zip.trait_default,
    core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  unfold low.portable.cpu.ct_compare_bytes_loop
  apply loop.spec_decr_nat (fun x => a.length - x.1.fst.i)
    (fun x => ∃ i, x.1 = ⟨⟨a, i⟩, ⟨b, i⟩⟩ ∧ i ≤ a.length ∧ i ≤ b.length ∧
      (x.2.val = 0 ↔ a.val.take i = b.val.take i))
  · rintro ⟨_, diff⟩ ⟨i, rfl, hia, hib, hd⟩
    simp only at hd ⊢
    unfold low.portable.cpu.ct_compare_bytes_loop.body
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

end rind.portable
