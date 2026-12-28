module
public import Rind.Portable.Curve25519.CombTable
import Mathlib.Data.LawfulXor.Basic
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.edwards

/-!
# `low::portable::curve25519`'s table selection

`select` reads every row of a block and keeps the one its secret digit names,
negated for a negative digit.
-/

namespace rind.portable
open low.portable.curve25519

/-- `m` is all ones or zero, as `b` says. -/
def SelectMask (m : Limb) (b : Bool) : Prop := m.bv = if b then BitVec.allOnes _ else 0#_

@[step]
theorem is_equal_spec (x y : U8) :
    is_equal x y ⦃ r => SelectMask r (x = y) ⦄ := by
  have hd : (x ^^^ y).val = 0 ↔ x = y := by
    rw [UScalar.val_xor, xor_eq_zero_iff]
    exact ⟨UScalar.eq_of_val_eq, fun h => h ▸ rfl⟩
  have hlt := (x ^^^ y).hBounds
  unfold is_equal
  simp only [lift, bind_ok, low.ct.opaque, U64.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u64]
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  have h1 : i3.val = if x = y then 1 else 0 := by
    rw [h3, core.num.U64.wrapping_sub_val_eq, UScalar.cast_val_eq, h2, Nat.shiftRight_eq_div_pow]
    rw [UScalar.ofNatCore_val_eq]
    simp only [← hd, UScalar.size, UScalarTy.numBits] at hlt ⊢
    split <;> omega
  split at h1
  · obtain rfl : i3 = (⟨1#_⟩ : Limb) := UScalar.eq_of_val_eq h1
    simp only [SelectMask, *]
    decide
  · obtain rfl : i3 = (⟨0#_⟩ : Limb) := UScalar.eq_of_val_eq h1
    simp only [SelectMask, *]
    decide

theorem or_mask {m : Limb} {b : Bool} (hm : SelectMask m b) (r e : Limb) :
    (r ||| (e &&& m)).val = r.val ||| (if b then e.val else 0) := by
  rw [UScalar.val_or, UScalar.val_and]
  have h := congrArg BitVec.toNat hm
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, Nat.zero_mod, UScalar.bv_toNat] at h
    simp [h]
  · simp only [↓reduceIte, BitVec.toNat_allOnes, UScalar.bv_toNat] at h
    rw [h, ite_eq_left rfl]
    exact congrArg (r.val ||| ·) (Nat.and_two_pow_sub_one_of_lt_two_pow e.hBounds)

theorem select_row_spec (row : Row) (m : Limb) (b : Bool) (hm : SelectMask m b) (entry : Slice Limb)
    (he : entry.val.length = 3 * nLimbs) :
    select_loop0_loop0 row m entry 0#usize ⦃ r => ∀ n < 3 * nLimbs,
      r.val[n]!.val = row.val[n]!.val ||| (if b then entry.val[n]!.val else 0) ⦄ := by
  unfold select_loop0_loop0
  apply loop.spec_decr_nat (fun s => 3 * nLimbs - s.2.val)
    (fun s => s.2.val ≤ 3 * nLimbs ∧ ∀ n < 3 * nLimbs,
      s.1.val[n]!.val = row.val[n]!.val ||| (if b ∧ n < s.2.val then entry.val[n]!.val else 0))
  · rintro ⟨r, i⟩ ⟨hi, h⟩
    dsimp only at hi h ⊢
    unfold select_loop0_loop0.body N
    have hl : r.val.length = 3 * nLimbs := r.property
    simp only [nLimbs] at *
    step as ⟨i1, h1⟩
    split
    · step as ⟨i2, h2⟩
      simp only [lift, bind_ok]
      step as ⟨i4, h4⟩
      step as ⟨a, ha⟩
      step as ⟨i6, h6⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro n hn
      rw [ha, Std.Array.set_val_eq, getElem!_pos _ _ (by simp; omega), List.getElem_set, h6]
      split
      · rename_i e
        subst e
        have := h _ hn
        simp only [lt_irrefl, and_false, ↓reduceIte, Nat.or_zero] at this
        rw [or_mask hm, h4, ← getElem!_pos, this, h2, ← getElem!_pos]
        simp
      · rw [← getElem!_pos, h n hn]
        simp only [show (n < i.val + 1) = (n < i.val) by apply propext; omega]
    · simp only [WP.spec_ok]
      intro n hn
      rw [h n hn]
      simp only [show n < i.val by scalar_tac, and_true]
  · exact ⟨by simp, by simp⟩

/-- The row a block's entries leave for magnitude `m`. -/
theorem select_rows_spec (m : U8) (row : Row) (entries : Slice Limb) (he : entries.val.length = 8 * (3 * nLimbs)) :
    select_loop0 m row entries 0#usize ⦃ r => ∀ n < 3 * nLimbs,
      r.val[n]!.val = row.val[n]!.val |||
        (if 1 ≤ m.val ∧ m.val ≤ 8 then entries.val[(m.val - 1) * (3 * nLimbs) + n]!.val else 0) ⦄ := by
  unfold select_loop0
  apply loop.spec_decr_nat (fun s => 8 - s.2.val)
    (fun s => s.2.val ≤ 8 ∧ ∀ n < 3 * nLimbs,
      s.1.val[n]!.val = row.val[n]!.val |||
        (if 1 ≤ m.val ∧ m.val ≤ s.2.val then entries.val[(m.val - 1) * (3 * nLimbs) + n]!.val else 0))
  · rintro ⟨r, j⟩ ⟨hj, h⟩
    dsimp only at hj h ⊢
    unfold select_loop0.body N
    simp only [low.ct.opaque, U64.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u64]
    split
    · have hc : (UScalar.cast .U8 j).val = j.val := by
        rw [UScalar.cast_val_eq, UScalarTy.numBits]
        scalar_tac
      simp only [lift, bind_ok]
      step as ⟨i1, h1⟩
      step as ⟨mask, hm⟩
      step as ⟨i3, h3⟩
      step as ⟨i4, h4⟩
      step as ⟨i5, h5⟩
      step as ⟨i6, h6⟩
      step as ⟨i7, h7⟩
      step as ⟨entry, hent⟩
      have hl : entry.val.length = 3 * nLimbs := by
        rw [← Slice.length, ‹entry.length = _›]
        simp only [nLimbs]
        omega
      step with select_row_spec _ _ _ hm _ hl as ⟨row1, hr⟩
      step as ⟨j1, hj1⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      intro n hn
      have hget : entry.val[n]! = entries.val[j.val * (3 * nLimbs) + n]! := by
        have hle : j.val * (3 * nLimbs) + n < entries.val.length := by
          simp only [nLimbs] at he hn ⊢
          scalar_tac
        rw [getElem!_pos entry.val n (by rw [hl]; exact hn), getElem!_pos entries.val _ hle]
        simp only [hent, List.slice, List.getElem_take, List.getElem_drop]
        congr 1
        simp only [nLimbs]
        omega
      have hmi : m = i1 ↔ m.val = j.val + 1 := by
        rw [← hc, ← h1]
        exact ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩
      rw [hr n hn, h n hn, hget, hj1]
      by_cases hmj : m.val = j.val + 1
      · simp only [hmi, hmj, decide_true, ↓reduceIte, Nat.add_sub_cancel, le_refl, Nat.le_add_left,
          true_and, Nat.not_succ_le_self, Nat.or_zero, and_true]
      · simp only [hmi, hmj, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.or_zero,
          show (m.val ≤ j.val + 1) = (m.val ≤ j.val) by apply propext; omega]
    · simp only [WP.spec_ok]
      intro n hn
      rw [h n hn, show j.val = 8 by scalar_tac]
  · exact ⟨by simp, fun n _ => by simp [show ¬ (1 ≤ m.val ∧ m.val = 0) by omega]⟩

/-- A row's coordinate `m`. -/
theorem affine_spec (row : Row) :
    affine row ⦃ q => q.yplusx.val = row.val.slice 0 nLimbs ∧
      q.yminusx.val = row.val.slice nLimbs (2 * nLimbs) ∧
      q.xy2d.val = row.val.slice (2 * nLimbs) (3 * nLimbs) ⦄ := by
  have hl : row.val.length = 3 * nLimbs := row.property
  unfold affine N
  step*
  have hr : (Array.to_slice row).val = row.val := by simp
  subst s2_post s5_post s8_post to_slice_mut_back_post to_slice_mut_back1_post to_slice_mut_back2_post
  rw [Array.from_slice_val _ _ s1_post1, Array.from_slice_val _ _ (by scalar_tac),
    Array.from_slice_val _ _ (by scalar_tac), s1_post, s4_post, s7_post, i_post, hr]
  refine ⟨rfl, rfl, ?_⟩
  rw [List.slice, List.take_of_length_le (by rw [List.length_drop, hl])]

theorem affine_negate_spec (yp ym xy neg : Fe) (m : Limb) (b : Bool) (hm : SelectMask m b) :
    select_loop1 yp ym xy neg m 0#usize ⦃ yp' ym' xy' =>
      yp' = (if b then ym else yp) ∧ ym' = (if b then yp else ym) ∧ xy' = (if b then neg else xy) ⦄ := by
  unfold select_loop1
  apply loop.spec_decr_nat (fun s => nLimbs - s.2.2.2.2.val)
    (fun s => s.2.2.2.2.val ≤ nLimbs ∧ s.2.2.2.1 = neg ∧
      (∀ j < nLimbs, s.1.val[j]! = if j < s.2.2.2.2.val then (if b then ym else yp).val[j]! else yp.val[j]!) ∧
      (∀ j < nLimbs, s.2.1.val[j]! = if j < s.2.2.2.2.val then (if b then yp else ym).val[j]! else ym.val[j]!) ∧
      ∀ j < nLimbs, s.2.2.1.val[j]! = if j < s.2.2.2.2.val then (if b then neg else xy).val[j]! else xy.val[j]!)
  · rintro ⟨yp', ym', xy', neg', i⟩ ⟨hi, rfl, hp, hq, hr⟩
    dsimp only at hi hp hq hr ⊢
    unfold select_loop1.body N
    have lp : yp'.val.length = nLimbs := yp'.property
    have lq : ym'.val.length = nLimbs := ym'.property
    have lr : xy'.val.length = nLimbs := xy'.property
    split
    · have hlt : i.val < nLimbs := by scalar_tac
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      have e1 := hp i.val hlt
      have e2 := hq i.val hlt
      have e3 := hr i.val hlt
      rw [ite_eq_right (lt_irrefl _), getElem!_pos _ _ (by scalar_tac), ← h1] at e1
      rw [ite_eq_right (lt_irrefl _), getElem!_pos _ _ (by scalar_tac), ← h2] at e2
      obtain ⟨m1, m2⟩ := xor_and_mask b m i1 i2 hm
      simp only [lift, bind_ok, m1, m2]
      step as ⟨a, ha⟩
      step as ⟨a1, ha1⟩
      step as ⟨i6, h6⟩
      step as ⟨i7, h7⟩
      rw [ite_eq_right (lt_irrefl _), getElem!_pos _ _ (by scalar_tac), ← h6] at e3
      rw [← getElem!_pos] at h7
      obtain ⟨m3, -⟩ := xor_and_mask b m i6 i7 hm
      simp only [m3]
      step as ⟨a2, ha2⟩
      step as ⟨i11, h11⟩
      refine ⟨by omega, ?_, ?_, ?_, by omega⟩ <;> intro j hj
      · rw [ha, Std.Array.set_val_eq, getElem!_pos _ _ (by simp; omega), List.getElem_set, h11]
        split
        · rename_i h
          subst h
          rw [ite_eq_left (Nat.lt_succ_self _)]
          cases b <;> simp [e1, e2]
        · rw [← getElem!_pos, hp j hj]
          simp only [show (j < i.val + 1) = (j < i.val) by apply propext; omega]
      · rw [ha1, Std.Array.set_val_eq, getElem!_pos _ _ (by simp; omega), List.getElem_set, h11]
        split
        · rename_i h
          subst h
          rw [ite_eq_left (Nat.lt_succ_self _)]
          cases b <;> simp [e1, e2]
        · rw [← getElem!_pos, hq j hj]
          simp only [show (j < i.val + 1) = (j < i.val) by apply propext; omega]
      · rw [ha2, Std.Array.set_val_eq, getElem!_pos _ _ (by simp; omega), List.getElem_set, h11]
        split
        · rename_i h
          subst h
          rw [ite_eq_left (Nat.lt_succ_self _)]
          cases b <;> simp [e3, h7]
        · rw [← getElem!_pos, hr j hj]
          simp only [show (j < i.val + 1) = (j < i.val) by apply propext; omega]
    · have hge : i.val = nLimbs := Nat.le_antisymm hi (by scalar_tac)
      rw [hge] at hp hq hr
      simp only [WP.spec_ok]
      exact ⟨fe_ext fun j hj => by rw [hp j hj, ite_eq_left hj],
        fe_ext fun j hj => by rw [hq j hj, ite_eq_left hj],
        fe_ext fun j hj => by rw [hr j hj, ite_eq_left hj]⟩
  · exact ⟨by scalar_tac, rfl, by simp, by simp, by simp⟩

/-- A field element from its limbs' values. -/
theorem fe_of_limbs {x : Fe} {f : Nat → Nat} (h : ∀ n < nLimbs, x.val[n]!.val = f n) :
    fe x = (evalRadix nLimbs 0 ((List.range nLimbs).map f) : Nat) := by
  have hl : x.val.length = nLimbs := x.property
  have he : x.val.map (·.val) = (List.range nLimbs).map f := by
    refine List.ext_getElem (by rw [List.length_map, List.length_map, List.length_range, hl]) fun n h1 h2 => ?_
    have hn : n < nLimbs := by simpa using h2
    rw [List.getElem_map, List.getElem_map, List.getElem_range, ← h n hn, getElem!_pos x.val n (by omega)]
  rw [fe, limbsNat, he]

theorem unit_limbs {x : Fe} (h : ∀ n < nLimbs, x.val[n]!.val = if n = 0 then 1 else 0) : Tight x ∧ fe x = 1 := by
  refine ⟨fun n hn => ?_, by rw [fe_of_limbs h]; decide +kernel⟩
  rw [h n hn]
  have : 1 ≤ tight25519 nLimbs n := Nat.one_le_two_pow
  split <;> omega

theorem zero_limbs {x : Fe} (h : ∀ n < nLimbs, x.val[n]!.val = 0) : Tight x ∧ fe x = 0 := by
  refine ⟨fun n hn => by rw [h n hn]; exact Nat.zero_le _, by rw [fe_of_limbs h]; decide +kernel⟩

theorem slice_get (l : List Limb) (a b n : Nat) (h : a + n < l.length) (hb : a + n < b) :
    (l.slice a b)[n]! = l[a + n]! := by
  rw [getElem!_pos _ _ (by rw [List.slice, List.length_take, List.length_drop]; omega), getElem!_pos l _ h]
  simp only [List.slice, List.getElem_take, List.getElem_drop]

theorem digit_bits : ∀ b : BitVec 8,
    ((b.sshiftRight 7).toNat = if b.toInt < 0 then 255 else 0) ∧
      ((b ^^^ b.sshiftRight 7) - b.sshiftRight 7).toNat = b.toInt.natAbs := by
  decide +kernel

theorem comb_slice_spec (t : Comb) (base : Usize) (hb : base.val ≤ 24 * (3 * nLimbs)) :
    (do
      let i9 ← 8#usize * 3#usize
      let i10 ← i9 * low.portable.curve25519.N
      let i11 ← base + i10
      core.slice.index.SliceIndexRangeUsizeSlice.index { start := base, «end» := i11 } t.to_slice)
      ⦃ e => e.val = t.val.slice base.val (base.val + 8 * (3 * nLimbs)) ∧ e.val.length = 8 * (3 * nLimbs) ⦄ := by
  unfold low.portable.curve25519.N
  simp only [nLimbs] at *
  step as ⟨i9, h9⟩
  step as ⟨i10, h10⟩
  step as ⟨i11, h11⟩
  step as ⟨e, he, hl⟩
  refine ⟨by rw [he, h11, h10, h9]; simp, ?_⟩
  rw [← Slice.length, hl]
  omega

theorem comb_length (c : Nat) : (comb c).length = 32 * (3 * nLimbs) := by
  unfold comb
  split <;> exact Std.Array.property _

theorem combLimbs_length (i j m : Nat) (hj : j < 8) (hm : m < 3) : (combLimbs i j m).length = nLimbs := by
  rw [combLimbs, rowLimbs, List.length_take, List.length_drop, comb_length]
  simp only [nLimbs]
  omega

theorem combLimbs_get (i j m n : Nat) (hj : j < 8) (hm : m < 3) (hn : n < nLimbs) :
    (combLimbs i j m)[n]! =
      ((comb (i / 4)).slice (i % 4 * 8 * 3 * nLimbs) (i % 4 * 8 * 3 * nLimbs + 8 * (3 * nLimbs)))[
        j * (3 * nLimbs) + (m * nLimbs + n)]! := by
  have hc := comb_length (i / 4)
  have hl := combLimbs_length i j m hj hm
  simp only [nLimbs] at hc hn hl ⊢
  rw [getElem!_pos _ _ (by rw [hl]; exact hn),
    getElem!_pos _ _ (by rw [List.slice, List.length_take, List.length_drop, hc]; omega)]
  simp only [combLimbs, rowLimbs, List.slice, List.getElem_take, List.getElem_drop, nLimbs]
  congr 1
  omega

theorem slice_eq (row : Row) (l : List Limb) (a : Nat) (ha : a ≤ 2 * nLimbs) (hl : l.length = nLimbs)
    (h : ∀ n < nLimbs, row.val[a + n]!.val = l[n]!.val) : row.val.slice a (a + nLimbs) = l := by
  have hr : row.val.length = 3 * nLimbs := row.property
  have hs : (row.val.slice a (a + nLimbs)).length = nLimbs := by
    rw [List.slice, List.length_take, List.length_drop, hr]
    omega
  refine List.ext_getElem (hs.trans hl.symm) fun n h1 h2 => UScalar.eq_of_val_eq ?_
  have := h n (hl ▸ h2)
  rw [getElem!_pos row.val _ (by omega), getElem!_pos l _ h2] at this
  simpa only [List.slice, List.getElem_take, List.getElem_drop] using this

/-- `select` is the multiple of `256 ^ block * B` that its digit names. -/
@[step]
theorem select_spec (block : Usize) (digit : I8) (hb : block.val < 32) (hd : -8 ≤ digit.val ∧ digit.val ≤ 8) :
    low.portable.curve25519.select block digit ⦃ q => IsAff q ((digit.val * 256 ^ block.val : Int) • Bpt) ⦄ := by
  unfold low.portable.curve25519.select N
  simp only [low.ct.opaque, U64.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u64]
  step as ⟨i, hi, hi'⟩
  simp only [lift, bind_ok]
  generalize hs : IScalar.hcast .U8 i = sign
  generalize hm : core.num.U8.wrapping_sub (IScalar.hcast .U8 digit ^^^ sign) sign = m
  step as ⟨zero, hz⟩
  step as ⟨row1, h1⟩
  step as ⟨row2, h2⟩
  step as ⟨chunk, hc⟩
  step as ⟨i6, h6⟩
  step as ⟨i7, h7⟩
  step as ⟨i8, h8⟩
  step as ⟨base, hbase⟩
  apply WP.spec_bind (Pₘ := fun e => e.val = (comb (block.val / 4)).slice base.val (base.val + 8 * (3 * nLimbs)) ∧
    e.val.length = 8 * (3 * nLimbs))
  · have hc8 : chunk.val < 8 := by omega
    have hle : base.val ≤ 24 * (3 * nLimbs) := by
      simp only [nLimbs]
      omega
    have hs := fun t => comb_slice_spec t base hle
    unfold low.portable.curve25519.N at hs
    rw [← hc]
    obtain h | h | h | h | h | h | h | h : chunk.val = 0 ∨ chunk.val = 1 ∨ chunk.val = 2 ∨ chunk.val = 3 ∨
      chunk.val = 4 ∨ chunk.val = 5 ∨ chunk.val = 6 ∨ chunk.val = 7 := by omega
    all_goals
      rw [h]
      exact hs _
  rintro entries ⟨he, hel⟩
  step with select_rows_spec m row2 entries hel as ⟨row3, h3⟩
  step with affine_spec as ⟨q, hq0, hq1, hq2⟩
  have hsm : sign.val = (if digit.val < 0 then 255 else 0) ∧ m.val = digit.val.natAbs := by
    have hsb : sign.bv = digit.bv.sshiftRight 7 := by
      rw [← hs, IScalar.hcast_bv_eq, hi']
      exact BitVec.signExtend_eq _
    obtain ⟨b1, b2⟩ := digit_bits digit.bv
    refine ⟨by rw [← UScalar.bv_toNat, hsb]; exact b1, ?_⟩
    rw [← UScalar.bv_toNat, ← hm]
    refine (congrArg BitVec.toNat (UScalar.wrapping_sub_bv_eq _ _)).trans ?_
    rw [UScalar.bv_xor, hsb, IScalar.hcast_bv_eq]
    exact (congrArg (fun b => ((b ^^^ digit.bv.sshiftRight 7) - digit.bv.sshiftRight 7).toNat)
      (BitVec.signExtend_eq _)).trans b2
  have hm8 : m.val ≤ 8 := by omega
  have hz1 : ∀ o : Limb, o.val = 1 → (zero &&& o).val = if m.val = 0 then 1 else 0 := by
    intro o ho
    have h := congrArg BitVec.toNat hz
    have hm0 : m = 0#u8 ↔ m.val = 0 := ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
    simp only [hm0] at h
    rw [UScalar.val_and, ho, ← UScalar.bv_toNat, h]
    by_cases h0 : m.val = 0 <;> simp only [h0, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;> rfl
  have hr2 : ∀ n < 3 * nLimbs, row2.val[n]!.val = if m.val = 0 ∧ (n = 0 ∨ n = nLimbs) then 1 else 0 := by
    intro n hn
    simp only [nLimbs] at hn ⊢
    rw [h2, h1, Std.Array.set_val_eq, Std.Array.set_val_eq, getElem!_pos _ _ (by simp; omega), List.getElem_set,
      List.getElem_set]
    simp only [UScalar.ofNatCore_val_eq, Array.repeat_val, List.getElem_replicate]
    split
    · rw [hz1 _ rfl]
      simp [← ‹_ = n›]
    split
    · rw [hz1 _ rfl]
      simp [← ‹_ = n›]
    · rw [ite_eq_right (by omega)]
      rfl
  have key : IsAff q ((m.val * 256 ^ block.val) • Bpt) := by
    by_cases h0 : m.val = 0
    · have hrl : row3.val.length = 3 * nLimbs := row3.property
      have hv : ∀ n < 3 * nLimbs, row3.val[n]!.val = if n = 0 ∨ n = nLimbs then 1 else 0 := by
        intro n hn
        rw [h3 n hn, hr2 n hn]
        simp [h0]
      have h0N : 0 < nLimbs := by decide
      obtain ⟨t0, e0⟩ := unit_limbs (x := q.yplusx) fun n hn => by
        rw [hq0, slice_get _ _ _ _ (by omega) (by omega), hv _ (by omega)]
        simp only [show (0 + n = 0 ∨ 0 + n = nLimbs) = (n = 0) by apply propext; omega]
      obtain ⟨t1, e1⟩ := unit_limbs (x := q.yminusx) fun n hn => by
        rw [hq1, slice_get _ _ _ _ (by omega) (by omega), hv _ (by omega)]
        simp only [show (nLimbs + n = 0 ∨ nLimbs + n = nLimbs) = (n = 0) by apply propext; omega]
      obtain ⟨t2, e2⟩ := zero_limbs (x := q.xy2d) fun n hn => by
        rw [hq2, slice_get _ _ _ _ (by omega) (by omega), hv _ (by omega), ite_eq_right (by omega)]
      refine ⟨t0, t1, t2, 1, one_ne_zero, ?_⟩
      rw [e0, e1, e2, h0, Nat.zero_mul, zero_smul]
      simp
    · have hrow : ∀ k < 3, ∀ n < nLimbs, row3.val[k * nLimbs + n]!.val = (combLimbs block.val (m.val - 1) k)[n]!.val := by
        intro k hk n hn
        have hkn : k * nLimbs + n < 3 * nLimbs := by
          simp only [nLimbs] at hn ⊢
          omega
        rw [h3 _ hkn, hr2 _ hkn, combLimbs_get _ _ _ _ (by omega) hk hn, he, ite_eq_right (by omega),
          ite_eq_left (by omega), Nat.zero_or, hbase, h8, h7, h6]
      have hget : ∀ k < 3, row3.val.slice (k * nLimbs) (k * nLimbs + nLimbs) = combLimbs block.val (m.val - 1) k :=
        fun k hk => slice_eq row3 _ _ (Nat.mul_le_mul_right _ (by omega)) (combLimbs_length _ _ _ (by omega) hk)
          (hrow k hk)
      have g0 := hq0.trans (hget 0 (by omega))
      have g1 := hq1.trans (hget 1 (by omega))
      have g2 := hq2.trans (hget 2 (by omega))
      have ht := fun k n hk hn => combLimbs_tight block.val (m.val - 1) k n hb (by omega) hk hn
      have hc := combLimbs_spec block.val (m.val - 1) hb (by omega)
      rw [show m.val - 1 + 1 = m.val by omega, ← g0, ← g1, ← g2] at hc
      exact ⟨fun n hn => g0 ▸ ht 0 n (by omega) hn, fun n hn => g1 ▸ ht 1 n (by omega) hn,
        fun n hn => g2 ▸ ht 2 n (by omega) hn, hc⟩
  clear hq0 hq1 hq2 h3 hr2 he
  obtain ⟨t0, t1, t2, hq⟩ := key
  step as ⟨negated, tn, en⟩
  have hmask : SelectMask (core.num.U64.wrapping_sub core.num.U64.MIN (UScalar.cast .U64 (sign &&& 1#u8)))
      (digit.val < 0) := by
    by_cases h0 : digit.val < 0
    · obtain rfl : sign = 255#u8 := UScalar.eq_of_val_eq (by rw [hsm.1, ite_eq_left h0]; rfl)
      simp only [SelectMask, h0]
      decide
    · obtain rfl : sign = 0#u8 := UScalar.eq_of_val_eq (by rw [hsm.1, ite_eq_right h0]; rfl)
      simp only [SelectMask, h0]
      decide
  step with affine_negate_spec _ _ _ _ _ _ hmask as ⟨yp, ym, xy, hyp, hym, hxy⟩
  have hmul : ((digit.val * 256 ^ block.val : Int) • Bpt) =
      if digit.val < 0 then -((m.val * 256 ^ block.val) • Bpt) else (m.val * 256 ^ block.val) • Bpt := by
    rw [← natCast_zsmul, ← neg_zsmul, Nat.cast_mul, hsm.2]
    push_cast
    split
    · rw [abs_of_neg ‹_›, neg_mul, neg_neg]
    · rw [abs_of_nonneg (by omega)]
  rw [hmul, hyp, hym, hxy]
  by_cases h0 : digit.val < 0
  · simp only [h0, decide_true, ↓reduceIte]
    exact ⟨t1, t0, tn, en ▸ hq.neg⟩
  · simp only [h0, decide_false, ↓reduceIte, Bool.false_eq_true]
    exact ⟨t0, t1, t2, hq⟩

end rind.portable
