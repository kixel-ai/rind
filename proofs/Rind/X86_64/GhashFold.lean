module
public import Rind.X86_64.GhashNohw
public import Rind.GcmSpec
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd Polynomial

/-!
# Integer GHASH above the word multiply

The same Rust does Karatsuba, Montgomery reduction, key setup and the
block fold on both targets. Each translation supplies its own step theorem
for the 64-bit carry-less multiply.
-/

local notation "P" => Polynomial (ZMod 2)

namespace rind.x86_64.integer
open low.x86_64.ghash_nohw

/-! ## The reduction -/

theorem clmul_c64 (x : BitVec 64) :
    clmul c64 x = x.setWidth 128 <<< 63 ^^^ x.setWidth 128 <<< 62 ^^^ x.setWidth 128 <<< 57 := by
  apply toPoly_inj
  rw [toPoly_clmul, toPoly_c64, toPoly_xor, toPoly_xor, toPoly_shift x 63 (by omega), toPoly_shift x 62 (by omega),
    toPoly_shift x 57 (by omega)]
  ring

/-- `gcm_polyval_nohw`'s reduction of the product `r3:r2:r1:r0`, the high
word first. -/
def nohwReduce (r0 r1 r2 r3 : BitVec 64) : BitVec 128 :=
  let r1 := r1 ^^^ (r0 <<< 63 ^^^ r0 <<< 62 ^^^ r0 <<< 57)
  let r2 := r2 ^^^ r0 ^^^ r0 >>> 1 ^^^ r1 <<< 63 ^^^ r0 >>> 2 ^^^ r1 <<< 62 ^^^ r0 >>> 7 ^^^ r1 <<< 57
  let r3 := r3 ^^^ r1 ^^^ r1 >>> 1 ^^^ r1 >>> 2 ^^^ r1 >>> 7
  r3 ++ r2

/-- The fold by `x^-1`, `x^-2`, and `x^-7` is the PCLMULQDQ code's fold by
the reflected modulus, of the product's low and high halves. -/
theorem reduce_bv (r0 r1 r2 r3 : BitVec 64) :
    nohwReduce r0 r1 r2 r3 = reduceModel (r1 ++ r0) ((r1 ++ r0) ^^^ (r3 ++ r2)) (r3 ++ r2) := by
  simp only [nohwReduce, reduceModel, clmul_c64, swap, lo, hi]
  bv_decide

/-- The product's halves reduce to its Montgomery residue, `mulModel`'s. -/
theorem reduce_mulModel (r0 r1 r2 r3 : BitVec 64) (a b : BitVec 128)
    (h : toPoly (r1 ++ r0) + X ^ 128 * toPoly (r3 ++ r2) = toPoly a * toPoly b) :
    nohwReduce r0 r1 r2 r3 = mulModel a b := by
  apply toPoly_inj
  rw [reduce_bv]
  have := reduce_sum (r1 ++ r0) ((r1 ++ r0) ^^^ (r3 ++ r2)) (r3 ++ r2) [(a, b)] (by
    simp only [kara, toPoly_xor, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, ← h]
    linear_combination (X ^ 64 * (toPoly (r1 ++ r0) + toPoly (r3 ++ r2))) * two_eq_zero_P)
  simpa using this

/-- `gcm_polyval_nohw` multiplies the state by the table's key, both high
word last, as the PCLMULQDQ code's `mulModel` does. -/
@[step]
theorem gcm_polyval_nohw_spec (xi : Std.Array U64 2#usize) (h : NohwTable) :
    gcm_polyval_nohw xi h ⦃ r => r.val[1]!.bv ++ r.val[0]!.bv =
      mulModel (xi.val[1]!.bv ++ xi.val[0]!.bv) (h.hi.bv ++ h.lo.bv) ⦄ := by
  unfold gcm_polyval_nohw
  step*
  have hr : r34.bv ++ r28.bv = nohwReduce r0.bv r11.bv r21.bv r3.bv := by
    simp only [nohwReduce, r34_post1, r33_post1, r32_post1, r31_post1, r12_post1, i10_post1, i8_post1, i6_post1,
      i7_post1, i9_post1, i13_post1, i16_post1, i19_post1, r28_post1, r27_post1, r26_post1, r25_post1, r24_post1,
      r23_post1, r22_post1, i11_post1, i12_post1, i14_post1, i15_post1, i17_post1, i18_post1]
  have hx0 : xi.val[0]! = i := by rw [i_post, getElem!_pos xi.val 0 (by simp)]
  have hx1 : xi.val[1]! = i1 := by rw [i1_post, getElem!_pos xi.val 1 (by simp)]
  simp only [Std.Array.make, Std.Array.from_val, List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
    Option.getD_some, hx0, hx1]
  rw [hr]
  apply reduce_mulModel
  simp only [toPoly_append, toPoly_xor, r11_post1, mid01_post1, i4_post1, r21_post1, mid11_post1, i5_post1]
  simp only [i2_post1, i3_post1, toPoly_xor] at mid0_post
  linear_combination (1 + X ^ 64) * r0_post + (X ^ 128 + X ^ 64) * r2_post + X ^ 64 * mid0_post +
    X ^ 64 * (toPoly i.bv * toPoly h.lo.bv + toPoly i1.bv * toPoly h.hi.bv) * two_eq_zero_P

/-! ## The key -/

/-- A table holds the GHASH key `H` shifted as Vale's `shift_key_1` does, its
high word first. -/
def TableFor (H : P) (t : NohwTable) : Prop :=
  toPoly (t.hi.bv ++ t.lo.bv) = shiftKey1 128 gf128ModulusLowTerms H

/-- `mulX_POLYVAL` on the key's 64-bit halves is `skBV`. -/
theorem skBV_halves (x : BitVec 128) :
    let hi := (x >>> 64).setWidth 64
    let lo := x.setWidth 64
    let carry := 0#64 - hi >>> 63
    ((hi <<< 1 ||| lo >>> 63) ^^^ (carry &&& 0xc200000000000000#64)) ++ (lo <<< 1 ^^^ (carry &&& 1#64)) =
      skBV x := by
  simp only [skBV]
  bv_decide

/-- The value barrier `low::ct::opaque` on a `u64` is the identity. -/
private theorem opaque_u64 (x : U64) : low.ct.opaque U64.Insts.RindLowCtOpaque x = ok x := by
  simp only [low.ct.opaque, U64.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u64]

/-- `NohwTable::new` shifts the key, as POLYVAL's `mulX_POLYVAL` does, which
is `skBV`. -/
theorem table_new_spec (h : Std.Array U8 16#usize) :
    NohwTable.new h ⦃ t => TableFor (toPoly (blockBE h.val)) t ⦄ := by
  unfold NohwTable.new
  simp only [opaque_u64]
  step*
  have hh : blockBE h.val = h1.bv := by rw [h1_post, fromBE_blockBE]
  have c0 : (0#u64).bv = 0#64 := rfl
  have c1 : (1#u64).bv = 1#64 := rfl
  have c2 : (13979173243358019584#u64).bv = 0xc200000000000000#64 := rfl
  have hb : hi2.bv ++ lo2.bv = skBV h1.bv := by
    simp only [hi2_post1, hi1_post1, i3_post1, i4_post1, i6_post1, lo2_post1, lo1_post1, i5_post1,
      i_post1, i1_post1, carry_post, hi_post, lo_post, UScalar.cast_bv_eq,
      core.num.U64.wrapping_sub_bv_eq, c0, c1, c2, UScalarTy.U64_numBits_eq]
    exact skBV_halves h1.bv
  simp only [TableFor, hb, hh, toPoly_skBV]

/-! ## GHASH -/

/-- The state as GHASH multiplies it: the high word, then the low. -/
def state (s : Std.Array U64 2#usize) : BitVec 128 := s.val[1]!.bv ++ s.val[0]!.bv

theorem halves_eq (x : BitVec 128) : (x >>> 64).setWidth 64 ++ x.setWidth 64 = x := by bv_decide

theorem xor_halves (s0 s1 : BitVec 64) (b : BitVec 128) :
    (s1 ^^^ (b >>> 64).setWidth 64) ++ (s0 ^^^ b.setWidth 64) = (s1 ++ s0) ^^^ b := by bv_decide

theorem join_halves (s0 s1 : BitVec 64) : s1.setWidth 128 <<< 64 ||| s0.setWidth 128 = s1 ++ s0 := by bv_decide

/-- The blocks from `i` on folded into the state. -/
theorem ghash_loop_spec (H : P) (hH : Small H) (t : NohwTable) (ht : TableFor H t)
    (input : Slice (Std.Array U8 16#usize)) (c : P) (i : Nat) (s : Std.Array U64 2#usize)
    (hi : i ≤ input.length)
    (hs : toPoly (state s) = ghashPoly H c ((input.val.take i).map fun b => toPoly (blockBE b.val))) :
    NohwTable.ghash_loop ⟨input, i⟩ t s ⦃ r =>
      toPoly (state r) = ghashPoly H c (input.val.map fun b => toPoly (blockBE b.val)) ⦄ := by
  unfold NohwTable.ghash_loop
  apply loop.spec_decr_nat (fun x => input.length - x.1.i)
    (fun x => x.1.slice = input ∧ x.1.i ≤ input.length ∧
      toPoly (state x.2) = ghashPoly H c ((input.val.take x.1.i).map fun b => toPoly (blockBE b.val)))
  · rintro ⟨⟨sl, j⟩, st⟩ ⟨hsl, hj, hst⟩
    simp only at hsl hj hst ⊢
    subst hsl
    unfold NohwTable.ghash_loop.body
    simp only [core.slice.iter.IteratorSliceIter.next]
    by_cases hlt : j < sl.length
    · rw [dite_eq_left (by simpa [Slice.len] using hlt)]
      simp only [bind_ok, lift]
      step*
      refine ⟨by omega, ?_, by omega⟩
      have e1 : swapped2.val[1]! = i5 ^^^ UScalar.cast .U64 i3 := by rw [swapped2_post]; simp
      have e0 : swapped2.val[0]! = i1 ^^^ UScalar.cast .U64 (core.num.U128.from_be_bytes sl[j]) := by
        rw [swapped2_post, swapped1_post]; simp; rfl
      have f1 : i5 = st.val[1]! := by rw [i5_post, swapped1_post]; simp
      have f0 : i1 = st.val[0]! := by rw [i1_post]; simp
      have h2 : state swapped2 = state st ^^^ blockBE sl[j].val := by
        rw [← from_be_blockBE, state, state, e1, e0, f1, f0, ← xor_halves]
        simp only [UScalar.bv_xor, UScalar.cast_bv_eq, i3_post1, UScalarTy.U64_numBits_eq]
        rfl
      have h3 : toPoly (state swapped3) = gf128MulRev (toPoly (state swapped2)) H := by
        rw [state, swapped3_post]
        exact mul_data _ _ H hH ht
      have ht' : (sl.val.take (j + 1)) = sl.val.take j ++ [sl[j]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simpa [Slice.length] using hlt)]
        rfl
      rw [h3, h2, toPoly_xor, hst, ht', List.map_append, ghashPoly_append, List.map_singleton, ghashPoly_cons,
        ghashPoly_nil]
    · rw [dite_eq_right (by simpa [Slice.len] using hlt)]
      rw [show j = sl.length by omega, List.take_of_length_le (by simp [Slice.length])] at hst
      simp only [bind_ok]
      step*
  · exact ⟨rfl, hi, hs⟩

/-- `NohwTable::ghash` folds the blocks into the state, each XORed in and
multiplied by the key, as GHASH does. -/
theorem ghash_spec (H : P) (hH : Small H) (t : NohwTable) (ht : TableFor H t) (xi : Std.Array U8 16#usize)
    (input : Slice (Std.Array U8 16#usize)) :
    t.ghash xi input ⦃ r =>
      toPoly (blockBE r.val) = ghashPoly H (toPoly (blockBE xi.val)) (input.val.map fun b => toPoly (blockBE b.val)) ⦄ := by
  unfold NohwTable.ghash
  simp only [lift, bind_ok, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  step*
  have h0 : toPoly (state (Std.Array.make 2#usize [UScalar.cast UScalarTy.U64 (core.num.U128.from_be_bytes xi),
      UScalar.cast UScalarTy.U64 i1] (by simp))) = toPoly (blockBE xi.val) := by
    rw [← from_be_blockBE, ← halves_eq (core.num.U128.from_be_bytes xi).bv, ← i1_post1]
    simp only [state, Std.Array.make, Std.Array.from_val, List.getElem!_eq_getElem?_getD, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD_some, UScalar.cast_bv_eq, UScalarTy.U64_numBits_eq]
  step with ghash_loop_spec H hH t ht input (toPoly (blockBE xi.val)) 0 _ (by simp) (by
    rw [h0, List.take_zero, List.map_nil, ghashPoly_nil]) as ⟨sw, hsw⟩
  step*
  rw [blockBE_to_be, ← hsw]
  have g1 : sw.val[1]! = i3 := by rw [i3_post, getElem!_pos sw.val 1 (by simp)]
  have g0 : sw.val[0]! = i6 := by rw [i6_post, getElem!_pos sw.val 0 (by simp)]
  have hj : (i5 ||| core.convert.num.FromU128U64.from i6).bv = state sw := by
    rw [state, g1, g0, ← join_halves]
    simp only [UScalar.bv_or, i5_post1, core.convert.num.FromU128U64.from_bv_eq, UScalarTy.U128_numBits_eq]
  exact congrArg toPoly hj

end rind.x86_64.integer
