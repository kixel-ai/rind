module
public import Rind.X86_64.Funs
public import Rind.X86_64.Ed25519Avx2Points
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd rind.spec rind.spec.Avx2 rind.edwards

/-!
# The AVX2 multiplication's translated field operations

`low::x86_64::edwards25519_msm_avx2`'s `Fe4` holds four field elements in
five vectors. Its `add`, `blend`, and `shuffle` loop over the five, applying
one intrinsic to each; these prove each returns the five vectors that
intrinsic gives, as `Rind.X86_64.Ed25519Avx2Vec` models it. Then each
translated operation proven so far returns, as `vecs`, its model in
`Rind.X86_64.Ed25519Avx2Field` or `Rind.X86_64.Ed25519Avx2Points`: `add`,
`blend`, `shuffle`, `negate_lazy`, `diff_sum`, `reduce`, and `neg`, and
`Cached::neg`. The others, `unpack`, `reduce64`, `mul`, `square_and_negate_d`,
and `mul_small`, and with them `Extended::double` and `add` and
`Cached::from`, remain: `quest/m4/verified/ed25519-avx2-verify.md` lists
them.
-/

namespace rind.x86_64

namespace Avx2Lanes

open low.x86_64.edwards25519_msm_avx2 Avx2Vec

/-- A loop over vectors `start` to 4 of `out` that replaces each with `f` of
it and the same vector of `other`. -/
def mapped (f : BitVec 256 → BitVec 256 → BitVec 256) (out other : Std.Array (BitVec 256) 5#usize)
    (lo hi j : Nat) : BitVec 256 :=
  if lo ≤ j ∧ j < hi then f out.val[j]! other.val[j]! else out.val[j]!

theorem mapped_succ (f : BitVec 256 → BitVec 256 → BitVec 256) (out other : Std.Array (BitVec 256) 5#usize)
    (cur : Std.Array (BitVec 256) 5#usize) (lo k : Nat) (hlo : lo ≤ k) (hk : k < 5)
    (h : ∀ j < 5, cur.val[j]! = mapped f out other lo k j) :
    ∀ j < 5, (cur.val.set k (f cur.val[k]! other.val[k]!))[j]! = mapped f out other lo (k + 1) j := by
  intro j hj
  have hlen : cur.val.length = 5 := cur.property
  have hset : (cur.val.set k (f cur.val[k]! other.val[k]!))[j]! =
      if k = j then f cur.val[k]! other.val[k]! else cur.val[j]! := by
    simp only [getElem!_def, List.getElem?_set, hlen]
    split_ifs <;> simp_all
  rw [hset]
  by_cases hjk : k = j
  · subst hjk
    simp only [↓reduceIte]
    rw [h k hk]
    simp [mapped, hlo]
  · simp only [hjk, ↓reduceIte]
    rw [h j hj]
    simp only [mapped]
    congr 1
    apply propext
    omega

/-- `_mm256_add_epi32`'s lanes. -/

theorem add_loop_spec (it : core.ops.range.Range Usize) (other out : Std.Array (BitVec 256) 5#usize)
    (hle : it.start.val ≤ 5) (hend : it.end.val = 5) :
    Fe4.add_loop it other out ⦃ r => ∀ j < 5, r.val[j]! = mapped add32 out other it.start.val 5 j ⦄ := by
  unfold Fe4.add_loop
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x => it.start.val ≤ x.1.start.val ∧ x.1.start.val ≤ 5 ∧ x.1.end.val = 5 ∧ x.2.1 = other ∧
      ∀ j < 5, x.2.2.val[j]! = mapped add32 out other it.start.val x.1.start.val j)
  · rintro ⟨it1, other1, out1⟩ ⟨h0, h1, h2, h3, h4⟩
    simp only at h0 h1 h2 h3 h4 ⊢
    subst h3
    unfold Fe4.add_loop.body
    by_cases hlt : it1.start.val < it1.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      simp only [core.core_arch.x86.avx2._mm256_add_epi32]
      step*
      have hk : it1.start.val < 5 := by omega
      refine ⟨by omega, by omega, by rw [hen]; exact h2, ?_, by rw [hen]; omega⟩
      rw [hst, a_post, mi_post, mi1_post]
      intro j hj
      rw [← mapped_succ add32 out other1 out1 it.start.val it1.start.val h0 hk h4 j hj]
      have hl1 : out1.val.length = 5 := out1.property
      have hl2 : other1.val.length = 5 := other1.property
      simp only [Std.Array.set_val_eq, add32, ← getElem!_pos out1.val it1.start.val (by omega),
        ← getElem!_pos other1.val it1.start.val (by omega)]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      simp only [WP.spec_ok]
      intro j hj
      rw [h4 j hj, show it1.start.val = 5 by omega]
  · exact ⟨le_refl _, hle, hend, rfl, fun j hj => by simp [mapped]⟩

/-- `_mm256_blend_epi32::<LANES>`'s lanes. -/
theorem blend_loop_spec (LANES : Std.I32) (it : core.ops.range.Range Usize) (other out : Std.Array (BitVec 256) 5#usize)
    (hle : it.start.val ≤ 5) (hend : it.end.val = 5) :
    Fe4.blend_loop LANES it other out ⦃ r => ∀ j < 5, r.val[j]! = mapped (blend32 LANES) out other it.start.val 5 j ⦄ := by
  unfold Fe4.blend_loop
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x => it.start.val ≤ x.1.start.val ∧ x.1.start.val ≤ 5 ∧ x.1.end.val = 5 ∧ x.2.1 = other ∧
      ∀ j < 5, x.2.2.val[j]! = mapped (blend32 LANES) out other it.start.val x.1.start.val j)
  · rintro ⟨it1, other1, out1⟩ ⟨h0, h1, h2, h3, h4⟩
    simp only at h0 h1 h2 h3 h4 ⊢
    subst h3
    unfold Fe4.blend_loop.body
    by_cases hlt : it1.start.val < it1.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      simp only [core.core_arch.x86.avx2._mm256_blend_epi32]
      step*
      have hk : it1.start.val < 5 := by omega
      refine ⟨by omega, by omega, by rw [hen]; exact h2, ?_, by rw [hen]; omega⟩
      rw [hst, a_post, mi_post, mi1_post]
      intro j hj
      rw [← mapped_succ (blend32 LANES) out other1 out1 it.start.val it1.start.val h0 hk h4 j hj]
      have hl1 : out1.val.length = 5 := out1.property
      have hl2 : other1.val.length = 5 := other1.property
      simp only [Std.Array.set_val_eq, blend32, ← getElem!_pos out1.val it1.start.val (by omega),
        ← getElem!_pos other1.val it1.start.val (by omega)]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      simp only [WP.spec_ok]
      intro j hj
      rw [h4 j hj, show it1.start.val = 5 by omega]
  · exact ⟨le_refl _, hle, hend, rfl, fun j hj => by simp [mapped]⟩

/-- `_mm256_permutevar8x32_epi32`'s lanes, by `c`. -/
theorem shuffle_loop_spec (c : BitVec 256) (it : core.ops.range.Range Usize) (out : Std.Array (BitVec 256) 5#usize)
    (hle : it.start.val ≤ 5) (hend : it.end.val = 5) :
    Fe4.shuffle_loop it c out ⦃ r => ∀ j < 5, r.val[j]! = mapped (fun x _ => perm32 x c) out out it.start.val 5 j ⦄ := by
  unfold Fe4.shuffle_loop
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x => it.start.val ≤ x.1.start.val ∧ x.1.start.val ≤ 5 ∧ x.1.end.val = 5 ∧
      ∀ j < 5, x.2.val[j]! = mapped (fun x _ => perm32 x c) out out it.start.val x.1.start.val j)
  · rintro ⟨it1, out1⟩ ⟨h0, h1, h2, h4⟩
    simp only at h0 h1 h2 h4 ⊢
    unfold Fe4.shuffle_loop.body
    by_cases hlt : it1.start.val < it1.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      simp only [core.core_arch.x86.avx2._mm256_permutevar8x32_epi32]
      step*
      have hk : it1.start.val < 5 := by omega
      refine ⟨by omega, by omega, by rw [hen]; exact h2, ?_, by rw [hen]; omega⟩
      rw [hst, a_post, mi_post]
      intro j hj
      rw [← mapped_succ (fun x _ => perm32 x c) out out out1 it.start.val it1.start.val h0 hk h4 j hj]
      have hl1 : out1.val.length = 5 := out1.property
      simp only [Std.Array.set_val_eq, perm32, ← getElem!_pos out1.val it1.start.val (by omega)]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      simp only [WP.spec_ok]
      intro j hj
      rw [h4 j hj, show it1.start.val = 5 by omega]
  · exact ⟨le_refl _, hle, hend, fun j hj => by simp [mapped]⟩

/-! ## The operations -/

@[step]
theorem add_spec (x y : Fe4) :
    Fe4.add x y ⦃ r => ∀ j < 5, r.val[j]! = add32 x.val[j]! y.val[j]! ⦄ := by
  unfold Fe4.add
  have h := add_loop_spec ⟨0#usize, 5#usize⟩ y x (by simp) (by simp)
  simp only [Std.bind_pure]
  apply WP.spec_mono h
  intro r hr j hj
  rw [hr j hj]
  simp [mapped, hj]

@[step]
theorem blend_spec (LANES : Std.I32) (x y : Fe4) :
    Fe4.blend LANES x y ⦃ r => ∀ j < 5, r.val[j]! = blend32 LANES x.val[j]! y.val[j]! ⦄ := by
  unfold Fe4.blend
  have h := blend_loop_spec LANES ⟨0#usize, 5#usize⟩ y x (by simp) (by simp)
  simp only [Std.bind_pure]
  apply WP.spec_mono h
  intro r hr j hj
  rw [hr j hj]
  simp [mapped, hj]

end Avx2Lanes

/-! ## The operations as models -/

namespace Avx2Lanes

open low.x86_64.edwards25519_msm_avx2 Avx2Vec Avx2Field Avx2Points

/-- An `Fe4`'s vectors. -/
def vecs (x : Fe4) : Vecs := fun j => x.val[j]!

theorem vecs_ge (x : Fe4) {j : Nat} (hj : 5 ≤ j) : vecs x j = 0 := by
  have hl : x.val.length = 5 := x.property
  simp only [vecs, getElem!_def, List.getElem?_eq_none (by omega : x.val.length ≤ j)]
  rfl

theorem vecs_eq_trunc {x : Fe4} {v : Vecs} (h : ∀ j < 5, x.val[j]! = v j) : vecs x = trunc v := by
  funext j
  simp only [trunc]
  split_ifs with hj
  · exact h j hj
  · exact vecs_ge x (by omega)

theorem add_vecs (x y : Fe4) : Fe4.add x y ⦃ r => vecs r = trunc (addF (vecs x) (vecs y)) ⦄ :=
  WP.spec_mono (add_spec x y) fun _ hr => vecs_eq_trunc hr

theorem blend_vecs (LANES : Std.I32) (x y : Fe4) :
    Fe4.blend LANES x y ⦃ r => vecs r = trunc (blendF LANES (vecs x) (vecs y)) ⦄ :=
  WP.spec_mono (blend_spec LANES x y) fun _ hr => vecs_eq_trunc hr

theorem shuffle_vecs (x : Fe4) (c : Std.Array Std.I32 8#usize) :
    Fe4.shuffle x c ⦃ r => vecs r = trunc (shuffleF (setr c.val[0]! c.val[1]! c.val[2]! c.val[3]! c.val[4]!
      c.val[5]! c.val[6]! c.val[7]!) (vecs x)) ⦄ := by
  have hl : c.val.length = 8 := c.property
  unfold Fe4.shuffle
  simp only [setr_eq]
  step*
  simp only [Std.bind_pure]
  apply WP.spec_mono (shuffle_loop_spec _ ⟨0#usize, 5#usize⟩ x (by simp) (by simp))
  intro r hr
  apply vecs_eq_trunc
  intro j hj
  rw [hr j hj]
  subst i_post i1_post i2_post i3_post i4_post i5_post i6_post i7_post
  simp [mapped, hj, shuffleF, vecs, getElem!_pos, hl]

/-- `2p`'s and `16p`'s limbs. -/
theorem P_TIMES_2_LO_eq : P_TIMES_2_LO = ok (pTimes 2 0) := by
  unfold P_TIMES_2_LO
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft]
  simp +decide only [v, ↓reduceIte, Std.bind_ok, Result.ok.injEq]

theorem P_TIMES_2_HI_eq : P_TIMES_2_HI = ok (pTimes 2 1) := by
  unfold P_TIMES_2_HI
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft]
  simp +decide only [v, ↓reduceIte, Std.bind_ok, Result.ok.injEq]

theorem P_TIMES_16_LO_eq : P_TIMES_16_LO = ok (pTimes 16 0) := by
  unfold P_TIMES_16_LO
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft]
  simp +decide only [v, ↓reduceIte, Std.bind_ok, Result.ok.injEq]

theorem P_TIMES_16_HI_eq : P_TIMES_16_HI = ok (pTimes 16 1) := by
  unfold P_TIMES_16_HI
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft]
  simp +decide only [v, ↓reduceIte, Std.bind_ok, Result.ok.injEq]

/-- Vectors 1 to 4 hold the same limbs of `cp`. -/
theorem pTimes_hi (c : Nat) {j : Nat} (h1 : 1 ≤ j) : pTimes c j = pTimes c 1 := by
  simp only [pTimes]
  congr 1
  funext ln
  congr 2
  simp only [pLimb, limbWidth]
  split_ifs <;> first | omega | (congr 2; omega)

theorem negate_lazy_vecs (x : Fe4) : Fe4.negate_lazy x ⦃ r => vecs r = trunc (negLazyF (vecs x)) ⦄ := by
  have hl : x.val.length = 5 := x.property
  unfold Fe4.negate_lazy
  simp only [P_TIMES_2_LO_eq, P_TIMES_2_HI_eq, sub_epi32_eq]
  step*
  apply vecs_eq_trunc
  intro j hj
  subst_vars
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
    simp [negLazyF, vecs, getElem!_pos, hl, pTimes_hi]

/-- `Fe4::shuffle` by a control whose vector is `ctl l`. -/
theorem shuffle_ctl (x : Fe4) (c : Std.Array Std.I32 8#usize) (l : List Nat)
    (h : setr c.val[0]! c.val[1]! c.val[2]! c.val[3]! c.val[4]! c.val[5]! c.val[6]! c.val[7]! = ctl l) :
    Fe4.shuffle x c ⦃ r => vecs r = trunc (shuffleF (ctl l) (vecs x)) ⦄ :=
  WP.spec_mono (shuffle_vecs x c) fun _ hr => by rw [hr, h]

theorem shuffle_BADC (x : Fe4) :
    Fe4.shuffle x low.x86_64.edwards25519_msm_avx2.BADC ⦃ r => vecs r = trunc (shuffleF (ctl Avx2Points.BADC) (vecs x)) ⦄ :=
  shuffle_ctl x _ _ (by unfold low.x86_64.edwards25519_msm_avx2.BADC; decide +kernel)

theorem shuffle_BACD (x : Fe4) :
    Fe4.shuffle x low.x86_64.edwards25519_msm_avx2.BACD ⦃ r => vecs r = trunc (shuffleF (ctl Avx2Points.BACD) (vecs x)) ⦄ :=
  shuffle_ctl x _ _ (by unfold low.x86_64.edwards25519_msm_avx2.BACD; decide +kernel)

theorem diff_sum_vecs (x : Fe4) : Fe4.diff_sum x ⦃ r => vecs r = diffSumF (vecs x) ⦄ := by
  unfold Fe4.diff_sum
  apply WP.spec_bind (shuffle_BADC x); intro t1 h1
  apply WP.spec_bind (negate_lazy_vecs x); intro f hf
  apply WP.spec_bind (blend_vecs 85#i32 x f); intro t2 h2
  apply WP.spec_mono (add_vecs t1 t2); intro r hr
  rw [hr, h1, h2, hf]
  rfl

theorem cached_neg_vecs (x : Cached) : Cached.neg x ⦃ r => vecs r = cnegF (vecs x) ⦄ := by
  unfold Cached.neg
  apply WP.spec_bind (shuffle_BACD x); intro s hs
  apply WP.spec_bind (negate_lazy_vecs s); intro f hf
  simp only [Std.bind_pure]
  apply WP.spec_mono (blend_vecs 160#i32 s f); intro r hr
  show vecs r = cnegF (vecs x)
  rw [hr, hf, hs]
  rfl

/-- An `Fe4`'s five vectors. -/
theorem fe4_val (x : Fe4) : ∃ a0 a1 a2 a3 a4, x.val = [a0, a1, a2, a3, a4] := by
  have h := x.property
  generalize x.val = l at h ⊢
  match l, h with
  | [a0, a1, a2, a3, a4], _ => exact ⟨a0, a1, a2, a3, a4, rfl⟩

theorem reduce_vecs (x : Fe4) : Fe4.reduce x ⦃ r => vecs r = trunc (reduceF (vecs x)) ⦄ := by
  unfold Fe4.reduce Fe4.reduce.closure.Insts.CoreOpsFunctionFnTuple__m256i__m256i.call
    Fe4.reduce.closure_1.Insts.CoreOpsFunctionFnPair__m256i__m256i__m256i.call
  simp only [setr_eq, srlv_epi32_eq, shuffle_epi32_eq, blend_epi32_eq, and_si256_eq, setzero_eq, add_epi32_eq,
    set1_epi64x_eq, mul_epu32_eq]
  step*
  have hi : i.val = 2 ^ 26 := by rw [i_post]; norm_num [I32.size, I32.numBits, Int.bmod, Int.shiftLeft_eq]
  have hi3 : i3.val = 2 ^ 25 := by rw [i3_post]; norm_num [I32.size, I32.numBits, Int.bmod, Int.shiftLeft_eq]
  have e26 : ∀ k : I32, k.val = i.val - 1 → k = 67108863#i32 := fun k hk =>
    IScalar.eq_of_val_eq (by rw [hk, hi]; decide)
  have e25 : ∀ k : I32, k.val = i3.val - 1 → k = 33554431#i32 := fun k hk =>
    IScalar.eq_of_val_eq (by rw [hk, hi3]; decide)
  have hm : setr 67108863#i32 67108863#i32 33554431#i32 33554431#i32 67108863#i32 67108863#i32 33554431#i32
      33554431#i32 = masks := by decide +kernel
  have hw : setr 26#i32 26#i32 25#i32 25#i32 26#i32 26#i32 25#i32 25#i32 = widths := by decide +kernel
  rw [e26 i1 i1_post, e26 i2 i2_post, e25 i4 i4_post, e25 i5 i5_post, e26 i6 i6_post, e26 i7 i7_post,
    e25 i8 i8_post, e25 i9 i9_post, hm, hw] at v_post v1_post v2_post v3_post v4_post
  rw [hw] at v5_post
  obtain ⟨a0, a1, a2, a3, a4, hx⟩ := fe4_val x
  simp [hx] at mi_post
  subst mi_post
  simp [v_post, hx] at mi5_post
  subst mi5_post
  simp [v1_post, v_post, hx] at mi9_post
  subst mi9_post
  simp [v2_post, v1_post, v_post, hx] at mi13_post
  subst mi13_post
  simp [v3_post, v2_post, v1_post, v_post, hx] at mi17_post
  subst mi17_post
  simp [v4_post, v3_post, v2_post, v1_post, v_post, hx] at mi22_post
  subst mi22_post
  apply vecs_eq_trunc
  intro j hj
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
    simp [v5_post, v4_post, v3_post, v2_post, v1_post, v_post, hx, vecs, reduceF]

theorem neg_vecs (x : Fe4) : Fe4.neg x ⦃ r => vecs r = negF (vecs x) ⦄ := by
  have hl : x.val.length = 5 := x.property
  unfold Fe4.neg
  simp only [P_TIMES_16_LO_eq, P_TIMES_16_HI_eq, sub_epi32_eq]
  step*
  apply WP.spec_mono (reduce_vecs _)
  intro r hr
  rw [hr, negF]
  congr 2
  apply vecs_eq_trunc
  intro j hj
  subst_vars
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl <;>
    simp [vecs, getElem!_pos, hl, pTimes_hi]

end Avx2Lanes
