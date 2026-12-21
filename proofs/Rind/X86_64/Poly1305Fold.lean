module
public import Rind.X86_64.Poly1305Setup
@[expose] public section

open Aeneas Aeneas.Std Result rind.spec.poly1305.simd
namespace rind.x86_64.poly_simd
open rind.x86_64.chacha20 low.generic.poly1305_simd poly_scalar

abbrev Rows := Std.Array (Std.Array U32 4#usize) 5#usize
abbrev Accum := Std.Array U64 3#usize

def row (p : Rows) (i : Fin 4) : Lane :=
  ⟨p.val[0]!.val[i.val]!.val, p.val[1]!.val[i.val]!.val, p.val[2]!.val[i.val]!.val,
    p.val[3]!.val[i.val]!.val, p.val[4]!.val[i.val]!.val⟩

theorem ovf128 {x y z : U128} {c : Bool}
    (h : if x.val + y.val > UScalar.max UScalarTy.U128 then z.val + U128.size = x.val + y.val ∧ c = true
      else z.val = x.val + y.val ∧ c = false) :
    z.val + 2 ^ 128 * c.toNat = x.val + y.val ∧ z.val < 2 ^ 128 := by
  have := z.hBounds
  simp only [UScalar.max, UScalarTy.numBits, U128.size_def, U128.numBits_def] at h this
  split_ifs at h <;> obtain ⟨h, rfl⟩ := h <;> simp <;> omega

theorem halves (x y : U128) (hx : x.val < 2^64) (hy : y.val < 2^64) :
    (x.bv ||| (y.bv <<< 64)).toNat = x.val + 2^64 * y.val := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, UScalar.bv_toNat, UScalar.bv_toNat,
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),
    Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq]
  omega

@[step] theorem widen64 (x : U64) :
    lift (core.convert.num.FromU128U64.from x) ⦃ y => y.val = x.val ⦄ := by
  simp [lift]

@[step] theorem widen32 (x : U32) :
    lift (core.convert.num.FromU128U32.from x) ⦃ y => y.val = x.val ⦄ := by
  simp [lift]

@[step] theorem high32 (x : U32) :
    lift (core.convert.num.FromU64U32.from x) ⦃ y => y.val = x.val ⦄ := by
  simp [lift]

@[step] theorem bit (x : Bool) :
    lift (core.convert.num.FromU64Bool.from x) ⦃ y => y.val = x.toNat ⦄ := by
  cases x <;> simp [lift] <;> rfl

theorem fold_spec (h : Accum) (lo : U128) (hi : U64)
    (hh : hv h < 5*2^128) (hu : hi.val ≤ 5) :
    add_and_fold h lo hi ⦃ z => hv z = foldSum (hv h + lo.val + hi.val * 2^128) ⦄ := by
  unfold add_and_fold
  step*
  obtain ⟨e1, l1⟩ := ovf128 sum_lo_post
  obtain ⟨e2, l2⟩ := ovf128 folded_lo_post
  have hs : hv h = i.val + 2^64 * i2.val + 2^128 * i5.val := by
    unfold hv
    rw [i_post,i2_post,i5_post,getElem!_pos _ _ (by simp),getElem!_pos _ _ (by simp),
      getElem!_pos _ _ (by simp)]
  have hl : h_lo128.val = i.val + 2^64 * i2.val := by
    rw [← UScalar.bv_toNat, h_lo128_post1, i4_post1, halves _ _ (by rw [i1_post]; exact i.hBounds)
      (by rw [i3_post]; exact i2.hBounds), i1_post, i3_post]
  have hz : hv z = folded_lo.val + 2^128 * folded_hi.val := by
    have e : z.val = [i12,i14,folded_hi] := by
      rw [z_post, h2_post, h1_post]
      have hlen : h.val.length = 3 := h.property
      simp [Std.Array.set_val_eq, List.set_eq_take_cons_drop, hlen]
    simp [hv, e, i12_post, i14_post, UScalar.cast_val_eq, i13_post, Nat.shiftRight_eq_div_pow]
    omega
  have e3 : i10.val = sum_hi.val % 4 := (congrArg BitVec.toNat i10_post1).trans (rind.spec.poly1305.and3 _)
  rw [i9_post, wmul i8_post, q_post, Nat.shiftRight_eq_div_pow, show (5#u64).val = 5 from rfl] at e2
  rw [hs] at hh
  rw [hz, hs, wadd folded_hi_post, i11_post, e3, foldSum]
  have top := wadd sum_hi_post
  rw [wadd i6_post, i7_post] at top
  have b1 := i.hBounds
  have b2 := i2.hBounds
  have b3 := lo.hBounds
  have bc1 : c1.toNat ≤ 1 := by cases c1 <;> decide
  have bc2 : c2.toNat ≤ 1 := by cases c2 <;> decide
  simp only [UScalarTy.U64_numBits_eq, UScalarTy.U128_numBits_eq] at b1 b2 b3
  rw [Nat.mod_eq_of_lt (show i5.val + hi.val < 2^64 by omega), Nat.mod_eq_of_lt (by omega)] at top
  rw [Nat.mod_eq_of_lt (show sum_hi.val / 2^2 * 5 < 2^64 by omega)] at e2
  rw [Nat.mod_eq_of_lt (show sum_hi.val % 4 + c2.toNat < 2^64 by omega)]
  have full : i.val + 2^64 * i2.val + 2^128 * i5.val + lo.val + hi.val * 2^128 =
      sum_lo.val + 2^128 * sum_hi.val := by omega
  rw [full]
  clear * - e2 l1
  omega

theorem join_spec (p : Rows) (j : Usize) (hj : j.val < 4) (hb : (row p ⟨j.val,hj⟩).bounded) :
    lane_to_u128_hi p j ⦃ lo hi => lo.val + hi.val * 2^128 = (row p ⟨j.val,hj⟩).value ∧ hi.val ≤ 5 ⦄ := by
  unfold lane_to_u128_hi
  step*
  have hr : row p ⟨j.val,hj⟩ = ⟨p0.val,p1.val,p2.val,p3.val,p4.val⟩ := by
    simp only [row, p0_post,p1_post,p2_post,p3_post,p4_post,i_post,i1_post,i2_post,i3_post,i4_post,
      a_post,a1_post,a2_post,a3_post,a4_post]
    simp (disch := simp [hj]) only [getElem!_pos]
  rw [hr] at hb ⊢
  obtain ⟨he,hu⟩ := ovf128 lo128_post
  have m : i5.val = p4.val % 2^24 := by
    rw [i5_post, UScalar.val_and, show (16777215#u64).val = 2^24-1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  rw [wadd hi_post, i12_post, p4_hi_post, Nat.shiftRight_eq_div_pow]
  simp only [s0123_post, i9_post, i7_post, core.num.U128.wrapping_add_val_eq,
    UScalar.size_UScalarTyU128, U128.size_def, U128.numBits_def, UScalarTy.U128_numBits_eq, i6_post, i8_post, i10_post,
    i11_post,p4_lo_post,m,Nat.shiftLeft_eq] at he
  clear * - he hu hb
  simp only [Lane.bounded, Lane.value, B] at *
  omega

/-- The first n iterations of the scalar Horner loop in message order. -/
def partialHorner (p : Rows) (r n : Nat) : Nat :=
  (List.range n).foldl (fun a i => (a + (row p (Fin.ofNat 4 i)).value) * r) 0

theorem horner_spec (p : Rows) (r : Std.Array U64 2#usize)
    (hb : ∀ i, (row p i).bounded) (hr : Clamped r) :
    State.add_bytes_simd_loop0 ⟨0#usize,4#usize⟩ r p (Std.Array.repeat 3#usize 0#u64)
      ⦃ h => hv h < 5 * 2^128 ∧ hv h % P = eval (wv r) (Lane.value ∘ row p) % P ⦄ := by
  have hr' : wv r < 2^124 := by unfold wv; have := hr.1; have := hr.2; omega
  unfold State.add_bytes_simd_loop0
  apply loop.spec_decr_nat (fun x => 4 - x.1.start.val)
    (fun x => x.1.start.val ≤ 4 ∧ x.1.end.val = 4 ∧ hv x.2 < 5 * 2^128 ∧
      hv x.2 % P = partialHorner p (wv r) x.1.start.val % P)
  · rintro ⟨it,h⟩ ⟨hs,he,hh,hv'⟩
    simp only at hs he hh hv' ⊢
    unfold State.add_bytes_simd_loop0.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o,it',ho,hst,hen⟩
      subst ho
      have hj : it.start.val < 4 := by omega
      apply WP.spec_bind (join_spec p _ hj (hb _))
      rintro ⟨lo,hi⟩ ⟨hvx,hhi⟩
      simp only [uncurry_apply_pair]
      apply WP.spec_bind (fold_spec h lo hi hh hhi)
      intro folded hf
      have hlt' : hv folded < 7*2^128 := by
        rw [hf]
        have := horner_input hh lo.hBounds hhi
        omega
      apply WP.spec_bind (mul_spec folded r hlt' hr.1 hr.2)
      intro out hout
      simp only [WP.spec_ok]
      refine ⟨by omega, by rw [hen]; exact he, by rw [hout]; exact rind.spec.poly1305.reduce_lt hlt' hr', ?_, by omega⟩
      have hn : Fin.ofNat 4 it.start.val = ⟨it.start.val,hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
      rw [hout, show P = rind.spec.poly1305.p from rfl, rind.spec.poly1305.reduce_mod,
        ← show P = rind.spec.poly1305.p from rfl, hst, partialHorner, List.range_succ,
        List.foldl_append, List.foldl_cons, List.foldl_nil, hn, hf, Nat.add_assoc, hvx,
        Nat.mul_mod, foldSum_mod, Nat.add_mod, hv']
      rw [← Nat.add_mod, ← Nat.mul_mod]
      rfl
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o,it',ho,_⟩
      subst ho
      simp only [WP.spec_ok]
      rw [show it.start.val = 4 by omega] at hv'
      refine ⟨hh, hv'.trans ?_⟩
      have e : partialHorner p (wv r) 4 =
          horner (wv r) (0 + (row p 0).value) (row p 1).value (row p 2).value (row p 3).value := by rfl
      rw [e, Nat.zero_add]
      rfl
  · simp [hv,Std.Array.repeat_val,partialHorner]

end rind.x86_64.poly_simd
