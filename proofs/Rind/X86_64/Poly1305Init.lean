module
public import Rind.X86_64.Poly1305Fold
public import Rind.Loop
@[expose] public section

open rind.spec Aeneas Aeneas.Std Result rind.spec.poly1305.simd rind.spec.poly1305
namespace rind.x86_64.poly_simd
open rind.x86_64.chacha20 low.generic.poly1305_simd poly_scalar

def group (l : List U8) : rind.spec.poly1305.simd.Group :=
  fun i => BitVec.ofNat 128 (leNum (bvs ((l.drop (16*i.val)).take 16)))

theorem block_eq (l : List U8) (i : Fin 4) :
    block (group l) i = leNum (bvs ((l.drop (16*i.val)).take 16)) + 2^128 := by
  have h := leNum_lt (bvs ((l.drop (16*i.val)).take 16))
  have bound : 256 ^ (bvs ((l.drop (16*i.val)).take 16)).length ≤ 256^16 := by
    apply Nat.pow_le_pow_right (by decide)
    rw [length_bvs, List.length_take]; omega
  rw [block, group, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show _ < 2^128 from lt_of_lt_of_le h bound)]

@[step] theorem read32_spec (s : Slice U8) (h : s.length = 4) :
    read32 s ⦃ w => w.val = leNum (bvs s.val) ⦄ := by
  unfold read32
  step*
  rcases r with a | e
  · obtain ⟨ha, -⟩ := r_post
    simp only [core.result.Result.expect, bind_ok, WP.spec_ok]
    change (BitVec.fromLEBytes (List.map U8.bv a.val)).toNat = _
    rw [rind.spec.toNat_fromLEBytes, ha]
    simp [leNum, bvs, List.map_map, Function.comp_def]
  · exact absurd h r_post

/-- The overlapping 32-bit loads give consecutive radix-2²⁶ digits. -/
theorem window (l : List U8) (i : Nat) (hi : i+4 ≤ l.length) :
    leNum (bvs (List.slice i (i+4) l)) = leNum (bvs l) / 256^i % 2^32 := by
  have a := leNum_lt (bvs (l.take i))
  have b := leNum_lt (bvs ((l.drop i).take 4))
  have e : leNum (bvs l) = leNum (bvs (l.take i)) +
      256^i * (leNum (bvs ((l.drop i).take 4)) + 2^32 * leNum (bvs ((l.drop i).drop 4))) := by
    conv_lhs => rw [← List.take_append_drop i l, ← List.take_append_drop 4 (l.drop i)]
    simp only [bvs, List.map_append, leNum_append, List.length_map, List.length_take,
      List.length_drop, show min i l.length = i by omega, show min 4 (l.length - i) = 4 by omega]
    rfl
  simp only [rind.spec.length_bvs,List.length_take,List.length_drop,
    show min i l.length = i by omega, show min 4 (l.length - i) = 4 by omega] at a b
  rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt a, Nat.zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show leNum (bvs ((l.drop i).take 4)) < 2^32 from b)]
  simp [List.slice]

def initial (h : Nat) (m : rind.spec.poly1305.simd.Group) (i : Fin 4) : Lane :=
  if i = 0 then unpack (foldSum (h + block m i)) else unpack (block m i)

private theorem digit (a : Std.Array U32 4#usize) (i j : Nat) (x : U32) (hi : i < 4) :
    (a.val.set i x)[j]! = if i = j then x else a.val[j]! := by
  split
  · subst j
    exact rind.Loop.getElem!_set_self _ _ _ (by simpa using hi)
  · exact rind.Loop.getElem!_set_ne _ _ _ _ (by assumption)

set_option maxHeartbeats 600000 in
theorem init_loop (first : Std.Array U8 64#usize) (p : Rows) (h : Nat)
    (h0 : row p 0 = initial h (group first.val) 0) :
    init_4lanes_loop ⟨1#usize,4#usize⟩ first p ⦃ q => row q = initial h (group first.val) ⦄ := by
  unfold init_4lanes_loop
  apply loop.spec_decr_nat (fun x => 4 - x.1.start.val)
    (fun x => 1 ≤ x.1.start.val ∧ x.1.start.val ≤ 4 ∧ x.1.end.val = 4 ∧
      ∀ i : Fin 4, i.val < x.1.start.val → row x.2 i = initial h (group first.val) i)
  · rintro ⟨it,p⟩ ⟨hs,hu,he,hp⟩
    simp only at hs hu he hp ⊢
    unfold init_4lanes_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o,it',ho,hst,hen⟩
      subst ho
      step*
      all_goals try (simp [b_post1,i2_post,i1_post,i_post]; omega)
      refine ⟨by omega, by omega, by rw [hen]; exact he, ?_, by omega⟩
      intro j hj
      have bl : b.val.length = 16 := by change b.length = _; omega
      have e : leNum (bvs b.val) < 2^128 := by
        have l := leNum_lt (bvs b.val)
        rwa [length_bvs, bl] at l
      have top : i17.val = i14.val / 2^8 + 2^24 := by
        have hi := i14.hBounds
        rw [i17_post, UScalar.val_or, i15_post, Nat.shiftRight_eq_div_pow, i16_post,
          show 1 <<< 24 % U32.size = 1 <<< 24 by rw [U32.size_def,U32.numBits_def]; decide, Nat.or_comm,
          ← Nat.shiftLeft_add_eq_or_of_lt (by simp only [UScalarTy.U32_numBits_eq] at hi; omega),
          Nat.shiftLeft_eq]; omega
      simp only [row, index_mut_back4_post,index_mut_back3_post,index_mut_back2_post,
        index_mut_back1_post,index_mut_back_post,a9_post,a7_post,a5_post,a3_post,a1_post,
        a8_post,a6_post,a4_post,a2_post,a_post,Std.Array.set_val_eq]
      simp (disch := simp) only [rind.Loop.getElem!_set_ne,
        List.getElem_set_ne]
      have pl : p.val.length = 5 := p.property
      simp (disch := simp [pl]) only [UScalar.ofNatCore_val_eq,rind.Loop.getElem!_set_self,Std.Array.set_val_eq]
      have idx : it.start.val < 4 := by omega
      simp (disch := exact idx) only [digit]
      by_cases eq : it.start.val = j.val
      · have jn : j ≠ 0 := by intro z; subst j; simp at eq; omega
        conv_rhs => rw [initial,ite_eq_right jn,block_eq, ← eq, Nat.mul_comm 16, ← i_post]
        have sb : b.val = (first.val.drop i.val).take 16 := by
          rw [b_post,Array.val_to_slice,List.slice,show i2.val - i.val = 16 by omega]
        conv_rhs => rw [← sb]
        simp only [ite_eq_left eq]
        rw [i4_post,i7_post,i10_post,i13_post,top,mask32,mask32,mask32,mask32,
          i6_post,i9_post,i12_post,i3_post,i5_post,i8_post,i11_post,i14_post,
          s_post,s1_post,s2_post,s3_post,s4_post,
          window _ 0 (by omega), window _ 3 (by omega), window _ 6 (by omega),
          window _ 9 (by omega), window _ 12 (by omega)]
        simp only [unpack, Lane.mk.injEq,B,Nat.shiftRight_eq_div_pow]
        omega
      · conv_rhs => rw [← hp j (by omega)]
        simp only [ite_eq_right eq]
        simp (disch := simp [pl]) only [row,getElem!_pos]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o,it',ho,_⟩
      subst ho
      simp only [WP.spec_ok]
      exact funext fun i => hp i (by omega)
  · simp only
    refine ⟨by decide,by decide,rfl,?_⟩
    intro i hi
    rw [show i = 0 from Fin.ext (show i.val = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi))]
    exact h0

set_option maxHeartbeats 600000 in
theorem init_spec (h : Accum) (first : Std.Array U8 64#usize) (hh : hv h < 5*2^128) :
    init_4lanes h first ⦃ p => row p = initial (hv h) (group first.val) ⦄ := by
  unfold init_4lanes
  step*
  apply init_loop
  obtain ⟨e1,l1⟩ := ovf128 sum_lo_post
  obtain ⟨e2,l2⟩ := ovf128 lo128_post
  have hs : hv h = h_lo128.val + 2^128 * i8.val := by
    rw [← UScalar.bv_toNat, h_lo128_post1, i4_post1, halves _ _ (by rw [i1_post]; exact i.hBounds)
      (by rw [i3_post]; exact i2.hBounds), i1_post, i3_post]
    unfold hv
    rw [i_post,i2_post,i8_post,getElem!_pos _ _ (by simp),getElem!_pos _ _ (by simp),
      getElem!_pos _ _ (by simp)]
  have hm : block (group first.val) 0 = b_lo128.val + 2^128 := by
    rw [block_eq, ← UScalar.bv_toNat, b_lo128_post1, i7_post1,
      halves _ _ (by rw [i5_post]; exact b0_lo.hBounds) (by rw [i6_post]; exact b0_hi.hBounds),
      i5_post,i6_post,b0_lo_post,b0_hi_post,s_post,s1_post,Array.val_to_slice]
    have len : first.val.length = 64 := first.property
    exact congrArg (· + 2^128) (leNum_bvs_halves first.val 0 (by omega))
  have low : i13.val = sum_hi.val % 4 :=
    (congrArg BitVec.toNat i13_post1).trans (and3 _)
  have eq : foldSum (hv h + block (group first.val) 0) = lo128.val + 2^128 * hi.val ∧ hi.val ≤ 4 := by
    rw [i12_post,wmul i11_post,q_post,Nat.shiftRight_eq_div_pow,show (5#u64).val = 5 from rfl] at e2
    have top := wadd sum_hi_post
    rw [wadd i9_post,i10_post,show (1#u64).val = 1 from rfl] at top
    have bc1 : c1.toNat ≤ 1 := by cases c1 <;> decide
    have bc2 : c2.toNat ≤ 1 := by cases c2 <;> decide
    rw [Nat.mod_eq_of_lt (show i8.val + 1 < 2^64 by omega),Nat.mod_eq_of_lt (by omega)] at top
    rw [Nat.mod_eq_of_lt (show sum_hi.val / 2^2 * 5 < 2^64 by omega)] at e2
    rw [wadd hi_post,i14_post,low,Nat.mod_eq_of_lt (show sum_hi.val % 4 + c2.toNat < 2^64 by omega),
      show hv h + block (group first.val) 0 = sum_lo.val + 2^128 * sum_hi.val by omega,foldSum]
    clear * - e2 l1 bc2
    omega
  have cross : i23.val = lo.val / 2^52 + mid.val % 2^52 * 2^12 := by
    rw [← UScalar.bv_toNat,i23_post1,i21_post1,i22_post1]
    exact cross_word _ _
  have last : i33.val = mid.val / 2^40 + hi.val * 2^24 := by
    have bound : mid.val < 2^64 := mid.hBounds
    rw [i33_post,UScalar.val_or,i30_post,i32_post,i31_post,UScalar.cast_val_eq,
      UScalar.cast_val_eq,i29_post,Nat.shiftRight_eq_div_pow,U32.size_def,U32.numBits_def,
      UScalarTy.U32_numBits_eq, Nat.mod_eq_of_lt (show mid.val / 2^40 < 2^32 by omega),
      Nat.mod_eq_of_lt (show hi.val < 2^32 by omega),Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),
      Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt (by omega),Nat.shiftLeft_eq,Nat.add_comm]
  conv_rhs => rw [initial,ite_eq_left rfl,eq.1]
  simp only [row,index_mut_back4_post,index_mut_back3_post,index_mut_back2_post,
    index_mut_back1_post,index_mut_back_post,a10_post,a8_post,a6_post,a4_post,a2_post,
    Std.Array.set_val_eq]
  simp (disch := simp) only [UScalar.ofNatCore_val_eq,rind.Loop.getElem!_set_ne,rind.Loop.getElem!_set_self,Std.Array.set_val_eq]
  simp (disch := decide) only [Fin.val_zero,digit,↓reduceIte]
  simp only [i17_post,i20_post,i25_post,i28_post,mask32,i16_post,i19_post,i24_post,i27_post,
    i18_post,i26_post,last,cross,lo_post,mid_post,i15_post,UScalar.cast_val_eq,
    UScalarTy.U32_numBits_eq,UScalarTy.U64_numBits_eq,Nat.shiftRight_eq_div_pow,
    unpack,Lane.mk.injEq,B]
  clear * - l2
  omega

end rind.x86_64.poly_simd
