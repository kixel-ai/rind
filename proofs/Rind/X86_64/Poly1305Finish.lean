module
public import Rind.X86_64.Poly1305Update
public import Rind.Armv7.HaclPoly1305Buffer
@[expose] public section

/-! The scalar one-shot proof always finishes on a block boundary. Unbounded
also permits a short final block. Its one byte immediately follows the data,
so this last multiplication has no extra bit at position 128. -/

open rind.spec Aeneas Aeneas.Std Result
namespace rind.x86_64.poly_simd
open rind.x86_64.chacha20 poly_scalar
open low.generic.poly1305 (Poly1305)
open rind.armv7.hacl (accumulate accumulate_block mac_after_blocks)
open rind.spec.poly1305 (leNum)

theorem aligned (r : Nat) (pre : List (BitVec 8)) (hl : pre.length % 16 = 0) :
    accumulate r 0 pre = poly1305.padBlocks r 0 pre := by
  have h := poly1305.fold_padBlocks r pre (pre.length/16) (by omega) (pre.length/16) le_rfl
  rw [List.take_of_length_le (by omega)] at h
  unfold accumulate rind.armv7.hacl.blocks
  rw [List.foldl_map,show (pre.length + 15)/16 = pre.length/16 by omega]
  exact h

theorem padded (l : List U8) (hl : l.length < 16) :
    leNum (bvs (((List.replicate 16 0#u8).setSlice! 0 l).set l.length 1#u8)) =
      leNum (bvs l) + 2^(8*(bvs l).length) := by
  rw [setSlice!_zero _ _ (by simp; omega), List.drop_replicate,
    List.set_append_right _ _ (le_refl _), Nat.sub_self,
    show 16 - l.length = (15 - l.length) + 1 by omega, List.replicate_succ, List.set_cons_zero]
  have bytes : bvs (l ++ 1#u8 :: List.replicate (15 - l.length) 0#u8) =
      bvs l ++ [1] ++ List.replicate (15 - l.length) 0 := by simp [bvs]
  have hz (n : Nat) : leNum (List.replicate n 0) = 0 := by
    simp [leNum,Nat.ofDigits_replicate_zero]
  rw [bytes,poly1305.leNum_append,hz,Nat.mul_zero,Nat.add_zero,vg.leNum_append_one]

theorem last_spec (p : Poly1305) (tail : Slice U8) (hp : 0 < tail.length) (hl : tail.length < 16)
    (hr : Clamped p.r) (hh : hv p.h < 5*2^128) :
    p.process_last_block tail ⦃ q => q.s = p.s ∧ hv q.h < 5*2^128 ∧
      hv q.h % poly1305.p = accumulate (wv p.r) (hv p.h % poly1305.p) (bvs tail.val) ⦄ := by
  unfold Poly1305.process_last_block
  step*
  have bl : bytes2.val.length = 16 := bytes2.property
  have enc : leNum (bvs bytes2.val) = leNum (bvs tail.val) + 2^(8*(bvs tail.val).length) := by
    rw [bytes2_post,Std.Array.set_val_eq,s_post2,s1_post,Std.Array.repeat_val,Slice.len_val]
    exact padded _ hl
  have load : hv (Std.Array.make 3#usize [i2,i3,0#u64]) = leNum (bvs bytes2.val) := by
    have e := leNum_bvs_halves bytes2.val 0 (by omega)
    rw [List.drop_zero,List.take_of_length_le (by omega)] at e
    rw [e]
    simp [hv,Std.Array.make,i2_post,i3_post,s2_post,s3_post,Array.val_to_slice]
  have bound : leNum (bvs bytes2.val) < 2^128 := by
    have h := poly1305.leNum_lt (bvs bytes2.val)
    rwa [length_bvs,bl] at h
  unfold Poly1305.process_block
  apply WP.spec_bind (poly_scalar.add_spec _ _ (by rw [load]; omega))
  intro x hx
  rw [load] at hx
  have lt : hv x < 7*2^128 := by omega
  apply WP.spec_bind (mul_spec x _ lt hr.1 hr.2)
  intro out hout
  apply (WP.spec_ok _).2
  have rlt : wv p.r < 2^124 := by unfold wv; have := hr.1; have := hr.2; omega
  refine ⟨rfl,show hv out < _ by rw [hout]; exact poly1305.reduce_lt lt rlt,?_⟩
  change hv out % _ = _
  rw [hout,poly1305.reduce_mod,hx,enc,← Nat.add_assoc,
    accumulate_block _ _ _ (List.ne_nil_of_length_pos (by rw [length_bvs]; exact hp))
      (by rw [length_bvs]; exact hl.le)]
  have he : hv p.h ≡ hv p.h % poly1305.p [MOD poly1305.p] := (Nat.mod_mod _ _).symm
  exact ((he.add_right _).add_right _).mul_right _

/-- The reduction and pad addition at the end of finish, with an empty buffer. -/
theorem emit (p : Poly1305) (hu : p.bw.used.val = 0) (hlt : hv p.h < 5*2^128) :
    p.finish ⦃ t => bvs t.val = (BitVec.ofNat 128 (hv p.h % poly1305.p + wv p.s)).toLEBytes ⦄ := by
  unfold Poly1305.finish low.generic.blockwise.Blockwise.Insts.CoreCloneClone.clone
    low.generic.blockwise.Blockwise.peek_remaining
  have hn : ¬ p.bw.used > 0#usize := by scalar_tac
  simp only [hn, ↓reduceIte, bind_ok]
  step*
  have ha3 : (↑a3 : List U8).length = 8 := a3.property
  have ha4 : (↑a4 : List U8).length = 8 := a4.property
  have ht : (↑(index_mut_back1 s5) : List U8) = ↑a3 ++ ↑a4 := by
    rw [s3_post2, s_post2, s5_post, s4_post, s2_post, s1_post]
    simp [List.setSlice!, Std.Array.repeat_val, Array.val_to_slice, ha3, ha4]
    rw [List.take_of_length_le (le_of_eq ha3), List.take_of_length_le (le_of_eq ha4)]
  have hb3 : bvs a3.val = i6.bv.toLEBytes := by rw [a3_post]; simp [bvs, List.map_map, Function.comp_def]
  have hb4 : bvs a4.val = i7.bv.toLEBytes := by rw [a4_post]; simp [bvs, List.map_map, Function.comp_def]
  have hnum (x : U64) : leNum x.bv.toLEBytes = x.val := by
    show Nat.ofDigits 256 (x.bv.toLEBytes.map BitVec.toNat) = _
    rw [rind.spec.ofDigits_toLEBytes, UScalar.bv_toNat]
  apply rind.spec.poly1305.leNum_inj
  · rw [ht, bvs, List.map_append, List.length_append, List.length_map, List.length_map, ha3, ha4]
    simp
  have hl8 (x : U64) : x.bv.toLEBytes.length = 8 := by simp
  rw [ht, bvs, List.map_append, ← bvs, ← bvs, hb3, hb4,
    rind.spec.poly1305.leNum_append, hnum, hnum, hl8,
    show ∀ v : BitVec 128, leNum v.toLEBytes = v.toNat from fun v => rind.spec.ofDigits_toLEBytes v,
    BitVec.toNat_ofNat]
  have hal : (↑a : List U64).length = 3 := a.property
  have hsl : (↑p.s : List U64).length = 2 := p.s.property
  have e6 : i6 = h0 := by rw [i6_post, a2_post, a1_post]; simp [Std.Array.set_val_eq]
  have e7 : i7 = i5 := by rw [i7_post, a2_post]; simp [Std.Array.set_val_eq]
  have e2 : i2 = (↑a : List U64)[1]! := by
    rw [i2_post, a1_post]; simp [Std.Array.set_val_eq]
  have e0 : i = (↑a : List U64)[0]! := by rw [i_post]; exact (getElem!_pos _ _ _).symm
  have e1 : i1 = (↑p.s : List U64)[0]! := by rw [i1_post]; exact (getElem!_pos _ _ _).symm
  have e3 : i3 = (↑p.s : List U64)[1]! := by rw [i3_post]; exact (getElem!_pos _ _ _).symm
  have v5 : i5.val = (i2.val + i3.val + carry.val) % 2 ^ 64 := by
    rw [← UScalar.bv_toNat]
    simp only [i5_post, i4_post, core.num.U64.wrapping_add_bv_eq, BitVec.toNat_add, UScalar.bv_toNat,
      UScalarTy.U64_numBits_eq]
    omega
  unfold wv
  rw [e6, e7, v5, ← e1, ← e3]
  rw [← e0, ← e2] at a_post
  have b0 := h0.hBounds
  have b1 := i.hBounds
  have b2 := i2.hBounds
  have b3 := i1.hBounds
  simp only [UScalarTy.U64_numBits_eq] at b0 b1 b2 b3
  generalize hv p.h % poly1305.p = X at a_post ⊢
  norm_num
  omega

theorem finish_spec (p : Poly1305) (key msg : List (BitVec 8)) (hs : Streaming key msg p) :
    p.finish ⦃ t => bvs t.val = poly1305.mac key msg ⦄ := by
  by_cases whole : msg.length % 16 = 0
  · exact poly_scalar.finish_spec _ _ _ hs whole
  obtain ⟨hr,hrk,hsk,pre,hpl,⟨hlt,hmod⟩,hu,rfl⟩ := hs
  have hpos : 0 < p.bw.used.val := by
    by_contra! h
    simp [pending,show p.bw.used.val = 0 by omega,bvs,hpl] at whole
  have positive : p.bw.used > 0#usize := by scalar_tac
  unfold Poly1305.finish low.generic.blockwise.Blockwise.Insts.CoreCloneClone.clone
    low.generic.blockwise.Blockwise.peek_remaining
  simp only [bind_ok,positive,↓reduceIte,Std.bind_assoc]
  step as ⟨s,s_post,s_post1⟩
  have ls : s.length = p.bw.used.val := s_post1
  have eq : s.val = pending p.bw := by simp [s_post,pending,List.slice,Std.Array.to_slice]
  apply WP.spec_bind (last_spec _ s (by omega) (by omega) hr hlt)
  rintro q ⟨hqs,hq,hfinal⟩
  have tag := emit {q with bw := {q.bw with used := 0#usize}} rfl hq
  unfold Poly1305.finish low.generic.blockwise.Blockwise.Insts.CoreCloneClone.clone
    low.generic.blockwise.Blockwise.peek_remaining at tag
  simp only [bind_ok,show ¬ (0#usize > 0#usize) by decide,↓reduceIte] at tag
  rw [mac_after_blocks _ _ _ hpl]
  simp only [← hrk,← hsk,aligned _ _ hpl,← hmod,← eq,← hfinal,← hqs]
  exact tag

end rind.x86_64.poly_simd
