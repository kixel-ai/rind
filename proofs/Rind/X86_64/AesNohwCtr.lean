module
public import Rind.X86_64.AesNohwBlocks
public import Rind.X86_64.AesModesSpec
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow rind.vale rind.simd rind.modes
set_option linter.dupNamespace false

/-! # The bitsliced AES's counter mode

Each batch fills up to eight counter blocks, encrypts them, and XORs them in.
-/

namespace rind.x86_64.low.x86_64.aes_nohw
open rind.x86_64.aes.low.x86_64.aes_nohw

variable {alg : Algorithm} {kw : List (BitVec 32)} {s : Schedule} {k : NohwKey}

/-- AES-NI and GCM count the same low word in opposite byte orders. -/
theorem counter_rev (J : Quad32) (i : Nat) :
    aesCtr32Block (reverseBytesQuad32 J) i = reverseBytesQuad32 (inc32 J i) := by
  rw [aesCtr32Block, inc32, rev_closed, rev_closed]
  generalize BitVec.ofNat 32 i = c
  simp only [bswap32]
  bv_decide

private theorem be_bytes (c : BitVec 32) {i : Nat} (hi : i < 4) : c.toBEBytes[i]! = c.extractLsb' (24 - 8 * i) 8 := by
  interval_cases i <;> simp [BitVec.toBEBytes, BitVec.toLEBytes] <;> bv_decide

/-- The counter block whose last four bytes are `c`, big-endian. -/
private theorem counter_block (iv a : Block) (c : BitVec 32) (b : List U8) (hb : b = c.toBEBytes.map (@UScalar.mk UScalarTy.U8))
    (ha : ∀ i < 16, a.val[i]! = if i < 12 then iv.val[i]! else b[i - 12]!) :
    loadBytes a.val = bswap32 c ++ (loadBytes iv.val).extractLsb' 0 96 := by
  apply eq_of_byte_eq
  intro i hi
  rw [byte_load _ hi, ha i hi]
  split_ifs with h
  · rw [← byte_load _ hi]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [byte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj, decide_true, Bool.true_and,
      show 8 * i + j < 96 by omega, ite_true, Nat.zero_add]
  · subst hb
    have hl : i - 12 < c.toBEBytes.length := by simp [BitVec.toBEBytes, BitVec.toLEBytes_length]; omega
    rw [getElem!_pos _ _ (by simpa using hl), List.getElem_map, ← getElem!_pos, be_bytes c (by omega)]
    obtain ⟨m, rfl, hm⟩ : ∃ m, i = 12 + m ∧ m < 4 := ⟨i - 12, by omega, by omega⟩
    simp only [Nat.add_sub_cancel_left]
    unfold byte bswap32
    interval_cases m <;> bv_decide

private theorem add_count (ctr : U32) (n : Usize) :
    (core.num.U32.wrapping_add ctr (UScalar.cast .U32 n)).bv = ctr.bv + BitVec.ofNat 32 n.val :=
  congrArg (ctr.bv + ·) (BitVec.eq_of_toNat_eq ((UScalar.cast_val_eq .U32 n).trans (BitVec.toNat_ofNat _ _).symm))

/-- `ctr32_batch` XORs the keystream of the counter blocks from the `m`th. -/
theorem ScheduleIs.ctr32_batch (h : ScheduleIs alg kw s) (ivec : Block) (ctr : U32) (m : Nat)
    (hc : ctr.bv = bswap32 ((loadBytes ivec.val).extractLsb' 96 32) + BitVec.ofNat 32 m)
    (blocks : Slice Block) (hn : blocks.val.length ≤ 8) :
    Schedule.ctr32_batch s ivec ctr blocks ⦃ r => r.val.length = blocks.val.length ∧
      ∀ i < blocks.val.length, loadBytes r.val[i]!.val = loadBytes blocks.val[i]!.val ^^^
        aesEncrypt alg kw (aesCtr32Block (loadBytes ivec.val) (m + i)) ⦄ := by
  unfold Schedule.ctr32_batch
  simp only
  have count : Schedule.ctr32_batch_loop0 { start := 0#usize, «end» := blocks.len } ctr (Array.repeat 8#usize ivec) ⦃ r =>
      ∀ i < blocks.val.length, loadBytes r.val[i]!.val = aesCtr32Block (loadBytes ivec.val) (m + i) ⦄ := by
    unfold Schedule.ctr32_batch_loop0
    apply loop.spec_decr_nat (fun x => blocks.val.length - x.1.start.val)
      (fun x => x.1.start.val ≤ blocks.val.length ∧ x.1.end.val = blocks.val.length ∧
        (∀ i < x.1.start.val, loadBytes x.2.val[i]!.val = aesCtr32Block (loadBytes ivec.val) (m + i)) ∧
        ∀ i < 8, x.1.start.val ≤ i → x.2.val[i]! = ivec)
    · rintro ⟨it, st⟩ ⟨hs, he, hd, ht⟩
      simp only at hs he hd ht ⊢
      unfold Schedule.ctr32_batch_loop0.body
      by_cases hlt : it.start.val < it.end.val
      · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
        subst ho
        step*
        have hi8 : it.start.val < st.val.length := by simp; omega
        have e3 : a3 = a2 := by rw [a3_post]; simp [index_mut_back_post]
        have e5 : a5 = a4 := by rw [a5_post]; simp [index_mut_back1_post]
        have e7 : a7 = a6 := by rw [a7_post]; simp [index_mut_back2_post]
        have e1 : a1 = ivec := by rw [a1_post, ← getElem!_pos, ht _ (by omega) le_rfl]
        have hv : (index_mut_back3 a8).val = st.val.set it.start.val a8 := by
          simp [index_mut_back3_post, index_mut_back2_post, index_mut_back1_post, index_mut_back_post]
        have hen' : it'.end.val = it.end.val := by rw [hen]
        refine ⟨by omega, by omega, ?_, ?_, by omega⟩
        · intro i hi
          rw [hv, getElem!_set _ _ _ hi8]
          split_ifs with e
          · subst e
            have hb : i2.bv = bswap32 ((loadBytes ivec.val).extractLsb' 96 32) + BitVec.ofNat 32 (m + it.start.val) := by
              rw [i2_post, i1_post, BitVec.ofNat_add, ← BitVec.add_assoc, ← hc]
              exact add_count ctr it.start
            rw [aesCtr32Block, ← hb]
            apply counter_block ivec a8 i2.bv a.val a_post
            intro j hj
            subst e1 e3 e5 e7
            rw [a8_post, a6_post, a4_post, a2_post]
            simp only [Std.Array.set_val_eq]
            rw [getElem!_set _ _ _ (by simp), getElem!_set _ _ _ (by simp), getElem!_set _ _ _ (by simp), getElem!_set _ _ _ (by simp),
              c0_post, c1_post, c2_post, c3_post]
            by_cases h12 : j < 12
            · simp (disch := simp; omega) only [h12, ite_true, ite_eq_right]
            · obtain ⟨n, rfl, hn'⟩ : ∃ n, j = 12 + n ∧ n < 4 := ⟨j - 12, by omega, by omega⟩
              interval_cases n <;> simp
          · exact hd i (by omega)
        · intro i hi h'
          rw [hv, getElem!_set _ _ _ hi8, ite_eq_right (by omega), ht i hi (by omega)]
      · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
        subst ho
        simp only [WP.spec_ok]
        exact fun i hi => hd i (by omega)
    · refine ⟨by simp, by simp, by simp, fun i hi _ => ?_⟩
      rw [Std.Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left (by simpa using hi)]
      rfl
  step with count as ⟨stream, hstream⟩
  step as ⟨t, back, ht, htl, hback⟩
  have hb : blocks.len.val = blocks.val.length := by simp
  have htl' : t.val.length = blocks.val.length := htl.trans hb
  step with h.encrypt_batch t (by omega) as ⟨s1, hl1, hs1⟩
  have hl1' : s1.val.length = blocks.val.length := by omega
  have key : ∀ i < blocks.val.length, loadBytes (back s1).val[i]!.val =
      aesEncrypt alg kw (aesCtr32Block (loadBytes ivec.val) (m + i)) := by
    intro i hi
    have e : (back s1).val[i]! = s1.val[i]! := by
      rw [hback, List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by simp; omega⟩, Nat.sub_zero]
    have e' : t.val[i]! = stream.val[i]! := by
      rw [ht]
      simp [List.slice, List.getElem!_eq_getElem?_getD, hi]
    rw [e, hs1 i (by omega), e', hstream i hi]
  generalize back s1 = str at key
  unfold Schedule.ctr32_batch_loop1
  apply loop.spec_decr_nat (fun x => blocks.val.length - x.1.start.val)
    (fun x => x.1.start.val ≤ blocks.val.length ∧ x.1.end.val = blocks.val.length ∧
      x.2.val.length = blocks.val.length ∧
      (∀ i < x.1.start.val, loadBytes x.2.val[i]!.val = loadBytes blocks.val[i]!.val ^^^
        aesEncrypt alg kw (aesCtr32Block (loadBytes ivec.val) (m + i))) ∧
      ∀ i, x.1.start.val ≤ i → x.2.val[i]! = blocks.val[i]!)
  · rintro ⟨it, st⟩ ⟨hs, he, hl, hd, hu⟩
    simp only at hs he hl hd hu ⊢
    unfold Schedule.ctr32_batch_loop1.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      step as ⟨a, bk, ha, hbk⟩
      step as ⟨a1, ha1⟩
      step with xor_block_spec a a1 as ⟨a2, ha2⟩
      have hen' : it'.end.val = it.end.val := by rw [hen]
      refine ⟨by omega, by omega, by simp [hbk, hl], ?_, ?_, by omega⟩
      · intro i hi
        rw [hbk, Slice.set_val_eq, getElem!_set _ _ _ (by omega)]
        split_ifs with e
        · subst e
          rw [ha2, ha, ha1, ← getElem!_pos, ← getElem!_pos, hu _ le_rfl, key _ (by omega)]
        · exact hd i (by omega)
      · intro i hi
        rw [hbk, Slice.set_val_eq, getElem!_set _ _ _ (by omega), ite_eq_right (by omega), hu i (by omega)]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      exact ⟨hl, fun i hi => hd i (by omega)⟩
  · simp

private theorem ScheduleIs.ctr32_chunks (h : ScheduleIs alg kw s) (ivec : Block) (ctr : U32)
    (hc : ctr.bv = bswap32 ((loadBytes ivec.val).extractLsb' 96 32)) (c : Slice (Std.Array Block 8#usize))
    (hn : 8 * c.val.length ≤ Usize.max) :
    NohwKey.ctr32_loop { start := 0#usize, «end» := c.len } ivec s ctr c ⦃ r => r.val.length = c.val.length ∧
      ∀ q < 8 * c.val.length, loadBytes r.val[q / 8]!.val[q % 8]!.val = loadBytes c.val[q / 8]!.val[q % 8]!.val ^^^
        aesEncrypt alg kw (aesCtr32Block (loadBytes ivec.val) q) ⦄ := by
  unfold NohwKey.ctr32_loop
  apply loop.spec_decr_nat (fun x => c.val.length - x.1.start.val)
    (fun x => x.1.start.val ≤ c.val.length ∧ x.1.end.val = c.val.length ∧ x.2.val.length = c.val.length ∧
      (∀ q < 8 * x.1.start.val, loadBytes x.2.val[q / 8]!.val[q % 8]!.val = loadBytes c.val[q / 8]!.val[q % 8]!.val ^^^
        aesEncrypt alg kw (aesCtr32Block (loadBytes ivec.val) q)) ∧
      ∀ i, x.1.start.val ≤ i → x.2.val[i]! = c.val[i]!)
  · rintro ⟨it, st⟩ ⟨hs, he, hl, hd, hu⟩
    simp only at hs he hl hd hu ⊢
    unfold NohwKey.ctr32_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      simp only [BATCH]
      step as ⟨i, hi⟩
      simp only [lift, bind_ok]
      step as ⟨a, bk, ha, hbk⟩
      simp only [Array.to_slice_mut, uncurry_apply_pair]
      step with h.ctr32_batch ivec _ i.val (by rw [add_count, hc]) a.to_slice (by simp [Array.to_slice]) as ⟨r, hrl, hr⟩
      have hrl' : r.val.length = 8 := by rw [hrl]; simp [Array.to_slice]
      have hen' : it'.end.val = it.end.val := by rw [hen]
      refine ⟨by omega, by omega, by simp [hbk, hl], ?_, ?_, by omega⟩
      · intro q hq
        rw [hbk, Slice.set_val_eq, getElem!_set _ _ _ (by omega)]
        split_ifs with e
        · have e' : a = c.val[q / 8]! := by rw [ha, ← getElem!_pos, hu _ le_rfl, e]
          have hf : (a.from_slice r).val = r.val := by simp [Std.Array.from_slice, hrl']
          have hq8 : q % 8 < 8 := Nat.mod_lt _ (by decide)
          rw [hf, hr (q % 8) (by simp [Array.to_slice]; omega), show i.val + q % 8 = q by rw [hi]; scalar_tac, ← e']
          simp only [Array.to_slice, Slice.from_val]
        · exact hd q (by omega)
      · intro i hi
        rw [hbk, Slice.set_val_eq, getElem!_set _ _ _ (by omega), ite_eq_right (by omega), hu i (by omega)]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      exact ⟨hl, fun i hi => hd i (by omega)⟩
  · simp

private theorem be_word (a b c d : BitVec 8) {h : 8 * [a, b, c, d].length = 32} :
    BitVec.cast h (BitVec.fromBEBytes [a, b, c, d]) = a ++ b ++ c ++ d := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_cast, BitVec.fromBEBytes, BitVec.toNat_cast]
  show (BitVec.fromLEBytes [d, c, b, a] : BitVec 32).toNat = _
  rw [← BitVec.toNat_eq]
  simp only [BitVec.fromLEBytes, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul]
  bv_decide

/-- Every block is XORed with the cipher of its own wrapping, big-endian counter. -/
theorem KeyIs.ctr32 (h : KeyIs alg kw k) (ivec : Block) (blocks : Slice Block) :
    NohwKey.Insts.RindLowGenericCtrCtr32.ctr32 k ivec blocks ⦃ r =>
      r.length = blocks.length ∧ ∀ i < blocks.length, loadBytes r.val[i]!.val = loadBytes blocks.val[i]!.val ^^^
        aesEncrypt alg kw (aesCtr32Block (loadBytes ivec.val) i) ⦄ := by
  simp only [NohwKey.Insts.RindLowGenericCtrCtr32.ctr32, NohwKey.ctr32, core.slice.Slice.is_empty, bind_ok,
    decide_eq_true_eq]
  split
  · rename_i hz
    have hz' : blocks.val.length = 0 := hz
    simp [List.length_eq_zero_iff.mp hz', Slice.length]
  apply WP.spec_bind h.schedule
  intro s hs
  step as ⟨c3, h3⟩
  step as ⟨c2, h2⟩
  step as ⟨c1, h1⟩
  step as ⟨c0, h0⟩
  step as ⟨ctr, hctr⟩
  have hc : ctr.bv = bswap32 ((loadBytes ivec.val).extractLsb' 96 32) := by
    have b := fun j (hj : j < 16) => (byte_load ivec hj).symm
    simp only [byte] at b
    rw [hctr]
    refine (be_word c0.bv c1.bv c2.bv c3.bv).trans ?_
    rw [h0, h1, h2, h3, ← getElem!_pos, ← getElem!_pos, ← getElem!_pos, ← getElem!_pos, b 12 (by decide),
      b 13 (by decide), b 14 (by decide), b 15 (by decide)]
    unfold bswap32
    bv_decide
  step with chunks_spec blocks as ⟨c, t, back, hp, ht8, hback⟩
  have hlen : 8 * c.val.length + t.val.length = blocks.val.length := by rw [← hp, length_chunks]
  step with hs.ctr32_chunks ivec ctr hc c (by scalar_tac) as ⟨c', hcl, hc'⟩
  have get : ∀ (x : Slice (Std.Array Block 8#usize)) (y : List Block), x.val.length = c.val.length → ∀ i,
      (x.val.flatMap (·.val) ++ y)[i]! =
        if i < 8 * c.val.length then x.val[i / 8]!.val[i % 8]! else y[i - 8 * c.val.length]! := by
    intro x y hx i
    rw [getElem!_chunks, hx]
  split
  · rename_i hz
    have hz' : t.val.length = 0 := hz
    have hr := hback c' t (by omega)
    simp only [WP.spec_ok]
    refine ⟨?_, fun i hi => ?_⟩
    · show (back (c', t)).val.length = _
      rw [hr, length_chunks]; show _ = blocks.val.length; omega
    · have hi' : i < blocks.val.length := hi
      rw [hr, get _ _ hcl, ← hp, get _ _ rfl, ite_eq_left (by omega), ite_eq_left (by omega), hc' i (by omega)]
  · simp only [BATCH]
    step as ⟨n, hn⟩
    simp only [lift, bind_ok]
    step with hs.ctr32_batch ivec _ n.val (by rw [add_count, hc]) t (by omega) as ⟨t', htl, ht'⟩
    have hr := hback c' t' (by omega)
    have hn' : n.val = 8 * c.val.length := by rw [hn, ← hcl]; scalar_tac
    refine ⟨?_, fun i hi => ?_⟩
    · show (back (c', t')).val.length = _
      rw [hr, length_chunks]; show _ = blocks.val.length; omega
    · have hi' : i < blocks.val.length := hi
      rw [hr, get _ _ hcl, ← hp, get _ _ rfl]
      split_ifs with e
      · exact hc' i e
      · rw [ht' _ (by omega), hn', Nat.add_sub_cancel' (by omega)]

end rind.x86_64.low.x86_64.aes_nohw
