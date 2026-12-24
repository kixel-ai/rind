module
public import Rind.Aarch64.ChaCha20
public import Rind.VgChaCha20Glue
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

namespace rind.aarch64.scalar
open rind.aarch64.chacha20
open vg (wordBytes length_wordBytes chunk_step encrypt_one)

/-! ## cifra's one block, `core` -/

theorem bv_rotate_left (x k : U32) : (core.num.U32.rotate_left x k).bv = x.bv.rotateLeft k.val := rfl

/-- Sixteen words, as `core`'s loop carries them. -/
abbrev Words := U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 × U32 ×
  U32 × U32

/-- The sixteen words' bits, `z0` first. -/
def Words.list : Words → List (BitVec 32)
  | (z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, za, zb, zc, zd, ze, zf) =>
    [z0.bv, z1.bv, z2.bv, z3.bv, z4.bv, z5.bv, z6.bv, z7.bv, z8.bv, z9.bv, za.bv, zb.bv, zc.bv, zd.bv,
      ze.bv, zf.bv]

/-- A pass of `core`'s loop is RFC 8439's double round. -/
theorem core_body (it : core.ops.range.Range Usize) (hlt : it.start.val < it.end.val)
    (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 za zb zc zd ze zf : U32) :
    low.aarch64.chacha20.core_loop.body it z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 za zb zc zd ze zf ⦃ r =>
      ∃ (it' : core.ops.range.Range Usize) (w : Words), r = .cont (it', w) ∧
        it'.start.val = it.start.val + 1 ∧ it'.end = it.end ∧
        w.list = chacha20.innerBlock
          (Words.list (z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, za, zb, zc, zd, ze, zf)) ⦄ := by
  unfold low.aarch64.chacha20.core_loop.body
  step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
  subst ho
  simp only [lift, bind_ok, WP.spec_ok]
  refine ⟨_, _, rfl, hst, hen, ?_⟩
  simp only [Words.list, UScalar.bv_xor, core.num.U32.wrapping_add_bv_eq, bv_rotate_left]
  simp [chacha20.innerBlock, chacha20.quarterRound, chacha20.qr]

/-- `core`'s loop: as many double rounds as it runs passes. -/
theorem core_loop_spec (it : core.ops.range.Range Usize) (hle : it.start.val ≤ it.end.val)
    (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 za zb zc zd ze zf : U32) :
    low.aarch64.chacha20.core_loop it z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 za zb zc zd ze zf ⦃ r =>
      Words.list r = chacha20.innerBlock^[it.end.val - it.start.val]
        (Words.list (z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, za, zb, zc, zd, ze, zf)) ⦄ := by
  unfold low.aarch64.chacha20.core_loop
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x => it.start.val ≤ x.1.start.val ∧ x.1.start.val ≤ x.1.end.val ∧ x.1.end = it.end ∧
      Words.list x.2 = chacha20.innerBlock^[x.1.start.val - it.start.val]
        (Words.list (z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, za, zb, zc, zd, ze, zf)))
  · rintro ⟨it1, y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15⟩ ⟨h0, h1, h2, h3⟩
    simp only at h0 h1 h2 h3 ⊢
    by_cases hlt : it1.start.val < it1.end.val
    · apply WP.spec_mono (core_body it1 hlt y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15)
      rintro r ⟨it', w, rfl, hs, he, hr⟩
      simp only
      have he' : it'.end.val = it1.end.val := by rw [he]
      refine ⟨⟨by omega, by omega, by rw [he, h2], ?_⟩, by omega⟩
      rw [hr, h3, show it'.start.val - it.start.val = (it1.start.val - it.start.val) + 1 by omega,
        Function.iterate_succ_apply']
    · unfold low.aarch64.chacha20.core_loop.body
      step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      have : it1.start.val = it.end.val := by rw [← h2]; omega
      simp only [WP.spec_ok]
      rw [h3, this]
  · exact ⟨le_refl _, hle, rfl, by simp⟩

@[local step]
theorem core_loop_ten (z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 za zb zc zd ze zf : U32) :
    low.aarch64.chacha20.core_loop { start := 0#usize, «end» := 10#usize }
      z0 z1 z2 z3 z4 z5 z6 z7 z8 z9 za zb zc zd ze zf ⦃ r =>
      Words.list r = chacha20.innerBlock^[10]
        (Words.list (z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, za, zb, zc, zd, ze, zf)) ⦄ :=
  core_loop_spec _ (by simp) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

set_option maxHeartbeats 1000000 in
/-- cifra's `core` writes ChaCha20's keystream block for the key and the
counter and nonce into `out`. -/
@[local step]
theorem core_spec (key0 key1 nonce : Std.Array U32 4#usize) (out : Std.Array U8 64#usize) :
    low.aarch64.chacha20.core key0 key1 nonce out ⦃ r =>
      bvs r.val = chacha20.block (wordBytes (key0.val ++ key1.val)) nonce.val[0]!.bv
        (wordBytes (nonce.val.drop 1)) ⦄ := by
  unfold low.aarch64.chacha20.core
  step*
  all_goals try scalar_tac
  have hL : bvs (index_mut_back15 s47).val = [x0.bv, x1.bv, x2.bv, x3.bv, x4.bv, x5.bv, x6.bv, x7.bv, x8.bv, x9.bv, xa.bv, xb.bv, xc.bv, xd.bv, xe.bv, xf.bv].flatMap BitVec.toLEBytes := by
    simp only [bvs, s_post2, s3_post2, s6_post2, s9_post2, s12_post2, s15_post2, s18_post2, s21_post2, s24_post2, s27_post2, s30_post2, s33_post2, s36_post2, s39_post2, s42_post2, s45_post2, s2_post, s5_post, s8_post, s11_post, s14_post, s17_post, s20_post, s23_post, s26_post, s29_post, s32_post, s35_post, s38_post, s41_post, s44_post, s47_post, s1_post, s4_post, s7_post, s10_post, s13_post, s16_post, s19_post, s22_post, s25_post, s28_post, s31_post, s34_post, s37_post, s40_post, s43_post, s46_post, Array.val_to_slice, a_post, a1_post, a2_post, a3_post, a4_post, a5_post, a6_post, a7_post, a8_post, a9_post, a10_post, a11_post, a12_post, a13_post, a14_post, a15_post]
    have hl : out.val.length = 64 := by simp
    simp [List.setSlice!, vg.toLEBytes_eq, hl]
  obtain ⟨k0, k1, k2, k3, hk0⟩ := vg.list4 key0.val (by simp)
  obtain ⟨k4, k5, k6, k7, hk1⟩ := vg.list4 key1.val (by simp)
  obtain ⟨n0, n1, n2, n3, hn⟩ := vg.list4 nonce.val (by simp)
  have hσ : low.aarch64.chacha20.SIGMA.val =
      [1634760805#u32, 857760878#u32, 2036477234#u32, 1797285236#u32] := by
    simp [low.aarch64.chacha20.SIGMA]
  simp only [hσ, hk0, hk1, hn, List.getElem_cons_zero, List.getElem_cons_succ] at z0_post z1_post z2_post z3_post z4_post z5_post z6_post z7_post z8_post z9_post za_post zb_post zc_post zd_post ze_post zf_post
  subst z0_post z1_post z2_post z3_post z4_post z5_post z6_post z7_post z8_post z9_post za_post zb_post zc_post zd_post ze_post zf_post
  have hkw : chacha20.words (wordBytes (key0.val ++ key1.val)) =
      [z4.bv, z5.bv, z6.bv, z7.bv, z8.bv, z9.bv, za.bv, zb.bv] := by
    rw [wordBytes, vg.words_flatMap, hk0, hk1]; rfl
  have hnw : chacha20.words (wordBytes (nonce.val.drop 1)) = [zd.bv, ze.bv, zf.bv] := by
    rw [wordBytes, vg.words_flatMap, hn]; rfl
  have hn0 : nonce.val[0]! = zc := by simp [hn]
  have hW : ([0x61707865, 0x3320646e, 0x79622d32, 0x6b206574] ++ [z4.bv, z5.bv, z6.bv, z7.bv, z8.bv, z9.bv,
      za.bv, zb.bv] ++ [zc.bv] ++ [zd.bv, ze.bv, zf.bv] : List (BitVec 32)) =
      Words.list (1634760805#u32, 857760878#u32, 2036477234#u32, 1797285236#u32, z4, z5, z6, z7, z8, z9, za, zb,
        zc, zd, ze, zf) := rfl
  rw [hL, chacha20.block, chacha20.init, rind.exec.bytesLE_eq, hkw, hnw, hn0]
  simp only [chacha20.rounds, rind.exec.iterate_eq]
  rw [hW, ← z01_post]
  simp only [Words.list, x0_post, x1_post, x2_post, x3_post, x4_post, x5_post, x6_post, x7_post, x8_post, x9_post, xa_post, xb_post, xc_post, xd_post, xe_post, xf_post, core.num.U32.wrapping_add_bv_eq, List.zipWith_cons_cons,
    List.zipWith_nil_left, BitVec.add_comm]

theorem try_from_eq {T : Type} (N : Usize) (s : Slice T) (h : s.length = N.val) :
    core.array.TryFromSharedArraySlice.try_from N s = ok (.Ok (Std.Array.from s.val h)) := by
  unfold core.array.TryFromSharedArraySlice.try_from
  rw [dite_eq_left (by scalar_tac)]

/-- The scalar XOR loop, from `it.start` on. -/
theorem scalar_xor_from_spec (it : core.ops.range.Range Usize) (xs ks : Slice U8) (hlen : ks.length = xs.length)
    (he : it.end.val = ks.length) (hs : it.start.val ≤ it.end.val) :
    low.aarch64.chacha20.cipher_scalar_loop0_loop0 it xs ks ⦃ r => r.length = xs.length ∧
      ∀ j < xs.length, r.val[j]!.bv =
        if it.start.val ≤ j then xs.val[j]!.bv ^^^ ks.val[j]!.bv else xs.val[j]!.bv ⦄ := by
  unfold low.aarch64.chacha20.cipher_scalar_loop0_loop0
  apply loop.spec_decr_nat (fun x => x.1.end.val - x.1.start.val)
    (fun x => x.2.length = xs.length ∧ it.start.val ≤ x.1.start.val ∧ x.1.start.val ≤ x.1.end.val ∧
      x.1.end = it.end ∧ ∀ j < xs.length, x.2.val[j]!.bv =
        if it.start.val ≤ j ∧ j < x.1.start.val then xs.val[j]!.bv ^^^ ks.val[j]!.bv else xs.val[j]!.bv)
  · rintro ⟨it1, x⟩ ⟨h0, h1, h2, h3, h4⟩
    simp only at h0 h1 h2 h3 h4 ⊢
    unfold low.aarch64.chacha20.cipher_scalar_loop0_loop0.body
    by_cases hlt : it1.start.val < it1.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho', hst, hen⟩
      subst ho'
      have hi : it1.start.val < xs.length := by rw [h3] at hlt; omega
      step*
      have he' : it'.end.val = it1.end.val := by rw [hen]
      refine ⟨?_, by omega, by omega, by rw [hen, h3], fun j hj => ?_, by omega⟩
      · simp [s_post, h0]
      · have hx := h4 it1.start.val hi
        simp only [s_post, Slice.set_val_eq]
        by_cases hj' : j = it1.start.val
        · subst hj'
          have hxl : it1.start.val < x.val.length := by simp [h0, hi]
          have e1 : i1.bv = ks.val[it1.start.val]!.bv := by
            rw [i1_post, getElem!_pos ks.val it1.start.val (by rw [← Slice.length, hlen]; exact hi)]
          have e2 : i2.bv = xs.val[it1.start.val]!.bv := by
            rw [i2_post, ← getElem!_pos x.val it1.start.val hxl, hx]; simp
          simp [getElem!_def, List.getElem?_set_self hxl, i3_post1, e1, e2, hst, h1]
        · have hne : x.val[j]! = (x.val.set it1.start.val i3)[j]! := by
            simp [getElem!_def, List.getElem?_set_ne (Ne.symm hj')]
          rw [← hne, h4 j hj]
          simp only [hst]
          split_ifs <;> first | rfl | (exfalso; omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      have : it1.start.val = it.end.val := by rw [← h3]; omega
      simp only [WP.spec_ok]
      refine ⟨h0, fun j hj => ?_⟩
      rw [h4 j hj]
      have : j < it1.start.val := by omega
      simp [this]
  · exact ⟨rfl, le_refl _, hs, rfl, fun j _ => by simp⟩

/-- The scalar XOR loop, from the start: the bytes XORed with the keystream's. -/
@[local step]
theorem scalar_xor_spec (it : core.ops.range.Range Usize) (xs ks : Slice U8) (hlen : ks.length = xs.length)
    (hs : it.start.val = 0) (he : it.end.val = ks.length) :
    low.aarch64.chacha20.cipher_scalar_loop0_loop0 it xs ks ⦃ r => r.length = xs.length ∧
      bvs r.val = List.zipWith (· ^^^ ·) (bvs xs.val) (bvs ks.val) ⦄ := by
  apply WP.spec_mono (scalar_xor_from_spec it xs ks hlen he (by omega))
  rintro r ⟨hr, h⟩
  refine ⟨hr, List.ext_getElem (by simp [bvs, hr, hlen]) fun j hj1 hj2 => ?_⟩
  have hrl : r.val.length = xs.length := hr
  have hxl : xs.val.length = xs.length := rfl
  have hkl : ks.val.length = xs.length := hlen
  have hjr : j < r.val.length := by simpa [bvs] using hj1
  have hj : j < xs.length := by omega
  have hjk : j < ks.val.length := by omega
  simp only [bvs, List.getElem_map, List.getElem_zipWith]
  rw [← getElem!_pos r.val j hjr, ← getElem!_pos xs.val j (by omega),
    ← getElem!_pos ks.val j hjk, h j hj, hs]
  simp

/-- `cipher_scalar`, one block at a time with `core`: if the bytes
before `done` are encrypted, the rest are the message's, and the block
counter is `done`'s, the whole buffer ends encrypted. -/
theorem scalar_spec (key0 key1 cn0 : Std.Array U32 4#usize) (msg : List (BitVec 8))
    (buffer : Slice U8) (cn : Std.Array U32 4#usize) (done : Usize)
    (hm : msg.length = buffer.length) (hd : done.val ≤ buffer.length)
    (hc : (done.val % 64 = 0 ∧ cn.val[0]!.bv = cn0.val[0]!.bv + BitVec.ofNat 32 (done.val / 64) ∧
        cn.val.drop 1 = cn0.val.drop 1) ∨ done.val = buffer.length)
    (hpre : (bvs buffer.val).take done.val = chacha20.encrypt (wordBytes (key0.val ++ key1.val))
      cn0.val[0]!.bv (wordBytes (cn0.val.drop 1)) (msg.take done.val))
    (hpost : (bvs buffer.val).drop done.val = msg.drop done.val) :
    low.aarch64.chacha20.cipher_scalar_loop0 buffer key0 key1 cn done ⦃ r =>
      bvs r.val = chacha20.encrypt (wordBytes (key0.val ++ key1.val)) cn0.val[0]!.bv
        (wordBytes (cn0.val.drop 1)) msg ⦄ := by
  unfold low.aarch64.chacha20.cipher_scalar_loop0
  apply loop.spec_decr_nat (fun x => buffer.length - x.2.2.val)
    (fun x => x.1.length = buffer.length ∧ x.2.2.val ≤ buffer.length ∧
      ((x.2.2.val % 64 = 0 ∧ x.2.1.val[0]!.bv = cn0.val[0]!.bv + BitVec.ofNat 32 (x.2.2.val / 64) ∧
          x.2.1.val.drop 1 = cn0.val.drop 1) ∨ x.2.2.val = buffer.length) ∧
      (bvs x.1.val).take x.2.2.val = chacha20.encrypt (wordBytes (key0.val ++ key1.val))
        cn0.val[0]!.bv (wordBytes (cn0.val.drop 1)) (msg.take x.2.2.val) ∧
      (bvs x.1.val).drop x.2.2.val = msg.drop x.2.2.val)
  · rintro ⟨buf, c, dn⟩ ⟨h0, h1, h2, h3, h4⟩
    simp only at h0 h1 h2 h3 h4 ⊢
    have hbl : buf.val.length = buf.length := rfl
    unfold low.aarch64.chacha20.cipher_scalar_loop0.body
    by_cases hlt : dn.val < buf.length
    · obtain ⟨h64, hc0, hc1⟩ : dn.val % 64 = 0 ∧
          c.val[0]!.bv = cn0.val[0]!.bv + BitVec.ofNat 32 (dn.val / 64) ∧ c.val.drop 1 = cn0.val.drop 1 := by
        rcases h2 with h2 | h2
        · exact h2
        · omega
      step*
      split <;> step*
      all_goals try scalar_tac
      all_goals
        have hi3 : i3.val ≤ buf.length := by scalar_tac
        have hn64 : i3.val - dn.val ≤ 64 := by scalar_tac
        have hbm : (bvs buf.val).length = msg.length := by rw [bvs, List.length_map]; omega
        have hlen : buf.len.val = buf.length := by simp
        have hk32 : (wordBytes (key0.val ++ key1.val)).length = 32 := by simp [length_wordBytes]
        have hn12 : (wordBytes (cn0.val.drop 1)).length = 12 := by simp [length_wordBytes]
        have hks : bvs stream1.val = chacha20.block (wordBytes (key0.val ++ key1.val)) c.val[0]!.bv
            (wordBytes (cn0.val.drop 1)) := by
          rw [← hc1]; exact stream1_post
        have hblk : bvs block.val = (msg.drop dn.val).take (i3.val - dn.val) := by
          rw [block_post]; simp [bvs, List.slice, ← h4, List.map_take, List.map_drop]
        have hk1 : bvs stream2.val = (bvs stream1.val).take stream2.length := by
          rw [stream2_post1, stream2_post]; simp [bvs, List.slice, List.map_take]
        have hkb : stream2.val.length = block.val.length := by scalar_tac
        have hb := chunk_step (wordBytes (key0.val ++ key1.val)) (wordBytes (cn0.val.drop 1)) (bvs buf.val) msg
          (bvs block1.val) cn0.val[0]!.bv dn.val i3.val hbm (by omega)
          (by omega) (by simp [bvs, block1_post, block_post1]) (by omega) h3 h4 (by
            rw [block1_post1, hk1, show stream2.length = (bvs block.val).length by simp [bvs, hkb],
              vg.zipWith_take_length, hks, hc0, hblk,
              encrypt_one _ _ _ _ hk32 hn12 (by simp only [List.length_take, List.length_drop]; omega)])
        simp only [block_post2, Slice.setSlice!_val, bvs, List.map_setSlice!] at hb ⊢
        have hd2 : done2.val = i3.val := by omega
        refine ⟨by simp [h0], by omega, ?_, by rw [hd2]; exact hb.1, by rw [hd2]; exact hb.2, by omega⟩
        by_cases hfull : done2.val = buffer.length
        · exact Or.inr hfull
        · have h64' : done2.val = dn.val + 64 := by omega
          obtain ⟨c0, c1, c2, c3, hc⟩ := vg.list4 c.val (by simp)
          simp only [hc, List.getElem!_cons_zero] at hc0 hc1
          refine Or.inl ⟨by omega, ?_, ?_⟩
          · have ha : a.val[0]! = core.num.U32.wrapping_add c0 1#u32 := by
              rw [a_post, i6_post, i5_post]; simp [hc]
            rw [ha, core.num.U32.wrapping_add_bv_eq, hc0, h64',
              show (dn.val + 64) / 64 = dn.val / 64 + 1 by omega, BitVec.ofNat_add, BitVec.add_assoc]
            rfl
          · rw [a_post, ← hc1]
            simp [Std.Array.set_val_eq, hc]
    · simp only [Slice.len, show ¬ dn < buf.len from by scalar_tac, ite_false, WP.spec_ok]
      have hdn : dn.val = buffer.length := by omega
      have hl : (bvs buf.val).length = dn.val := by simp [bvs]; omega
      have hml : msg.length ≤ dn.val := by omega
      rw [← hl, List.take_length, hl, List.take_of_length_le hml] at h3
      exact h3
  · exact ⟨rfl, hd, hc, hpre, hpost⟩

/-- The scalar loop XORs the RFC 8439 keystream into the entire buffer. -/
theorem cipher_spec (key : Std.Array U32 8#usize) (cn : Std.Array U32 4#usize) (buffer : Slice U8) :
    low.aarch64.chacha20.cipher_scalar key cn buffer ⦃ r =>
      bvs r.val = chacha20.encrypt (wordBytes key.val) cn.val[0]!.bv
        (wordBytes (cn.val.drop 1)) (bvs buffer.val) ⦄ := by
  unfold low.aarch64.chacha20.cipher_scalar
  step*
  rw [try_from_eq 4#usize s s_post1]
  simp only [core.result.Result.unwrap, bind_ok]
  step as ⟨s1, hs1v, hs1l'⟩
  have hs1l : s1.length = (4#usize).val := by simp [hs1l']
  rw [try_from_eq 4#usize s1 hs1l]
  simp only [bind_ok]
  have hk : s.val ++ s1.val = key.val := by
    simp only [s_post, hs1v, Std.Array.val_to_slice, List.slice]
    simp
  apply WP.spec_mono (scalar_spec _ _ cn (bvs buffer.val) buffer cn 0#usize
    (by simp [bvs]) (by simp) (Or.inl ⟨by simp, by simp, rfl⟩) (by simp [vg.encrypt_nil]) (by simp))
  intro r hr
  simpa [Std.Array.from_val, hk] using hr

end rind.aarch64.scalar
