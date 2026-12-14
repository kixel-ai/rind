module
public import Rind.X86_64.AesNohwSchedule
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd core.core_arch.x86.sse2
set_option linter.dupNamespace false

/-! # Compact SSE2 key expansion

Unlike the four compact words per block on Armv7, an SSE2 compact
block is a single register. Each inner loop therefore runs once.
-/

namespace rind.x86_64.low.x86_64.aes_nohw
open rind.x86_64.symmetric rind.x86_64.symmetric.low.x86_64.aes_nohw

private abbrev Compact := Std.Array core.core_arch.x86.__m128i 1#usize
private abbrev Keys := Std.Array Compact 15#usize
private abbrev value (b : Compact) := b.val[0]!

private theorem sub_block_spec (b : Compact) :
    sub_block b ⦃ r => value r = subBytes (value b) ⦄ := by
  simp only [sub_block, EMPTY, word.ZERO, word.splat, bind_ok]
  step with set_spec _ b 0#usize (by decide) as ⟨b1, h1⟩
  step with transpose_spec b1 as ⟨b2, h2⟩
  step with sub_bytes_block b2 as ⟨b3, h3⟩
  step with untranspose_spec b3 as ⟨b4, h4⟩
  apply WP.spec_mono (get_spec b4 0#usize (by decide))
  intro r hr
  rw [value, hr, h4 _ (by decide), h3 _ (by decide), h2 _ (by decide), h1 _ (by decide),
    ite_eq_left (show (0#usize).val = 0 by rfl)]

private theorem rcon_eq {r : Nat} (hr : r < 10) : (RCON.val[r]!).bv.setWidth 32 = aesRcon r := by
  interval_cases r <;> (unfold RCON; decide)

private theorem propagate_eq (v : Quad32) : propagate v = ok (xorPrefix v) := by
  simp only [propagate, word.shift_left, word.xor, _mm_xor_si128, _mm_slli_si128, bind_ok,
    show (4#i32).bv.toNat % 256 = 4 from rfl, show (8#i32).bv.toNat % 256 = 8 from rfl,
    show (12#i32).bv.toNat % 256 = 12 from rfl, Nat.reduceGT, ite_false, xorPrefix]
  exact congrArg (fun x : Quad32 => (ok x : Result Quad32))
    (show v ^^^ v <<< 32 ^^^ (v <<< 64 ^^^ v <<< 96) = xorPrefix v by unfold xorPrefix; bv_decide)

private def rotateKey (v : Quad32) : Quad32 :=
  (ofLanes32 fun i => lane32 v i >>> 8) ||| (ofLanes32 fun i => lane32 v i <<< 24)

private theorem rotate_eq (v : Quad32) : word.rotate_rows_down v = ok (rotateKey v) := by
  simp only [word.rotate_rows_down, _mm_srli_epi32, _mm_slli_epi32, word.or, _mm_or_si128,
    bind_ok, show (8#i32).bv.toNat % 256 = 8 from rfl, show (24#i32).bv.toNat % 256 = 24 from rfl,
    Nat.reduceGT, ite_false, rotateKey]

private theorem rotate_last (v : Quad32) :
    word.shift_right 12#i32 (rotateKey v) = ok ((rotWord (lane32 v 3)).setWidth 128) := by
  simp only [word.shift_right, _mm_srli_si128, show (12#i32).bv.toNat % 256 = 12 from rfl,
    Nat.reduceGT, ite_false]
  congr 1
  unfold rotateKey rotWord ofLanes32 lane32
  bv_decide

private theorem rot_sub (x : Quad32) :
    rotWord (lane32 (subBytes x) 3) = subWord (rotWord (lane32 x 3)) := by
  apply eq_of_wbyte_eq
  intro i hi
  rw [wbyte_rotWord _ hi, wbyte_lane32 _ _ (by omega), byte_subBytes _ (by omega),
    wbyte_subWord _ hi, wbyte_rotWord _ hi, wbyte_lane32 _ _ (by omega)]

private theorem inject_word (b : Quad32) (w rc : BitVec 32) :
    xorPrefix (b ^^^ (0#32 ++ 0#32 ++ 0#32 ++ rc) ^^^ w.setWidth 128) = nextKey b (w ^^^ rc) := by
  rw [← nextKey_eq]
  unfold xorPrefix ofLanes32
  bv_decide

/-- The single register holds four words. The first gets RotWord,
SubWord and Rcon, then the XOR prefix propagates the change. -/
private theorem rot_loop (b sub : Compact) (i : Usize) (hi : 1 ≤ i.val) (hi' : i.val ≤ 10)
    (u : Quad32) (hsub : value sub = subBytes u) :
    setup_key_128_loop0_loop0 { start := 0#usize, «end» := word.BLOCK_WORDS } b i sub ⦃ r =>
      value r = nextKey (value b) (subWord (rotWord (lane32 u 3)) ^^^ aesRcon (i.val - 1)) ⦄ := by
  unfold setup_key_128_loop0_loop0
  apply loop.spec_decr_nat (fun x => 1 - x.1.start.val)
    (fun x => x.1.start.val ≤ 1 ∧ x.1.end.val = 1 ∧ (x.1.start.val = 0 → x.2 = b) ∧
      (x.1.start.val = 1 → value x.2 = nextKey (value b)
        (subWord (rotWord (lane32 u 3)) ^^^ aesRcon (i.val - 1))))
  · rintro ⟨it, st⟩ ⟨hs, he, h0, h1⟩
    simp only at hs he h0 h1 ⊢
    unfold setup_key_128_loop0_loop0.body
    by_cases hlt : it.start.val < it.end.val
    · have hz : it.start.val = 0 := by omega
      rw [h0 hz]
      step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      step as ⟨x, hx⟩
      step as ⟨j, hj⟩
      step as ⟨rc, hrc⟩
      simp only [word.rcon_slice, core.convert.IntoFrom.into, I32.Insts.CoreConvertFromU8.from,
        _mm_set_epi32, word.xor, _mm_xor_si128, bind_ok]
      step as ⟨y, hy⟩
      simp only [rotate_eq, rotate_last, propagate_eq, bind_ok]
      step as ⟨a, ha⟩
      have hen' : it'.end.val = 1 := by rw [hen, he]
      have hrc' : rc = RCON.val[i.val - 1]! := by rw [hrc, ← getElem!_pos, hj]
      have hx' : x = value b := by rw [hx, ← getElem!_pos, hz]
      have hy' : y = subBytes u := by rw [hy, ← getElem!_pos, hz]; exact hsub
      refine ⟨by omega, hen', by intro; omega, ?_, by omega⟩
      intro _
      rw [value, ha, Std.Array.set_val_eq, getElem!_set _ _ _ (by simp [hz]), ite_eq_left hz,
        hx', hy', rot_sub, hrc', ← rcon_eq (by omega)]
      exact inject_word _ _ _
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      simpa only [WP.spec_ok] using h1 (by omega)
  · simp [word.BLOCK_WORDS]

/-- `setup_key_128`'s outer loop: from round key `n - 1`, held in `block`, it
writes the rest. -/
private theorem setup_key_128_loop_spec (kw : List (BitVec 32)) (iter : core.ops.range.RangeInclusive Usize)
    (rd : Keys) (block : Compact)
    (he : iter.end.val = 10) (hs1 : 1 ≤ iter.start.val) (hs : iter.start.val ≤ 10) (hx : iter.exhausted = false)
    (hb : value block = roundKey .AES_128 kw (iter.start.val - 1))
    (hr : ∀ k < iter.start.val, value rd.val[k]! = roundKey .AES_128 kw k) :
    setup_key_128_loop0 iter rd block ⦃ r => ∀ k ≤ 10, value r.val[k]! = roundKey .AES_128 kw k ⦄ := by
  unfold setup_key_128_loop0
  apply loop.spec_decr_nat (fun x => if x.1.exhausted then 0 else 11 - x.1.start.val)
    (fun x => x.1.end.val = 10 ∧ 1 ≤ x.1.start.val ∧ x.1.start.val ≤ 10 ∧
      value x.2.2 = roundKey .AES_128 kw ((if x.1.exhausted then 11 else x.1.start.val) - 1) ∧
      ∀ k < (if x.1.exhausted then 11 else x.1.start.val), value x.2.1.val[k]! = roundKey .AES_128 kw k)
  · rintro ⟨it, rd, b⟩ ⟨he, hs1, hs, hb, hr⟩
    simp only at he hs1 hs hb hr ⊢
    unfold setup_key_128_loop0.body
    step with core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next_Usize_spec as ⟨o, it', ho⟩
    split_ifs at ho with h1 h2
    · obtain ⟨rfl, -⟩ := ho
      simp only [WP.spec_ok]
      intro k hk
      by_cases hx : it.exhausted
      · simp only [hx, ↓reduceIte] at hr; exact hr k (by omega)
      · have : it.end.val < it.start.val := by simpa [hx] using h1
        omega
    all_goals
      obtain ⟨rfl, hst', hen, hex⟩ := ho
      have hx : it.exhausted = false := by simpa using (not_or.mp h1).1
      simp only [hx, Bool.false_eq_true, ↓reduceIte] at hb hr
      step with sub_block_spec b as ⟨sub, hsub⟩
      step with rot_loop b sub it.start hs1 hs (value b) hsub as ⟨b1, hb1⟩
      step as ⟨a, ha⟩
      have hq : value b1 = roundKey .AES_128 kw it.start.val := by
        rw [hb1, hb]
        obtain ⟨n, hn⟩ : ∃ n, it.start.val = n + 1 := ⟨it.start.val - 1, by omega⟩
        rw [hn, Nat.add_sub_cancel, roundKey128_succ]
        simp only [roundKey, (lane32_mkfour _ _ _ _).2.2.2]
      have hn' : (if it'.exhausted then 11 else it'.start.val) = it.start.val + 1 := by
        rw [hex]; simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      have hs' : 1 ≤ it'.start.val ∧ it'.start.val ≤ 10 := by first | omega | (rw [hst']; omega)
      refine ⟨by rw [hen]; exact he, hs'.1, hs'.2, ?_, ?_, ?_⟩
      · rw [hn', Nat.add_sub_cancel]; exact hq
      · rw [hn']
        intro k hk
        rw [ha, Std.Array.set_val_eq, getElem!_set _ _ _ (by simp; omega)]
        split_ifs with h
        · rw [← h]; exact hq
        · exact hr k (by omega)
      · rw [hx, hex]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · refine ⟨he, hs1, hs, ?_, ?_⟩ <;> simp only [hx, Bool.false_eq_true, ↓reduceIte] <;> assumption

/-- A 16-byte key expands into the eleven FIPS 197 round keys for AES-128. -/
private theorem new_128 (key : Slice U8) (h : key.length = 16) :
    NohwKey.new key ⦃ r => KeyIs .AES_128 (seqNat8ToSeqNat32LE (key.val.map (·.bv))) r ⦄ := by
  simp only [NohwKey.new, word.ZERO, word.splat, bind_ok, Slice.len_val, h]
  have he : key.len = 16#usize := by scalar_tac
  simp only [core.array.TryFromSharedArraySlice.try_from, dite_eq_left he, bind_ok, core.result.Result.unwrap]
  let kw := seqNat8ToSeqNat32LE (key.val.map (·.bv))
  have h0 : loadBytes key.val = roundKey .AES_128 kw 0 := by
    simp only [roundKey, keyWord_key .AES_128 _ (show 0 < 4 by decide),
      keyWord_key .AES_128 _ (show 1 < 4 by decide), keyWord_key .AES_128 _ (show 2 < 4 by decide),
      keyWord_key .AES_128 _ (show 3 < 4 by decide), Nat.mul_zero, Nat.zero_add, kw, loadBytes]
    exact load_eq_mkfour _ (by rw [List.length_map]; exact h)
  simp only [setup_key_128, word.compact_block, bind_ok, Std.Array.from_val]
  step as ⟨a, ha⟩
  step as ⟨it, hs, he, hx⟩
  step with setup_key_128_loop_spec kw it a (Std.Array.make 1#usize [loadBytes key.val] (by simp))
    (by simp [he]) (by simp [hs]) (by simp [hs]) hx
    (by simp [value, hs, Std.Array.make, Std.Array.from_val, h0]) as ⟨rd, hr⟩
  · intro j hj
    have : j = 0 := by simp [hs] at hj; omega
    subst j
    simp [value, ha, Std.Array.make, Std.Array.from_val, h0, kw]
  · exact ⟨rfl, hr⟩

private theorem sub_last (v : Quad32) : lane32 (subBytes v) 3 = subWord (lane32 v 3) := by
  apply eq_of_wbyte_eq
  intro i hi
  rw [wbyte_lane32 _ _ (by omega), byte_subBytes _ (by omega),
    wbyte_subWord _ hi, wbyte_lane32 _ _ (by omega)]

private theorem inject_last (b v : Quad32) :
    xorPrefix (b ^^^ (v >>> 96)) = nextKey b (lane32 v 3) := by
  rw [← nextKey_eq]
  unfold xorPrefix ofLanes32 lane32
  bv_decide

/-- The second half of a 256-bit step omits RotWord and Rcon. -/
private theorem sub_loop (b sub : Compact) (u : Quad32) (hsub : value sub = subBytes u) :
    setup_key_256_loop0_loop1 { start := 0#usize, «end» := word.BLOCK_WORDS } b sub ⦃ r =>
      value r = nextKey (value b) (subWord (lane32 u 3)) ⦄ := by
  unfold setup_key_256_loop0_loop1
  apply loop.spec_decr_nat (fun x => 1 - x.1.start.val)
    (fun x => x.1.start.val ≤ 1 ∧ x.1.end.val = 1 ∧ (x.1.start.val = 0 → x.2 = b) ∧
      (x.1.start.val = 1 → value x.2 = nextKey (value b) (subWord (lane32 u 3))))
  · rintro ⟨it, st⟩ ⟨hs, he, h0, h1⟩
    simp only at hs he h0 h1 ⊢
    unfold setup_key_256_loop0_loop1.body
    by_cases hlt : it.start.val < it.end.val
    · have hz : it.start.val = 0 := by omega
      rw [h0 hz]
      step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      simp only [word.shift_right, _mm_srli_si128, show (12#i32).bv.toNat % 256 = 12 from rfl,
        Nat.reduceGT, ite_false, word.xor, _mm_xor_si128, propagate_eq, bind_ok]
      step as ⟨a, ha⟩
      have hen' : it'.end.val = 1 := by rw [hen, he]
      have hx' : x = value b := by rw [hx, ← getElem!_pos, hz]
      have hy' : y = subBytes u := by rw [hy, ← getElem!_pos, hz]; exact hsub
      refine ⟨by omega, hen', by intro; omega, ?_, by omega⟩
      intro _
      rw [value, ha, Std.Array.set_val_eq, getElem!_set _ _ _ (by simp [hz]), ite_eq_left hz,
        hx', hy', inject_last, sub_last]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      simpa only [WP.spec_ok] using h1 (by omega)
  · simp [word.BLOCK_WORDS]

/-- `setup_key_256`'s outer loop: from round keys `2 * (half - 1)` and the
one after, held in `block1` and `block2`, it writes the rest. -/
private theorem setup_key_256_loop_spec (kw : List (BitVec 32)) (iter : core.ops.range.Range Usize)
    (rd : Keys) (block1 block2 : Compact)
    (he : iter.end.val = 8) (hs1 : 1 ≤ iter.start.val) (hs : iter.start.val ≤ 8)
    (hb1 : value block1 = roundKey .AES_256 kw (2 * (iter.start.val - 1)))
    (hb2 : value block2 = roundKey .AES_256 kw (2 * (iter.start.val - 1) + 1))
    (hr : ∀ k < 2 * iter.start.val, value rd.val[k]! = roundKey .AES_256 kw k) :
    setup_key_256_loop0 iter rd block1 block2 ⦃ r => ∀ k ≤ 14, value r.val[k]! = roundKey .AES_256 kw k ⦄ := by
  unfold setup_key_256_loop0
  apply loop.spec_decr_nat (fun x => 8 - x.1.start.val)
    (fun x => x.1.end.val = 8 ∧ 1 ≤ x.1.start.val ∧ x.1.start.val ≤ 8 ∧
      value x.2.2.1 = roundKey .AES_256 kw (2 * (x.1.start.val - 1)) ∧
      value x.2.2.2 = roundKey .AES_256 kw (2 * (x.1.start.val - 1) + 1) ∧
      ∀ k < 2 * x.1.start.val, value x.2.1.val[k]! = roundKey .AES_256 kw k)
  · rintro ⟨it, rd, b1, b2⟩ ⟨he, hs1, hs, hb1, hb2, hr⟩
    simp only at he hs1 hs hb1 hb2 hr ⊢
    unfold setup_key_256_loop0.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst', hen⟩
      subst ho
      step as ⟨i, hi⟩
      step with sub_block_spec b2 as ⟨sub, hsub⟩
      rw [show setup_key_256_loop0_loop0 = setup_key_128_loop0_loop0 from rfl]
      step with rot_loop b1 sub it.start hs1 (by omega) (value b2) hsub as ⟨c1, hc1⟩
      obtain ⟨n, hn⟩ : ∃ n, it.start.val = n + 1 := ⟨it.start.val - 1, by omega⟩
      have hq1 : value c1 = roundKey .AES_256 kw (2 * it.start.val) := by
        rw [hc1, hb1, hb2, hn, Nat.add_sub_cancel,
          show 2 * (n + 1) = 2 * n + 2 by ring, roundKey256_even]
      step as ⟨x, back, hx, hback⟩
      split
      · rename_i h14
        have h14' : it.start.val = 7 := by
          have : i.val = 14 := by simp [h14]
          omega
        simp only [WP.spec_ok]
        intro k hk
        rw [hback, Std.Array.set_val_eq, getElem!_set _ _ _ (by simp; omega)]
        split_ifs with h
        · rw [← h, hi, hq1]
        · exact hr k (by omega)
      · rename_i h14
        have h14' : it.start.val ≠ 7 := by
          intro h; apply h14; apply UScalar.eq_of_val_eq; simp only [hi, h]; rfl
        step with sub_block_spec c1 as ⟨sub1, hsub1⟩
        step with sub_loop b2 sub1 (value c1) hsub1 as ⟨c2, hc2⟩
        have hq2 : value c2 = roundKey .AES_256 kw (2 * it.start.val + 1) := by
          rw [hc2, hb2, hq1, hn, Nat.add_sub_cancel, show 2 * (n + 1) + 1 = 2 * n + 3 by ring,
            show 2 * (n + 1) = 2 * n + 2 by ring, roundKey256_odd]
        step as ⟨i1, hi1⟩
        step as ⟨a, ha⟩
        have hen' : it'.end.val = it.end.val := by rw [hen]
        refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, by omega⟩
        · rw [hst', Nat.add_sub_cancel]; exact hq1
        · rw [hst', Nat.add_sub_cancel]; exact hq2
        · intro k hk
          rw [ha, hback, Std.Array.set_val_eq, Std.Array.set_val_eq, getElem!_set _ _ _ (by simp; omega),
            getElem!_set _ _ _ (by simp; omega)]
          split_ifs with h h'
          · rw [← h, hi1, hi, hq2]
          · rw [← h', hi, hq1]
          · exact hr k (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      intro k hk
      exact hr k (by omega)
  · exact ⟨he, hs1, hs, hb1, hb2, hr⟩

private def keyWords {n : Usize} (key : Std.Array U8 n) := seqNat8ToSeqNat32LE (key.val.map (·.bv))

private theorem compact_block_q (input : Std.Array U8 16#usize) :
    word.compact_block input ⦃ r => value r = loadBytes input.val ⦄ := by
  simp [word.compact_block, value, Std.Array.make, Std.Array.from_val]

/-- Block `q` of a key, as its words. -/
private theorem blockQ_words {n : Usize} (input : Std.Array U8 n) (a : Std.Array U8 16#usize) (q : Nat)
    (hq : 16 * q + 16 ≤ n.val) (h : ∀ i < 16, a.val[i]! = input.val[16 * q + i]!) :
    loadBytes a.val = mkfour (keyWords input)[4 * q]! (keyWords input)[4 * q + 1]! (keyWords input)[4 * q + 2]!
      (keyWords input)[4 * q + 3]! := by
  rw [loadBytes, keyWords]
  refine load_words _ _ q (by simp; omega) ?_
  intro i hi
  have hk : 16 * q + i < input.val.length := by simp; omega
  have hk' : i < a.val.length := by simp; omega
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_map,
    List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk']
  have := h i hi
  rw [getElem!_pos a.val i hk', getElem!_pos input.val (16 * q + i) hk] at this
  simp [this]

/-- `setup_key_256` writes the AES-256 key `input`'s round keys. -/
private theorem setup_key_256_spec (rd : Keys) (input : Std.Array U8 32#usize) :
    setup_key_256 rd input ⦃ r => ∀ k ≤ 14, value r.val[k]! = roundKey .AES_256 (keyWords input) k ⦄ := by
  set kw := keyWords input
  unfold setup_key_256
  step*
  have hsl : lo.len = 16#usize := by scalar_tac
  have hsl1 : hi.len = 16#usize := by scalar_tac
  simp only [core.array.TryFromSharedArraySlice.try_from, hsl, hsl1, ↓reduceDIte, core.result.Result.unwrap,
    bind_ok]
  step with compact_block_q as ⟨b1, hb1⟩
  step as ⟨a1, ha1⟩
  step with compact_block_q as ⟨b2, hb2⟩
  step as ⟨a2, ha2⟩
  have h0 : value b1 = roundKey .AES_256 kw 0 := by
    rw [hb1, blockQ_words input _ 0 (by simp) ?_]
    · simp only [roundKey, keyWord_key .AES_256 kw (show 0 < 8 by decide),
        keyWord_key .AES_256 kw (show 1 < 8 by decide), keyWord_key .AES_256 kw (show 2 < 8 by decide),
        keyWord_key .AES_256 kw (show 3 < 8 by decide), kw]
    · intro i h16
      simp [lo_post2, s_post, Array.to_slice, h16, List.getElem!_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by simp; omega)]; rfl
  have h1 : value b2 = roundKey .AES_256 kw 1 := by
    rw [hb2, blockQ_words input _ 1 (by simp) ?_]
    · simp only [roundKey, keyWord_key .AES_256 kw (show 4 < 8 by decide),
        keyWord_key .AES_256 kw (show 5 < 8 by decide), keyWord_key .AES_256 kw (show 6 < 8 by decide),
        keyWord_key .AES_256 kw (show 7 < 8 by decide), kw]
    · intro i h16
      simp [lo_post3, s_post, Array.to_slice, List.getElem!_eq_getElem?_getD]
  apply setup_key_256_loop_spec kw _ a2 b1 b2 (by simp) (by simp) (by simp) (by simpa using h0)
    (by simpa using h1)
  intro k hk
  have : k < 2 := by simpa using hk
  rw [ha2, ha1, Std.Array.set_val_eq, Std.Array.set_val_eq, getElem!_set _ _ _ (by simp),
    getElem!_set _ _ _ (by simp)]
  split_ifs with h h'
  · rw [← h]; exact h1
  · rw [← h']; exact h0
  · simp at h h'; omega

/-- A 32-byte key expands into the fifteen FIPS 197 round keys for AES-256. -/
private theorem new_256 (key : Slice U8) (h : key.length = 32) :
    NohwKey.new key ⦃ r => KeyIs .AES_256 (seqNat8ToSeqNat32LE (key.val.map (·.bv))) r ⦄ := by
  simp only [NohwKey.new, word.ZERO, word.splat, bind_ok, Slice.len_val, h]
  have he : key.len = 32#usize := by scalar_tac
  simp only [core.array.TryFromSharedArraySlice.try_from, dite_eq_left he, bind_ok, core.result.Result.unwrap]
  step with setup_key_256_spec as ⟨rd, hr⟩
  simp only [keyWords, Std.Array.from_val] at hr
  exact ⟨rfl, hr⟩

/-! ## AES-192

Each iteration expands twice by six words, writing three round keys.
The high half of the second register is empty at iteration boundaries.
-/

private theorem col2 : word.COL2 = ok (0xffffffff#128 <<< 64) := by
  unfold word.COL2
  simp only [lift, bind_ok]
  congr 1

private theorem col3 : word.COL3 = ok (0xffffffff#128 <<< 96) := by
  unfold word.COL3
  simp only [lift, bind_ok]
  congr 1

private theorem col01 : word.COL01 = ok 0xffffffffffffffff#128 := by
  unfold word.COL01
  simp only [lift, bind_ok]
  congr 1

private theorem rot_second (x : Quad32) :
    rotWord (lane32 (subBytes x) 1) = subWord (rotWord (lane32 x 1)) := by
  apply eq_of_wbyte_eq
  intro i hi
  rw [wbyte_rotWord _ hi, wbyte_lane32 _ _ (by omega), byte_subBytes _ (by omega),
    wbyte_subWord _ hi, wbyte_rotWord _ hi, wbyte_lane32 _ _ (by omega)]

private def stepA (a x sub : Quad32) (rc : BitVec 32) : Quad32 × Quad32 :=
  let t := x ||| ((a ^^^ (0#32 ++ 0#32 ++ 0#32 ++ rc)) <<< 64)
  let u := t ^^^ ((rotateKey sub <<< 32) &&& (0xffffffff#128 <<< 64))
  let v := u ^^^ ((u <<< 32) &&& (0xffffffff#128 <<< 96))
  (xorPrefix (((a >>> 64) ||| (v <<< 64)) ^^^ (v >>> 96)), v)

private theorem stepA_spec (a sub : Quad32) (x0 x1 rc : BitVec 32) :
    let N := nextKey a (rotWord (lane32 sub 1) ^^^ rc)
    stepA a (mkfour x0 x1 0 0) sub rc =
      (mkfour (lane32 N 2) (lane32 N 3) (x0 ^^^ lane32 N 3) (x1 ^^^ (x0 ^^^ lane32 N 3)),
        mkfour x0 x1 (lane32 N 0) (lane32 N 1)) := by
  dsimp only
  unfold stepA rotateKey rotWord nextKey xorPrefix mkfour ofLanes32 lane32
  apply Prod.ext <;> simp only <;> bv_decide

private def stepB (y x sub : Quad32) (rc : BitVec 32) : Quad32 × Quad32 :=
  let t := ((x >>> 64) ||| (y <<< 64)) ^^^ (0#32 ++ 0#32 ++ 0#32 ++ rc)
  let v := xorPrefix (t ^^^ (rotateKey sub >>> 96))
  let u := (y >>> 64) ^^^ (v >>> 96)
  ((u ^^^ (u <<< 32)) &&& 0xffffffffffffffff#128, v)

private theorem stepB_spec (y x sub : Quad32) (rc : BitVec 32) :
    let N := nextKey (mkfour (lane32 x 2) (lane32 x 3) (lane32 y 0) (lane32 y 1))
      (rotWord (lane32 sub 3) ^^^ rc)
    stepB y x sub rc = (mkfour (lane32 y 2 ^^^ lane32 N 3)
      (lane32 y 3 ^^^ (lane32 y 2 ^^^ lane32 N 3)) 0 0, N) := by
  dsimp only
  unfold stepB rotateKey rotWord nextKey xorPrefix mkfour ofLanes32 lane32
  apply Prod.ext <;> simp only <;> bv_decide

private theorem loopA (a b sub : Compact) (i : Usize) (hi : i.val < 4) :
    setup_key_192_loop0_loop0 { start := 0#usize, «end» := word.BLOCK_WORDS } a b i sub ⦃ r =>
      (value r.1, value r.2) = stepA (value a) (value b) (value sub) (aesRcon (2 * i.val)) ⦄ := by
  unfold setup_key_192_loop0_loop0
  apply loop.spec_decr_nat (fun x => 1 - x.1.start.val)
    (fun x => x.1.start.val ≤ 1 ∧ x.1.end.val = 1 ∧ (x.1.start.val = 0 → x.2 = (a, b)) ∧
      (x.1.start.val = 1 → (value x.2.1, value x.2.2) =
        stepA (value a) (value b) (value sub) (aesRcon (2 * i.val))))
  · rintro ⟨it, p, q⟩ ⟨hs, he, h0, h1⟩
    simp only at hs he h0 h1 ⊢
    unfold setup_key_192_loop0_loop0.body
    by_cases hlt : it.start.val < it.end.val
    · have hz : it.start.val = 0 := by omega
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h0 hz)
      step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      step as ⟨x, fx, hx, hfx⟩
      step as ⟨y, fy, hy, hfy⟩
      step as ⟨n, hn⟩
      step as ⟨rc, hrc⟩
      simp only [word.rcon_slice, core.convert.IntoFrom.into, I32.Insts.CoreConvertFromU8.from,
        _mm_set_epi32, word.xor, _mm_xor_si128, bind_ok]
      simp only [word.shift_left, _mm_slli_si128, show (8#i32).bv.toNat % 256 = 8 from rfl,
        Nat.reduceGT, ite_false, word.or, _mm_or_si128, bind_ok]
      step as ⟨z, hz'⟩
      simp only [rotate_eq, word.shift_right, _mm_srli_si128,
        show (4#i32).bv.toNat % 256 = 4 from rfl, show (8#i32).bv.toNat % 256 = 8 from rfl,
        show (12#i32).bv.toNat % 256 = 12 from rfl, Nat.reduceGT, ite_false, col2, col3,
        word.and, _mm_and_si128, propagate_eq, bind_ok, WP.spec_ok]
      have hen' : it'.end.val = 1 := by rw [hen, he]
      have hrc' : rc = RCON.val[2 * i.val]! := by rw [hrc, ← getElem!_pos, hn]
      have hx' : x = value p := by rw [hx, ← getElem!_pos, hz]
      have hy' : y = value q := by rw [hy, ← getElem!_pos, hz]
      have hz'' : z = value sub := by rw [hz', ← getElem!_pos, hz]
      refine ⟨by omega, hen', by intro; omega, ?_, by omega⟩
      intro _
      rw [value, value, hfx, hfy, Std.Array.set_val_eq, Std.Array.set_val_eq,
        getElem!_set _ _ _ (by simp [hz]), getElem!_set _ _ _ (by simp [hz]),
        ite_eq_left hz, ite_eq_left hz, hx', hy', hz'', hrc', ← rcon_eq (by omega)]
      rfl
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      simpa only [WP.spec_ok] using h1 (by omega)
  · simp [word.BLOCK_WORDS]

private theorem loopB (a b sub : Compact) (i : Usize) (hi : i.val < 4) :
    setup_key_192_loop0_loop1 { start := 0#usize, «end» := word.BLOCK_WORDS } a b i sub ⦃ r =>
      (value r.1, value r.2) = stepB (value a) (value b) (value sub) (aesRcon (2 * i.val + 1)) ⦄ := by
  unfold setup_key_192_loop0_loop1
  apply loop.spec_decr_nat (fun x => 1 - x.1.start.val)
    (fun x => x.1.start.val ≤ 1 ∧ x.1.end.val = 1 ∧ (x.1.start.val = 0 → x.2 = (a, b)) ∧
      (x.1.start.val = 1 → (value x.2.1, value x.2.2) =
        stepB (value a) (value b) (value sub) (aesRcon (2 * i.val + 1))))
  · rintro ⟨it, p, q⟩ ⟨hs, he, h0, h1⟩
    simp only at hs he h0 h1 ⊢
    unfold setup_key_192_loop0_loop1.body
    by_cases hlt : it.start.val < it.end.val
    · have hz : it.start.val = 0 := by omega
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h0 hz)
      step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      step as ⟨x, fx, hx, hfx⟩
      step as ⟨y, fy, hy, hfy⟩
      simp only [word.shift_left, word.shift_right, _mm_slli_si128, _mm_srli_si128,
        show (8#i32).bv.toNat % 256 = 8 from rfl, Nat.reduceGT, ite_false, word.or, _mm_or_si128, bind_ok]
      step as ⟨n, hn⟩
      step as ⟨m, hm⟩
      step as ⟨rc, hrc⟩
      simp only [word.rcon_slice, core.convert.IntoFrom.into, I32.Insts.CoreConvertFromU8.from,
        _mm_set_epi32, word.xor, _mm_xor_si128, bind_ok]
      step as ⟨z, hz'⟩
      simp only [rotate_eq, show (4#i32).bv.toNat % 256 = 4 from rfl,
        show (12#i32).bv.toNat % 256 = 12 from rfl, Nat.reduceGT, ite_false, col01,
        word.and, _mm_and_si128, propagate_eq, bind_ok, WP.spec_ok]
      have hen' : it'.end.val = 1 := by rw [hen, he]
      have hrc' : rc = RCON.val[2 * i.val + 1]! := by rw [hrc, ← getElem!_pos, hm, hn]
      have hx' : x = value p := by rw [hx, ← getElem!_pos, hz]
      have hy' : y = value q := by rw [hy, ← getElem!_pos, hz]
      have hz'' : z = value sub := by rw [hz', ← getElem!_pos, hz]
      refine ⟨by omega, hen', by intro; omega, ?_, by omega⟩
      intro _
      rw [value, value, hfx, hfy, Std.Array.set_val_eq, Std.Array.set_val_eq,
        getElem!_set _ _ _ (by simp [hz]), getElem!_set _ _ _ (by simp [hz]),
        ite_eq_left hz, ite_eq_left hz, hx', hy', hz'', hrc', ← rcon_eq (by omega)]
      rfl
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      simpa only [WP.spec_ok] using h1 (by omega)
  · simp [word.BLOCK_WORDS]

private theorem lane32_mkfour0 (w0 w1 w2 w3 : BitVec 32) : lane32 (mkfour w0 w1 w2 w3) 0 = w0 := (lane32_mkfour _ _ _ _).1
private theorem lane32_mkfour1 (w0 w1 w2 w3 : BitVec 32) : lane32 (mkfour w0 w1 w2 w3) 1 = w1 := (lane32_mkfour _ _ _ _).2.1
private theorem lane32_mkfour2 (w0 w1 w2 w3 : BitVec 32) : lane32 (mkfour w0 w1 w2 w3) 2 = w2 := (lane32_mkfour _ _ _ _).2.2.1
private theorem lane32_mkfour3 (w0 w1 w2 w3 : BitVec 32) : lane32 (mkfour w0 w1 w2 w3) 3 = w3 := (lane32_mkfour _ _ _ _).2.2.2

/-- `setup_key_192`'s loop: from words `12 * iter.start` to `12 * iter.start + 5`
of the schedule, held in `block1` and the first half of `block2`, it writes
the rest. -/
private theorem setup_key_192_loop_spec (kw : List (BitVec 32)) (iter : core.ops.range.Range Usize)
    (rd : Keys) (block1 block2 : Compact)
    (he : iter.end.val = 4) (hs : iter.start.val ≤ 4)
    (hb1 : value block1 = key192 kw (2 * iter.start.val))
    (hb2 : value block2 = mkfour (keyWord .AES_192 kw (6 * (2 * iter.start.val) + 4))
      (keyWord .AES_192 kw (6 * (2 * iter.start.val) + 5)) 0 0)
    (hr : ∀ k < 3 * iter.start.val + 1, value rd.val[k]! = roundKey .AES_192 kw k) :
    setup_key_192_loop0 iter rd block1 block2 ⦃ r => ∀ k ≤ 12, value r.val[k]! = roundKey .AES_192 kw k ⦄ := by
  unfold setup_key_192_loop0
  apply loop.spec_decr_nat (fun x => 4 - x.1.start.val)
    (fun x => x.1.end.val = 4 ∧ x.1.start.val ≤ 4 ∧
      value x.2.2.1 = key192 kw (2 * x.1.start.val) ∧
      value x.2.2.2 = mkfour (keyWord .AES_192 kw (6 * (2 * x.1.start.val) + 4))
        (keyWord .AES_192 kw (6 * (2 * x.1.start.val) + 5)) 0 0 ∧
      ∀ k < 3 * x.1.start.val + 1, value x.2.1.val[k]! = roundKey .AES_192 kw k)
  · rintro ⟨it, rd, B1, B2⟩ ⟨he, hs, hB1, hB2, hr⟩
    simp only at he hs hB1 hB2 hr ⊢
    unfold setup_key_192_loop0.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst', hen⟩
      subst ho
      set i := it.start.val with hi
      step with sub_block_spec B2 as ⟨sub, hsub⟩
      step with loopA B1 B2 sub it.start (by omega) as ⟨c1, c2, hc⟩
      rw [hsub, hB2, stepA_spec, rot_second, hB1, (lane32_mkfour _ _ _ _).2.1, ← key192_succ] at hc
      obtain ⟨hA1, hA2⟩ := Prod.mk.inj hc
      have k3 : lane32 (key192 kw (2 * i + 1)) 3 = keyWord .AES_192 kw (6 * (2 * i) + 9) := by
        rw [key192, (lane32_mkfour _ _ _ _).2.2.2, show 6 * (2 * i + 1) + 3 = 6 * (2 * i) + 9 by ring]
      have hq2 : value c2 = roundKey .AES_192 kw (3 * i + 1) := by
        rw [hA2, roundKey192_odd1]
      have hq1 : value c1 = roundKey .AES_192 kw (3 * i + 2) := by
        rw [hA1, roundKey192_odd2, k3,
          show 6 * (2 * i + 1) + 4 = 6 * (2 * i) + 10 by ring, show 6 * (2 * i + 1) + 5 = 6 * (2 * i) + 11 by ring,
          keyWord192_5, keyWord192_4]
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨rd1, hrd1⟩
      step as ⟨i3, hi3⟩
      step as ⟨rd2, hrd2⟩
      step with sub_block_spec c1 as ⟨sub1, hsub1⟩
      step with loopB c1 c2 sub1 it.start (by omega) as ⟨d1, d2, hd⟩
      rw [hsub1, stepB_spec, rot_sub, ← hi] at hd
      obtain ⟨hB1, hB2⟩ := Prod.mk.inj hd
      rw [← hB2] at hB1
      have hq3 : value d2 = key192 kw (2 * (i + 1)) := by
        rw [hB2, hq2, hq1, roundKey192_odd1, roundKey192_odd2, show 2 * (i + 1) = 2 * i + 1 + 1 by ring]
        conv_rhs => rw [key192_succ]
        simp only [key192, lane32_mkfour0, lane32_mkfour1, lane32_mkfour2, lane32_mkfour3]
      have hq4 : value d1 = mkfour (keyWord .AES_192 kw (6 * (2 * (i + 1)) + 4))
          (keyWord .AES_192 kw (6 * (2 * (i + 1)) + 5)) 0 0 := by
        rw [hB1, hq1, hq3, roundKey192_odd2]
        simp only [key192, lane32_mkfour2, lane32_mkfour3]
        rw [show 6 * (2 * (i + 1)) + 4 = 6 * (2 * i + 1) + 10 by ring,
          show 6 * (2 * (i + 1)) + 5 = 6 * (2 * i + 1) + 11 by ring,
          show 6 * (2 * (i + 1)) + 3 = 6 * (2 * i + 1) + 9 by ring, keyWord192_5, keyWord192_4]
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step as ⟨a, ha⟩
      have hen' : it'.end.val = it.end.val := by rw [hen]
      refine ⟨by omega, by omega, ?_, ?_, ?_, by omega⟩
      · rw [hst']; exact hq3
      · rw [hst']; exact hq4
      · intro k hk
        rw [ha, hrd2, hrd1, Std.Array.set_val_eq, Std.Array.set_val_eq, Std.Array.set_val_eq,
          getElem!_set _ _ _ (by simp; omega), getElem!_set _ _ _ (by simp; omega), getElem!_set _ _ _ (by simp; omega)]
        split_ifs with h h' h''
        · rw [← h, hi5, hi4, ← hi, hq3, show 3 * i + 3 = 3 * i + 3 from rfl, roundKey192_even,
            show 2 * (i + 1) = 2 * i + 2 by ring]
        · rw [← h', hi3, hi1, ← hi]; exact hq1
        · rw [← h'', hi2, hi1, ← hi]; exact hq2
        · exact hr k (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      intro k hk
      exact hr k (by omega)
  · exact ⟨he, hs, hb1, hb2, hr⟩

private theorem load_byte (l : List U8) {i : Nat} (hi : i < 16) :
    byte (loadBytes l) i = l[i]!.bv := by
  rw [loadBytes, byte_leBytesToQuad32 _ hi]
  simp [List.getElem!_eq_getElem?_getD]
  rfl

/-- `setup_key_192` writes the AES-192 key `input`'s round keys. -/
private theorem setup_key_192_spec (rd : Keys) (input : Std.Array U8 24#usize) :
    setup_key_192 rd input ⦃ r => ∀ k ≤ 12, value r.val[k]! = roundKey .AES_192 (keyWords input) k ⦄ := by
  set kw := keyWords input
  unfold setup_key_192
  step*
  have hsl : lo.len = 16#usize := by scalar_tac
  simp only [core.array.TryFromSharedArraySlice.try_from, hsl, ↓reduceDIte, core.result.Result.unwrap, bind_ok]
  step with compact_block_q as ⟨b1, hb1⟩
  step as ⟨a1, ha1⟩
  step*
  step with compact_block_q as ⟨b2, hb2⟩
  have hl : (input.val.map (·.bv)).length = 24 := by simp
  have h0 : value b1 = key192 kw 0 := by
    rw [hb1, blockQ_words input _ 0 (by simp) ?_]
    · simp only [key192, keyWord_key .AES_192 kw (show 0 < 6 by decide),
        keyWord_key .AES_192 kw (show 1 < 6 by decide), keyWord_key .AES_192 kw (show 2 < 6 by decide),
        keyWord_key .AES_192 kw (show 3 < 6 by decide), kw]
    · intro i h16
      simp [lo_post2, s_post, Array.to_slice, h16, List.getElem!_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by simp; omega)]; rfl
  have h2 : value b2 = mkfour (keyWord .AES_192 kw (6 * (2 * 0) + 4)) (keyWord .AES_192 kw (6 * (2 * 0) + 5)) 0 0 := by
    rw [hb2, keyWord_key .AES_192 kw (show 6 * (2 * 0) + 4 < 6 by decide),
      keyWord_key .AES_192 kw (show 6 * (2 * 0) + 5 < 6 by decide)]
    apply eq_of_byte_eq; intro m hm
    rw [load_byte _ hm, byte_mkfour _ _ _ _ hm, s1_post2, s2_post]
    have hhl : hi.val.length = 8 := by simp [lo_post3, s_post, Array.to_slice]
    by_cases h8 : m < 8
    · rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by simp; omega⟩]
      have hb : m % 4 < 4 := Nat.mod_lt _ (by decide)
      rw [show (if m < 4 then (kw[6 * (2 * 0) + 4]!) else if m < 8 then kw[6 * (2 * 0) + 5]! else if m < 12 then 0 else 0)
          = kw[4 + m / 4]! by split_ifs <;> first | omega | (congr 1; omega)]
      rw [show kw = seqNat8ToSeqNat32LE (input.val.map (·.bv)) from rfl,
        wbyte_seqNat8ToSeqNat32LE _ (by rw [hl]; omega) hb, lo_post3, s_post]
      simp [Array.to_slice, List.getElem!_eq_getElem?_getD]
      rw [show 4 * (4 + m / 4) + m % 4 = 16 + m by omega]
      rfl
    · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega)]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      simp [Std.Array.repeat_val, hm, wbyte]
      interval_cases m <;> rfl
  apply setup_key_192_loop_spec kw _ a1 b1 b2 (by simp) (by simp) (by simpa using h0) (by simpa using h2)
  intro k hk
  have : k = 0 := by simpa using hk
  subst this
  rw [ha1, Std.Array.set_val_eq, getElem!_set _ _ _ (by simp), ite_eq_left (show (0#usize).val = 0 from rfl), h0,
    roundKey192_zero]

/-- A 24-byte key expands into the thirteen FIPS 197 round keys for AES-192. -/
private theorem new_192 (key : Slice U8) (h : key.length = 24) :
    NohwKey.new key ⦃ r => KeyIs .AES_192 (seqNat8ToSeqNat32LE (key.val.map (·.bv))) r ⦄ := by
  simp only [NohwKey.new, word.ZERO, word.splat, bind_ok, Slice.len_val, h]
  have he : key.len = 24#usize := by scalar_tac
  simp only [core.array.TryFromSharedArraySlice.try_from, dite_eq_left he, bind_ok, core.result.Result.unwrap]
  step with setup_key_192_spec as ⟨rd, hr⟩
  simp only [keyWords, Std.Array.from_val] at hr
  exact ⟨rfl, hr⟩

/-- The SSE2 expansion yields all the compact FIPS 197 round keys. -/
theorem new_spec (alg : Algorithm) (key : Slice U8) (h : key.length = 4 * nk alg) :
    NohwKey.new key ⦃ r => KeyIs alg (seqNat8ToSeqNat32LE (key.val.map (·.bv))) r ⦄ := by
  cases alg
  · exact new_128 key h
  · exact new_192 key h
  · exact new_256 key h

end rind.x86_64.low.x86_64.aes_nohw
