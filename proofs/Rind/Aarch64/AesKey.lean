module
public import Rind.Aarch64.CipherBytes
public import Rind.Aarch64.Aes.Funs
public import Rind.Aes
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

/-!
# AArch64 AES key expansion and block cipher

`Rind.Aarch64.Neon` models the NEON intrinsics they call. The key expansions
compute FIPS 197's round keys as Vale's AES spec lays them out, and the block
ciphers Vale's `eval_cipher`, as `Rind.X86_64.AesKey` proves of AES-NI's:
`AESE` XORs the round key before its `SubBytes` and `ShiftRows`, where
`AESENC` XORs it after `MixColumns`, so the two run the same rounds grouped
differently. The same holds of AES-128's, AES-192's, and AES-256's, and of the
decryption schedule, which `AESD` and `AESIMC` run as FIPS 197's equivalent
inverse cipher, `Rind.AesInverse`, groups `AESDEC`'s rounds.
-/

namespace rind.aarch64
open rind.aarch64.aes

/-! ## Vectors as bytes -/

theorem load_eq (b : Std.Array Std.U8 16#usize) : low.aarch64.aes.load b = ok (loadBytes b.val) := by
  simp only [low.aarch64.aes.load, lift, core.num.U128.from_le_bytes, bind_ok,
    core.core_arch.arm_shared.neon.generated.vreinterpretq_u8_p128, loadBytes, leBytesToQuad32]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

theorem store_eq (v : BitVec 128) : low.aarch64.aes.store v = ok (storeBytes v) := by
  simp only [low.aarch64.aes.store, core.core_arch.arm_shared.neon.generated.vreinterpretq_p128_u8, bind_ok,
    core.num.U128.to_le_bytes, storeBytes, toLEBytes_eq]

theorem zero_eq : low.aarch64.aes.zero = ok 0 := by
  simp only [low.aarch64.aes.zero, core.core_arch.arm_shared.neon.generated.vdupq_n_u8]
  congr 1

/-- `EXT` of a zero vector and `t`: `t` shifted up by `16 - n` bytes. -/
theorem ext_zero (t : BitVec 128) (n : Nat) (hn : n < 16) :
    ((t ++ (0 : BitVec 128)) >>> (8 * n)).setWidth 128 = t <<< (8 * (16 - n)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_append, BitVec.getLsbD_shiftLeft]
  by_cases h : 8 * n + i < 128
  · simp [h, show i < 8 * (16 - n) by omega]
  · simp [h, show ¬ i < 8 * (16 - n) by omega]
    congr 1; omega

theorem xor_prefix_eq (t : BitVec 128) : low.aarch64.aes.xor_prefix t = ok (xorPrefix t) := by
  have e12 : (12#i32).bv.toNat % 16 = 12 := by decide
  have e8 : (8#i32).bv.toNat % 16 = 8 := by decide
  simp only [low.aarch64.aes.xor_prefix, zero_eq, core.core_arch.arm_shared.neon.generated.vextq_u8,
    core.core_arch.arm_shared.neon.generated.veorq_u8, bind_ok, e12, e8, ext_zero _ 12 (by omega),
    ext_zero _ 8 (by omega), Nat.reduceMul, Nat.reduceSub, xorPrefix]

/-- `SubBytes` and `ShiftRows` of four equal words, as `AESE` with a zero key
runs them: `SubWord` of each. -/
theorem shiftRows_subBytes_dup (w : BitVec 32) :
    shiftRows (subBytes (ofLanes32 fun _ => w)) = ofLanes32 fun _ => subWord w := by
  rw [← subBytes_shiftRows, subBytes_shiftRows_dup]

/-- `sub_rot_word`'s value: `SubWord(RotWord(w3)) ^ rcon` in each word, where
`w3` is `t`'s last. -/
def subRotWord (t : BitVec 128) (rcon : Std.U32) : BitVec 128 :=
  ofLanes32 fun _ => subWord (rotWord (lane32 t 3)) ^^^ rcon.bv

theorem sub_rot_word_eq (t : BitVec 128) (rcon : Std.U32) :
    low.aarch64.aes.sub_rot_word t rcon = ok (subRotWord t rcon) := by
  simp only [low.aarch64.aes.sub_rot_word, load_eq, zero_eq, low.aarch64.aes.sub_rot_word.ROT_WORD_3,
    core.core_arch.aarch64.neon.generated.vqtbl1q_u8, core.core_arch.arm_shared.neon.generated.vaeseq_u8,
    core.core_arch.arm_shared.neon.generated.vdupq_n_u32,
    core.core_arch.arm_shared.neon.generated.vreinterpretq_u8_u32,
    core.core_arch.arm_shared.neon.generated.veorq_u8, bind_ok, subRotWord]
  congr 1
  apply eq_of_byte_eq
  intro i hi
  interval_cases i <;>
    simp (config := { decide := true }) [loadBytes, Std.Array.make_val, byte_xor, byte_ofLanes32,
      byte_subBytes, byte_shiftRows, byte_ofBytes, byte_leBytesToQuad32, wbyte_xor, wbyte_subWord,
      wbyte_rotWord, wbyte_lane32]

theorem rcon_eq {r : Nat} (hr : r < 10) : aesRcon r = (low.aarch64.aes.RCON.val[r]!).bv := by
  interval_cases r <;> (unfold low.aarch64.aes.RCON; decide)

private theorem store_key_eq (v : BitVec 128) : low.aarch64.aes.store v = ok (bytesOf v) :=
  store_eq v

/-- AES-128's round key after round key `s`. -/
theorem aes128_next (kw : List (BitVec 32)) {s : Nat} (hs : s < 10) :
    xorPrefix (roundKey .AES_128 kw s) ^^^ subRotWord (roundKey .AES_128 kw s) low.aarch64.aes.RCON.val[s]! =
      roundKey .AES_128 kw (s + 1) := by
  rw [subRotWord, nextKey_eq, roundKey128_succ, rcon_eq hs]
  simp only [roundKey, (lane32_mkfour _ _ _ _).2.2.2]

/-- `aes128_expand`'s loop: from round key `iter.start`, held in `t` and
`out`, it writes the rest. -/
theorem aes128_loop_spec (kw : List (BitVec 32)) (iter : core.ops.range.Range Usize)
    (t : core.core_arch.arm_shared.neon.uint8x16_t) (out : Std.Array (Std.Array Std.U8 16#usize) 11#usize)
    (hs : iter.start.val ≤ 10) (he : iter.end.val = 10) (ht : t = roundKey .AES_128 kw iter.start.val)
    (ho : ∀ r ≤ iter.start.val, out.val[r]! = bytesOf (roundKey .AES_128 kw r)) :
    low.aarch64.aes.aes128_expand_loop iter t out ⦃ rk => ∀ r < 11, rk.val[r]! = bytesOf (roundKey .AES_128 kw r) ⦄ := by
  unfold low.aarch64.aes.aes128_expand_loop
  apply loop.spec_decr_nat (fun x => 10 - x.1.start.val)
    (fun x => x.1.start.val ≤ 10 ∧ x.1.end.val = 10 ∧ x.2.1 = roundKey .AES_128 kw x.1.start.val ∧
      ∀ r ≤ x.1.start.val, x.2.2.val[r]! = bytesOf (roundKey .AES_128 kw r))
  · rintro ⟨it, t, out⟩ ⟨hs, he, ht, ho⟩
    simp only at hs he ht ho ⊢
    unfold low.aarch64.aes.aes128_expand_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho', hst, hen⟩
      subst ho'
      simp only [store_key_eq, xor_prefix_eq, sub_rot_word_eq, core.core_arch.arm_shared.neon.generated.veorq_u8, bind_ok]
      step*
      have hi1 : i1 = low.aarch64.aes.RCON.val[it.start.val]! := by
        rw [i1_post]; exact (getElem!_pos _ _ _).symm
      refine ⟨by omega, by rw [hen]; exact he, ?_, ?_, by omega⟩
      · rw [hst, ht, hi1]; exact aes128_next kw (by omega)
      · intro r hr
        rw [a1_post, Std.Array.set_val_eq, getElem!_set _ _ _ (by simp; omega), i2_post]
        split_ifs with h
        · rw [← h, ht, hi1, aes128_next kw (by omega)]
        · exact ho r (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      simp only [WP.spec_ok]
      intro r hr
      exact ho r (by omega)
  · exact ⟨hs, he, ht, ho⟩

/-- The AES-128 key `key` expands to FIPS 197's round keys, each its 16 bytes in order. -/
@[step]
theorem aes128_expand_spec (key : Std.Array Std.U8 16#usize)
    (out : Std.Array (Std.Array Std.U8 16#usize) 11#usize) :
    low.aarch64.aes.aes128_expand key out ⦃ rk =>
      rk.val = (keyToRoundKeys .AES_128 (seqNat8ToSeqNat32LE (key.val.map (·.bv)))).map bytesOf ⦄ := by
  set kw := seqNat8ToSeqNat32LE (key.val.map (·.bv))
  have hl : (key.val.map (·.bv)).length = 16 := by simp
  have h0 : loadBytes key.val = roundKey .AES_128 kw 0 := by
    simp only [roundKey, keyWord_key .AES_128 kw (show 0 < 4 by decide),
      keyWord_key .AES_128 kw (show 1 < 4 by decide), keyWord_key .AES_128 kw (show 2 < 4 by decide),
      keyWord_key .AES_128 kw (show 3 < 4 by decide), Nat.mul_zero, Nat.zero_add]
    exact load_eq_mkfour _ hl
  unfold low.aarch64.aes.aes128_expand
  simp only [load_eq, bind_ok]
  apply WP.spec_mono (aes128_loop_spec kw { start := 0#usize, «end» := 10#usize } _ _ (by simp) (by simp) (by simpa using h0)
    (by
      intro r hr
      have hr0 : r = 0 := by simpa using hr
      simp [hr0, ← h0]))
  intro rk hrk
  rw [keyToRoundKeys_eq, List.map_map]
  exact eq_range_map _ _ (by simp [nr]) hrk

/-! ## AES-256 -/

/-- AES-256's even round key after round keys `2 * s` and `2 * s + 1`. -/
theorem aes256_next_even (kw : List (BitVec 32)) {s : Nat} (hs : s < 7) :
    xorPrefix (roundKey .AES_256 kw (2 * s)) ^^^
        subRotWord (roundKey .AES_256 kw (2 * s + 1)) low.aarch64.aes.RCON.val[s]! =
      roundKey .AES_256 kw (2 * s + 2) := by
  rw [subRotWord, nextKey_eq, roundKey256_even, rcon_eq (by omega)]

/-- `aes256_expand`'s loop: from round keys `2 * iter.start` and the next,
held in `a`, `b`, and `out`, it writes the rest. -/
theorem aes256_loop_spec (kw : List (BitVec 32)) (iter : core.ops.range.Range Usize)
    (a b : core.core_arch.arm_shared.neon.uint8x16_t) (out : Std.Array (Std.Array Std.U8 16#usize) 15#usize)
    (hs : iter.start.val ≤ 6) (he : iter.end.val = 7) (ha : a = roundKey .AES_256 kw (2 * iter.start.val))
    (hb : b = roundKey .AES_256 kw (2 * iter.start.val + 1))
    (ho : ∀ r ≤ 2 * iter.start.val + 1, out.val[r]! = bytesOf (roundKey .AES_256 kw r)) :
    low.aarch64.aes.aes256_expand_loop iter a b out ⦃ rk => ∀ r < 15, rk.val[r]! = bytesOf (roundKey .AES_256 kw r) ⦄ := by
  unfold low.aarch64.aes.aes256_expand_loop
  apply loop.spec_decr_nat (fun x => 7 - x.1.start.val)
    (fun x => x.1.start.val ≤ 6 ∧ x.1.end.val = 7 ∧ x.2.1 = roundKey .AES_256 kw (2 * x.1.start.val) ∧
      x.2.2.1 = roundKey .AES_256 kw (2 * x.1.start.val + 1) ∧
      ∀ r ≤ 2 * x.1.start.val + 1, x.2.2.2.val[r]! = bytesOf (roundKey .AES_256 kw r))
  · rintro ⟨it, a, b, out⟩ ⟨hs, he, ha, hb, ho⟩
    simp only at hs he ha hb ho ⊢
    unfold low.aarch64.aes.aes256_expand_loop.body
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho', hst, hen⟩
    subst ho'
    have e3 : (3#i32).bv.toNat % 4 = 3 := by decide
    simp only [store_key_eq, xor_prefix_eq, sub_rot_word_eq, core.core_arch.arm_shared.neon.generated.veorq_u8, bind_ok,
      zero_eq, core.core_arch.arm_shared.neon.generated.vreinterpretq_u32_u8,
      core.core_arch.arm_shared.neon.generated.vreinterpretq_u8_u32,
      core.core_arch.arm_shared.neon.generated.vdupq_laneq_u32, e3,
      core.core_arch.arm_shared.neon.generated.vaeseq_u8,
      show ∀ x : BitVec 128, x ^^^ (0 : BitVec 128) = x from fun x => BitVec.xor_zero, shiftRows_subBytes_dup,
      nextKey_eq]
    step*
    all_goals
      have hi1 : i1 = low.aarch64.aes.RCON.val[it.start.val]! := by
        rw [i1_post]; exact (getElem!_pos _ _ _).symm
      have ha1 : xorPrefix a ^^^ subRotWord b i1 = roundKey .AES_256 kw (2 * it.start.val + 2) := by
        rw [ha, hb, hi1]; exact aes256_next_even kw (by omega)
    case h1 =>
      have hs6 : it.start.val = 6 := by rw [‹it.start = 6#usize›]; rfl
      intro r hr
      rw [index_mut_back_post, Std.Array.set_val_eq, getElem!_set _ _ _ (by simp; omega), i3_post, i2_post]
      split_ifs with h
      · rw [← h, ha1]
      · exact ho r (by omega)
    have hs6 : it.start.val ≠ 6 := fun h => ‹¬it.start = 6#usize› (UScalar.eq_of_val_eq (by rw [h]; rfl))
    have hb1 : nextKey b (subWord (lane32 (xorPrefix a ^^^ subRotWord b i1) 3)) =
        roundKey .AES_256 kw (2 * it.start.val + 3) := by
      rw [ha1, hb, roundKey256_odd]
    refine ⟨by omega, by rw [hen]; exact he, ?_, ?_, ?_, by omega⟩
    · rw [hst, ha1, show 2 * (it.start.val + 1) = 2 * it.start.val + 2 by omega]
    · rw [hst, hb1, show 2 * (it.start.val + 1) + 1 = 2 * it.start.val + 3 by omega]
    · intro r hr
      rw [a4_post, Std.Array.set_val_eq, getElem!_set _ _ _ (by simp; omega), index_mut_back_post,
        Std.Array.set_val_eq, getElem!_set _ _ _ (by simp; omega), i4_post, i3_post, i2_post]
      split_ifs with h h'
      · rw [← h, hb1]
      · rw [← h', ha1]
      · exact ho r (by omega)
  · exact ⟨hs, he, ha, hb, ho⟩

/-- The AES-256 key `key` expands to FIPS 197's round keys, each its 16 bytes in order. -/
@[step]
theorem aes256_expand_spec (key : Std.Array Std.U8 32#usize)
    (out : Std.Array (Std.Array Std.U8 16#usize) 15#usize) :
    low.aarch64.aes.aes256_expand key out ⦃ rk =>
      rk.val = (keyToRoundKeys .AES_256 (seqNat8ToSeqNat32LE (key.val.map (·.bv)))).map bytesOf ⦄ := by
  set l := key.val.map (·.bv)
  set kw := seqNat8ToSeqNat32LE l
  have hl : l.length = 32 := by simp [l]
  unfold low.aarch64.aes.aes256_expand
  step*
  have hsl : s.len = 16#usize := by scalar_tac
  simp only [core.array.TryFromSharedArraySlice.try_from, hsl, ↓reduceDIte, core.result.Result.unwrap,
    bind_ok, load_eq]
  step*
  have hsl1 : s1.len = 16#usize := by scalar_tac
  simp only [store_key_eq, hsl1, ↓reduceDIte, bind_ok, Std.Array.from_val]
  step*
  have hkl : key.val.length = 32 := by simp
  have h0 : loadBytes s.val = roundKey .AES_256 kw 0 := by
    simp only [roundKey, keyWord_key .AES_256 kw (show 0 < 8 by decide),
      keyWord_key .AES_256 kw (show 1 < 8 by decide), keyWord_key .AES_256 kw (show 2 < 8 by decide),
      keyWord_key .AES_256 kw (show 3 < 8 by decide), Nat.mul_zero, Nat.zero_add, loadBytes]
    refine load_words l _ 0 (by omega) ?_
    intro i hi
    have hk : i < key.val.length := by omega
    simp [l, s_post, List.slice, List.getElem!_eq_getElem?_getD, hi, List.getElem?_eq_getElem hk]
  have h1 : loadBytes s1.val = roundKey .AES_256 kw 1 := by
    simp only [roundKey, keyWord_key .AES_256 kw (show 4 < 8 by decide),
      keyWord_key .AES_256 kw (show 5 < 8 by decide), keyWord_key .AES_256 kw (show 6 < 8 by decide),
      keyWord_key .AES_256 kw (show 7 < 8 by decide), Nat.mul_one, loadBytes]
    refine load_words l _ 1 (by omega) ?_
    intro i hi
    simp [l, s1_post, List.getElem!_eq_getElem?_getD, List.getElem?_drop]
  apply WP.spec_mono (aes256_loop_spec kw { start := 0#usize, «end» := 7#usize } _ _ _ (by simp) (by simp) (by simpa using h0) (by simpa using h1)
    (by intro r hr; rw [a5_post, Std.Array.set_val_eq, getElem!_set _ _ _ (by simp), Std.Array.repeat_val]
        have hr' : r ≤ 1 := by simpa using hr
        split_ifs with h
        · rw [← show (1#usize : Usize).val = 1 from rfl] at h1; rw [← h, h1]
        · have hr0 : r = 0 := by simp at h; omega
          subst r; simp [h0]))
  intro rk hrk
  rw [keyToRoundKeys_eq, List.map_map]
  exact eq_range_map _ _ (by simp [nr]) hrk

/-! ## AES-192 -/

/-- `aes192_expand`'s `TBL` indices: RotWord of word 1 in each word. -/
def rotWord1 : BitVec 128 := loadBytes low.aarch64.aes.aes192_expand.ROT_WORD_1.val

/-- A step's first four words, whose first takes `RotWord`, `SubWord`, and the
round constant of `b`'s word 1. -/
theorem rot_step1 (a b : BitVec 128) (rcon : Std.U32) :
    xorPrefix a ^^^ (shiftRows (subBytes (ofBytes fun i =>
      if (byte rotWord1 i).toNat < 16 then byte b (byte rotWord1 i).toNat else 0)) ^^^
        ofLanes32 fun _ => rcon.bv) = nextKey a (subWord (rotWord (lane32 b 1)) ^^^ rcon.bv) := by
  apply eq_of_byte_eq
  intro i hi
  interval_cases i <;>
    simp (config := { decide := true }) [rotWord1, loadBytes, low.aarch64.aes.aes192_expand.ROT_WORD_1,
      Std.Array.make_val, xorPrefix, byte_xor, byte_shl, byte_ofLanes32, byte_subBytes, byte_shiftRows,
      byte_ofBytes, byte_leBytesToQuad32, nextKey, byte_mkfour, wbyte_xor, wbyte_subWord, wbyte_rotWord,
      wbyte_lane32, BitVec.xor_assoc]

/-- `aes192_expand`'s loop: from step `iter.start`, with the step before's
words in `a` and `b`'s low half, and the round keys they complete in `out`, it
writes the rest. -/
theorem aes192_loop_spec (kw : List (BitVec 32)) (iter : core.ops.range.Range Usize)
    (a b m : core.core_arch.arm_shared.neon.uint8x16_t)
    (out : Std.Array (Std.Array Std.U8 16#usize) 13#usize)
    (hs1 : 1 ≤ iter.start.val) (hs : iter.start.val ≤ 8) (he : iter.end.val = 9) (hm : m = rotWord1)
    (ha : a = key192 kw (iter.start.val - 1))
    (hb0 : lane32 b 0 = keyWord .AES_192 kw (6 * (iter.start.val - 1) + 4))
    (hb1 : lane32 b 1 = keyWord .AES_192 kw (6 * (iter.start.val - 1) + 5))
    (ho : ∀ r, 4 * r + 4 ≤ 6 * iter.start.val → out.val[r]! = bytesOf (roundKey .AES_192 kw r)) :
    low.aarch64.aes.aes192_expand_loop iter a b m out ⦃ rk => ∀ r < 13, rk.val[r]! = bytesOf (roundKey .AES_192 kw r) ⦄ := by
  unfold low.aarch64.aes.aes192_expand_loop
  apply loop.spec_decr_nat (fun x => 9 - x.1.start.val)
    (fun x => 1 ≤ x.1.start.val ∧ x.1.start.val ≤ 8 ∧ x.1.end.val = 9 ∧
      x.2.1 = key192 kw (x.1.start.val - 1) ∧
      lane32 x.2.2.1 0 = keyWord .AES_192 kw (6 * (x.1.start.val - 1) + 4) ∧
      lane32 x.2.2.1 1 = keyWord .AES_192 kw (6 * (x.1.start.val - 1) + 5) ∧
      ∀ r, 4 * r + 4 ≤ 6 * x.1.start.val → x.2.2.2.val[r]! = bytesOf (roundKey .AES_192 kw r))
  · rintro ⟨it, a, b, out⟩ ⟨hs1, hs, he, ha, hb0, hb1, ho⟩
    simp only at hs1 hs he ha hb0 hb1 ho ⊢
    unfold low.aarch64.aes.aes192_expand_loop.body
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho', hst, hen⟩
    subst ho' hm
    have e3 : (3#i32).bv.toNat % 4 = 3 := by decide
    have e8 : (8#i32).bv.toNat % 16 = 8 := by decide
    have e12 : (12#i32).bv.toNat % 16 = 12 := by decide
    simp only [store_key_eq, xor_prefix_eq, core.core_arch.arm_shared.neon.generated.veorq_u8, bind_ok, zero_eq,
      core.core_arch.aarch64.neon.generated.vqtbl1q_u8, core.core_arch.arm_shared.neon.generated.vaeseq_u8,
      core.core_arch.arm_shared.neon.generated.vdupq_n_u32,
      core.core_arch.arm_shared.neon.generated.vreinterpretq_u8_u32,
      core.core_arch.arm_shared.neon.generated.vreinterpretq_u32_u8,
      core.core_arch.arm_shared.neon.generated.vreinterpretq_u8_u64,
      core.core_arch.arm_shared.neon.generated.vreinterpretq_u64_u8,
      core.core_arch.aarch64.neon.generated.vzip1q_u64, core.core_arch.arm_shared.neon.generated.vextq_u8,
      core.core_arch.arm_shared.neon.generated.vdupq_laneq_u32, e3, e8, e12, ext_zero _ 12 (by omega),
      Nat.reduceMul, Nat.reduceSub, show ∀ x : BitVec 128, x ^^^ (0 : BitVec 128) = x from fun x => BitVec.xor_zero,
      rot_step1, zip_lo, ext_hi]
    step*
    have hi1 : i1 = low.aarch64.aes.RCON.val[it.start.val - 1]! := by
      rw [i1_post, ← i_post]; exact (getElem!_pos _ _ _).symm
    have hA : nextKey a (subWord (rotWord (lane32 b 1)) ^^^ i1.bv) = key192 kw it.start.val := by
      rw [hi1, ← rcon_eq (by omega), ha, hb1, ← key192_succ, Nat.sub_add_cancel hs1]
    simp only [hA]
    by_cases hp : it.start.val % 2 = 1
    · obtain ⟨k, hk⟩ : ∃ k, it.start.val = 2 * k + 1 := ⟨it.start.val / 2, by omega⟩
      have h2 : i2 = 1#usize := UScalar.eq_of_val_eq (by rw [i2_post, hp]; rfl)
      have h8 : it.start ≠ 8#usize := fun h => by
        have := congrArg UScalar.val h; simp at this; omega
      have hj : it.start.val - 1 = 2 * k := by omega
      rw [hj] at hb0 hb1
      simp only [h2, h8, ite_true, ite_false]
      step*
      have hb := key192_b kw (2 * k) b hb0 hb1
      have hx1 : x.val = 3 * k + 1 := by omega
      have hx2 : i5.val = 3 * k + 2 := by omega
      rw [hk] at a3_post out1_post
      rw [hst, hk]
      refine ⟨by omega, by omega, by rw [hen]; exact he, by simp, ?_, ?_, ?_, by omega⟩
      · rw [show 2 * k + 1 + 1 - 1 = 2 * k + 1 by omega]; exact hb.1
      · rw [show 2 * k + 1 + 1 - 1 = 2 * k + 1 by omega]; exact hb.2
      · intro r hr
        rw [a3_post, Std.Array.set_val_eq, getElem!_set _ _ _ (by simp; omega), out1_post, Std.Array.set_val_eq,
          getElem!_set _ _ _ (by simp; omega)]
        split_ifs with h h'
        · rw [← h, hx2, roundKey192_odd2, hb.1, hb.2]
        · rw [← h', hx1, roundKey192_odd1, hb0, hb1]
        · exact ho r (by omega)
    · obtain ⟨k, hk⟩ : ∃ k, it.start.val = 2 * k + 2 := ⟨it.start.val / 2 - 1, by omega⟩
      have h2 : i2 ≠ 1#usize := fun h => by
        have := congrArg UScalar.val h; simp at this; omega
      simp only [h2, ite_false]
      step*
      all_goals
        have hx : x.val = 3 * k + 3 := by omega
        rw [hk] at out1_post
      case h1 =>
        have hk3 : k = 3 := by
          have := congrArg UScalar.val ‹it.start = 8#usize›; simp at this; omega
        intro r hr
        rw [out1_post, Std.Array.set_val_eq, getElem!_set _ _ _ (by simp; omega)]
        split_ifs with h
        · rw [← h, hx, roundKey192_even]
        · exact ho r (by omega)
      have h8 : it.start.val ≠ 8 := fun h => ‹¬it.start = 8#usize› (UScalar.eq_of_val_eq (by rw [h]; rfl))
      have hj : it.start.val - 1 = 2 * k + 1 := by omega
      rw [hj] at hb0 hb1
      have hb := key192_b kw (2 * k + 1) b hb0 hb1
      rw [hst, hk]
      refine ⟨by omega, by omega, by rw [hen]; exact he, by simp, ?_, ?_, ?_, by omega⟩
      · rw [show 2 * k + 2 + 1 - 1 = 2 * k + 1 + 1 by omega]; exact hb.1
      · rw [show 2 * k + 2 + 1 - 1 = 2 * k + 1 + 1 by omega]; exact hb.2
      · intro r hr
        rw [out1_post, Std.Array.set_val_eq, getElem!_set _ _ _ (by simp; omega)]
        split_ifs with h
        · rw [← h, hx, roundKey192_even]
        · exact ho r (by omega)
  · exact ⟨hs1, hs, he, ha, hb0, hb1, ho⟩

/-- A `u64` read little-endian, widened to a vector: its bytes, the first lowest. -/
theorem load64_eq (a : Std.Array Std.U8 8#usize) :
    (core.convert.num.FromU128U64.from (core.num.U64.from_le_bytes a)).bv = loadBytes a.val := by
  simp only [loadBytes, leBytesToQuad32, core.convert.num.FromU128U64.from_bv_eq, core.num.U64.from_le_bytes]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

/-- The AES-192 key `key` expands to FIPS 197's round keys, each its 16 bytes in order. -/
@[step]
theorem aes192_expand_spec (key : Std.Array Std.U8 24#usize) :
    low.aarch64.aes.aes192_expand key ⦃ rk =>
      rk.val = (keyToRoundKeys .AES_192 (seqNat8ToSeqNat32LE (key.val.map (·.bv)))).map bytesOf ⦄ := by
  set l := key.val.map (·.bv)
  set kw := seqNat8ToSeqNat32LE l
  have hl : l.length = 24 := by simp [l]
  unfold low.aarch64.aes.aes192_expand
  step*
  have hsl : s.len = 16#usize := by scalar_tac
  simp only [core.array.TryFromSharedArraySlice.try_from, hsl, ↓reduceDIte, core.result.Result.unwrap,
    bind_ok, load_eq]
  step*
  rcases r1 with a2 | ⟨⟩
  swap
  · exfalso; apply r1_post; simp [s1_post1]
  obtain ⟨ha2, -⟩ := r1_post
  simp only [bind_ok, lift, core.core_arch.arm_shared.neon.generated.vreinterpretq_u8_p128,
    Std.Array.from_val, load64_eq, store_key_eq]
  have hkl : key.val.length = 24 := by simp
  have h0 : loadBytes s.val = key192 kw 0 := by
    simp only [key192, keyWord_key .AES_192 kw (show 0 < 6 by decide),
      keyWord_key .AES_192 kw (show 1 < 6 by decide), keyWord_key .AES_192 kw (show 2 < 6 by decide),
      keyWord_key .AES_192 kw (show 3 < 6 by decide), Nat.mul_zero, Nat.zero_add, loadBytes]
    refine load_words l _ 0 (by omega) ?_
    intro i hi
    have hk : i < key.val.length := by omega
    simp [l, s_post, List.slice, List.getElem!_eq_getElem?_getD, hi, List.getElem?_eq_getElem hk]
  have hb : ∀ j < 2, lane32 (loadBytes a2.val) j = keyWord .AES_192 kw (4 + j) := by
    intro j hj
    rw [keyWord_key .AES_192 kw (show 4 + j < nk .AES_192 by simp [nk]; omega)]
    apply eq_of_wbyte_eq; intro t ht
    rw [wbyte_lane32 _ _ ht, loadBytes, byte_leBytesToQuad32 _ (by omega),
      wbyte_seqNat8ToSeqNat32LE l (by omega) ht, ha2, s1_post]
    simp [l, List.getElem!_eq_getElem?_getD, List.getElem?_drop]
    rw [show 16 + (4 * j + t) = 4 * (4 + j) + t by omega]
  apply WP.spec_mono (aes192_loop_spec kw _ _ _ _ _ (by simp) (by simp) (by simp) rfl (by rw [h0]; simp)
    (by simpa using hb 0 (by omega)) (by simpa using hb 1 (by omega))
    (by
      intro r hr
      have hr0 : r = 0 := by simp at hr; omega
      subst hr0
      simp [h0, roundKey192_zero]))
  intro rk hrk
  rw [keyToRoundKeys_eq, List.map_map]
  exact eq_range_map _ _ (by simp [nr]) hrk

/-! ## The block cipher -/

theorem aese_eq (s k : BitVec 128) :
    core.core_arch.arm_shared.neon.generated.vaeseq_u8 s k = ok (shiftRows (subBytes (s ^^^ k))) := rfl

theorem aesmc_eq (s : BitVec 128) : core.core_arch.arm_shared.neon.generated.vaesmcq_u8 s = ok (mixColumns s) :=
  rfl

/-- `AESE` then `AESMC`: a round with its key XORed first. -/
def aeseMc (s k : BitVec 128) : BitVec 128 := mixColumns (shiftRows (subBytes (s ^^^ k)))

/-- Rounds that XOR each key first, then the next key, are Vale's rounds from
the first key XORed: each state is Vale's with its next key not yet added. -/
theorem foldl_aeseMc (rk : List (BitVec 128)) (s : BitVec 128) {n : Nat} (h : n + 1 ≤ rk.length) :
    (rk.take n).foldl aeseMc s ^^^ rk[n]! = ((rk.drop 1).take n).foldl evalRound (s ^^^ rk[0]!) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.take_add_one, List.take_add_one, List.foldl_append, List.foldl_append, ← ih (by omega),
      List.getElem?_drop, List.getElem?_eq_getElem (show n < rk.length by omega),
      List.getElem?_eq_getElem (show 1 + n < rk.length by omega)]
    simp [aeseMc, evalRound, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (show n + 1 < rk.length by omega),
      List.getElem?_eq_getElem (show n < rk.length by omega), Nat.add_comm 1 n]

def blocksOf (s : List (Std.Array Std.U8 16#usize)) : List (BitVec 128) := s.map (fun b => loadBytes b.val)

theorem aes_block_loop_eq (s : Slice (Std.Array Std.U8 16#usize)) (n : Nat) :
    ∀ i block, s.val.length - i = n →
      low.aarch64.aes.aes_block_loop ⟨s, i⟩ block = ok ((blocksOf (s.val.drop i)).foldl aeseMc block) := by
  induction n with
  | zero =>
    intro i block hn
    unfold low.aarch64.aes.aes_block_loop
    rw [loop_done (z := block)]
    · simp [blocksOf, List.drop_eq_nil_of_le (show s.val.length ≤ i by omega)]
    · simp only [low.aarch64.aes.aes_block_loop.body, core.slice.iter.IteratorSliceIter.next]
      rw [dite_eq_right (by simp [Slice.len]; omega)]
      simp
  | succ n ih =>
    intro i block hn
    have hi : i < s.val.length := by omega
    unfold low.aarch64.aes.aes_block_loop
    rw [loop_cont (y := (⟨s, i + 1⟩, aeseMc block (loadBytes s.val[i].val)))]
    · simp only [blocksOf, List.drop_eq_getElem_cons hi, List.map_cons, List.foldl_cons]
      exact ih (i + 1) _ (by omega)
    · simp only [low.aarch64.aes.aes_block_loop.body, core.slice.iter.IteratorSliceIter.next]
      rw [dite_eq_left (by simp [Slice.len]; omega)]
      simp [load_eq, aese_eq, aesmc_eq, aeseMc]
      rfl

/-- `aes_block` encrypts with its `nr alg + 1` round keys as Vale's `eval_cipher` does. -/
theorem aes_block_eq {N : Usize} (alg : Algorithm) (hN : N.val = nr alg + 1)
    (rk : Std.Array (Std.Array Std.U8 16#usize) N) (b : Std.Array Std.U8 16#usize) :
    low.aarch64.aes.aes_block rk b = ok (storeBytes (evalCipher alg (loadBytes b.val) (rk.val.map (fun x => loadBytes x.val)))) := by
  have hnr : 1 ≤ nr alg := by cases alg <;> decide
  have hl : rk.val.length = nr alg + 1 := by rw [rk.property, hN]
  have hsub : ∀ c : Usize, c.val ≤ N.val → ∃ i : Usize, N - c = ok i ∧ i.val = N.val - c.val := by
    intro c hc
    refine ⟨⟨BitVec.ofNat _ (N.val - c.val)⟩, ?_, ?_⟩
    · show UScalar.sub _ _ = _
      rw [UScalar.sub, ite_eq_right (by omega)]
    · have h1 : N.val - c.val < 2 ^ UScalarTy.Usize.numBits := by have := N.hBounds; omega
      show (BitVec.ofNat _ (N.val - c.val)).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
  obtain ⟨i, hi, hiv⟩ := hsub 2#usize (by simp; omega)
  obtain ⟨i1, hi1, hi1v⟩ := hsub 1#usize (by simp; omega)
  simp only [show (2#usize).val = 2 from rfl, show (1#usize).val = 1 from rfl] at hiv hi1v
  unfold low.aarch64.aes.aes_block
  simp [load_eq, Std.Array.index_usize, hl, hi, hiv, hi1, hi1v, aese_eq,
    core.core_arch.arm_shared.neon.generated.veorq_u8,
    core.array.Array.index, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    core.ops.index.IndexSlice, core.slice.index.SliceIndexRangeToUsizeSlice.index, hN,
    aes_block_loop_eq _ _ 0 _ rfl, store_eq, blocksOf, List.map_take, show nr alg ≤ nr alg + 1 + 1 by omega]
  have hn : nr alg - 1 + 1 ≤ rk.val.length := by omega
  rw [evalCipher, evalRounds_foldl _ _ (by simpa [hl] using hn)]
  congr 2
  all_goals try congr 2
  all_goals simpa [List.map_take, List.drop_one, List.tail, List.getElem!_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_eq_getElem, hl, List.getElem_map] using
      (foldl_aeseMc (rk.val.map (fun x => loadBytes x.val)) (loadBytes b.val)
        (n := nr alg - 1) (by rw [List.length_map, hl]; omega))


/-- `aes128_block` encrypts with the round keys `rk` as Vale's `eval_cipher` does. -/
theorem aes128_block_spec (rk : Std.Array (Std.Array Std.U8 16#usize) 11#usize)
    (b : Std.Array Std.U8 16#usize) :
    low.aarch64.aes.aes128_block rk b = ok (storeBytes (evalCipher .AES_128 (loadBytes b.val) (rk.val.map (fun x => loadBytes x.val)))) := by
  obtain ⟨l, hl, rfl⟩ : ∃ l h, rk = Std.Array.make _ l h := ⟨rk.val, rk.property, Std.Array.ext _ _ (by simp [Std.Array.make_val])⟩
  unfold low.aarch64.aes.aes128_block low.aarch64.aes._aes128_block
  match l, hl with
  | [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10], _ =>
    simp [Std.Array.make_val, load_eq, store_eq, Std.Array.index_usize, aese_eq, aesmc_eq,
      core.core_arch.arm_shared.neon.generated.veorq_u8, evalCipher, evalRounds, evalRound, nr]

theorem aes256_block_spec (rk : Std.Array (Std.Array Std.U8 16#usize) 15#usize)
    (b : Std.Array Std.U8 16#usize) :
    low.aarch64.aes.aes256_block rk b = ok (storeBytes (evalCipher .AES_256 (loadBytes b.val) (rk.val.map (fun x => loadBytes x.val)))) := by
  obtain ⟨l, hl, rfl⟩ : ∃ l h, rk = Std.Array.make _ l h := ⟨rk.val, rk.property, Std.Array.ext _ _ (by simp [Std.Array.make_val])⟩
  unfold low.aarch64.aes.aes256_block low.aarch64.aes._aes256_block
  match l, hl with
  | [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14], _ =>
    simp [Std.Array.make_val, load_eq, store_eq, Std.Array.index_usize, aese_eq, aesmc_eq,
      core.core_arch.arm_shared.neon.generated.veorq_u8, evalCipher, evalRounds, evalRound, nr]

/-! ## The equivalent inverse cipher -/

/-- `AESIMC` then `AESD`: an `EqInvCipher` round regrouped, its key XORed
before `InvShiftRows` and `InvSubBytes` rather than after. -/
def aesdImc (s k : BitVec 128) : BitVec 128 := invSubBytes (invShiftRows (invMixColumns s ^^^ k))

/-- Each `AESIMC` and `AESD` keeps the state `InvShiftRows` and `InvSubBytes`
ahead of `EqInvCipher`'s. -/
theorem foldl_aesdImc (l : List (BitVec 128)) (t : BitVec 128) :
    l.foldl aesdImc (invSubBytes (invShiftRows t)) = invSubBytes (invShiftRows (l.foldl eqInvRound t)) := by
  induction l generalizing t with
  | nil => rfl
  | cons k l ih =>
    have e : aesdImc (invSubBytes (invShiftRows t)) k = invSubBytes (invShiftRows (eqInvRound t k)) := by
      simp only [aesdImc, eqInvRound, invSubBytes_invShiftRows]
    rw [List.foldl_cons, List.foldl_cons, e, ih]

theorem hw_decrypt_block_loop_eq (s : Slice (Std.Array Std.U8 16#usize)) (n : Nat) :
    ∀ i block, s.val.length - i = n →
      low.aarch64.aes.hw_decrypt_block_loop ⟨s, i⟩ block =
        ok ((s.val.drop i).map (fun x => loadBytes x.val) |>.foldl aesdImc block) := by
  induction n with
  | zero =>
    intro i block hn
    unfold low.aarch64.aes.hw_decrypt_block_loop
    rw [loop_done (z := block)]
    · simp [List.drop_eq_nil_of_le (show s.val.length ≤ i by omega)]
    · simp only [low.aarch64.aes.hw_decrypt_block_loop.body, core.slice.iter.IteratorSliceIter.next]
      rw [dite_eq_right (by simp [Slice.len]; omega)]
      simp
  | succ n ih =>
    intro i block hn
    have hi : i < s.val.length := by omega
    unfold low.aarch64.aes.hw_decrypt_block_loop
    rw [loop_cont (y := (⟨s, i + 1⟩, aesdImc block (loadBytes s.val[i].val)))]
    · simp only [List.drop_eq_getElem_cons hi, List.map_cons, List.foldl_cons]
      exact ih (i + 1) _ (by omega)
    · simp only [low.aarch64.aes.hw_decrypt_block_loop.body, core.slice.iter.IteratorSliceIter.next]
      rw [dite_eq_left (by simp [Slice.len]; omega)]
      simp [load_eq, core.core_arch.arm_shared.neon.generated.vaesimcq_u8,
        core.core_arch.arm_shared.neon.generated.vaesdq_u8, aesdImc]
      rfl

/-- `hw_decrypt_block` runs FIPS 197's equivalent inverse cipher under its
round keys reversed, the order `KeyExpansionEIC` expands them in. -/
theorem hw_decrypt_block_eq {N : Usize} (alg : Algorithm) (hN : N.val = nr alg + 1)
    (rk : Std.Array (Std.Array Std.U8 16#usize) N) (b : Std.Array Std.U8 16#usize) :
    low.aarch64.aes.hw_decrypt_block rk b =
      ok (storeBytes (eqInvCipher alg (loadBytes b.val) (rk.val.map (fun x => loadBytes x.val)).reverse)) := by
  have hnr : 1 ≤ nr alg := by cases alg <;> decide
  have hl : rk.val.length = nr alg + 1 := by rw [rk.property, hN]
  obtain ⟨i, hsub, hiv⟩ : ∃ i : Usize, N - 1#usize = ok i ∧ i.val = nr alg := by
    refine ⟨⟨BitVec.ofNat _ (N.val - 1)⟩, ?_, ?_⟩
    · show UScalar.sub _ _ = _
      rw [UScalar.sub, ite_eq_right (by simp; omega)]
      rfl
    · have h1 : N.val - 1 < 2 ^ UScalarTy.Usize.numBits := by have := N.hBounds; omega
      show (BitVec.ofNat _ (N.val - 1)).toNat = nr alg
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]; omega
  unfold low.aarch64.aes.hw_decrypt_block
  simp [load_eq, core.core_arch.arm_shared.neon.generated.veorq_u8,
    core.core_arch.arm_shared.neon.generated.vaesdq_u8, Std.Array.index_usize, hl, hsub, hiv,
    core.array.Array.index, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    core.ops.index.IndexSlice, core.slice.index.SliceIndexRangeUsizeSlice.index]
  rw [ite_eq_left hnr, bind_ok, hw_decrypt_block_loop_eq _ _ 0 _ rfl, bind_ok, store_eq]
  congr 1
  have hrl : (rk.val.map (fun x => loadBytes x.val)).reverse.length = nr alg + 1 := by simp [hl]
  simp only [eqInvCipher, eqInvRounds_foldl _ _ _ (show nr alg - 1 + 1 ≤ (rk.val.map (fun x => loadBytes x.val)).reverse.length by simp [hl]),
    show nr alg - 1 + 1 = nr alg by omega, ← reverse_slice _ hrl, List.reverse_reverse,
    Slice.from_val, List.drop_zero, List.slice, invSubBytes_invShiftRows]
  have e0 : (rk.val.map (fun x => loadBytes x.val)).reverse[0]! = (rk.val.map (fun x => loadBytes x.val))[nr alg]! := by
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_reverse, hl]
  have en : (rk.val.map (fun x => loadBytes x.val)).reverse[nr alg]! = (rk.val.map (fun x => loadBytes x.val))[0]! := by
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_reverse, hl]
  rw [e0, en]
  simp [List.map_take, List.map_drop, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem,
    List.getElem?_map, Option.getD_some, hl]
  rw [← invSubBytes_invShiftRows (loadBytes _ ^^^ _), foldl_aesdImc, invSubBytes_invShiftRows]

theorem invert_round_keys_loop_spec {N : Usize} (n : Nat) (i : Usize) (hi : i.val = n)
    (iter : core.ops.range.Range Usize)
    (rk out : Std.Array (Std.Array Std.U8 16#usize) N)
    (hN : N.val = n + 1) (hs1 : 1 ≤ iter.start.val) (hs : iter.start.val ≤ n) (he : iter.end = i)
    (ho : ∀ r < iter.start.val, out.val[r]! = bytesOf (invKey (rk.val.map (fun x => loadBytes x.val)) n r)) :
    low.aarch64.aes.invert_round_keys_loop i iter rk out ⦃ out' =>
      ∀ r < n, out'.val[r]! = bytesOf (invKey (rk.val.map (fun x => loadBytes x.val)) n r) ⦄ := by
  unfold low.aarch64.aes.invert_round_keys_loop
  apply loop.spec_decr_nat (fun x => n - x.1.start.val)
    (fun x => 1 ≤ x.1.start.val ∧ x.1.start.val ≤ n ∧ x.1.end = i ∧
      ∀ r < x.1.start.val, x.2.val[r]! = bytesOf (invKey (rk.val.map (fun x => loadBytes x.val)) n r))
  · rintro ⟨it, out⟩ ⟨hs1, hs, he, ho⟩
    simp only at hs1 hs he ho ⊢
    unfold low.aarch64.aes.invert_round_keys_loop.body
    by_cases hlt : it.start.val < it.end.val
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho', hst, hen⟩
      subst ho'
      have hlt' : it.start.val < n := by rw [← hi, ← he]; exact hlt
      simp only [load_eq, core.core_arch.arm_shared.neon.generated.vaesimcq_u8, bind_ok, store_eq]
      step*
      refine ⟨by omega, by omega, by rw [hen]; exact he, ?_, by omega⟩
      intro r hr
      rw [a2_post, Std.Array.set_val_eq, getElem!_set _ _ _ (by simp; omega)]
      split_ifs with h
      · rw [← h, invKey, ite_eq_right (by omega), ite_eq_right (by omega), a_post]
        have hi2 : i2.val = n - it.start.val := by omega
        have hi2' : n - it.start.val < rk.val.length := by rw [rk.property]; omega
        have hri : (List.map (fun x => loadBytes x.val) rk.val)[n - it.start.val]! =
            loadBytes rk.val[n - it.start.val] := by
          simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map]
          rw [List.getElem?_eq_getElem hi2']
          rfl
        rw [hri]
        apply Std.Array.ext
        simp [hi2, bytesOf, Std.Array.make_val]
      · exact ho r (by omega)
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho', hit⟩
      subst ho'
      simp only [WP.spec_ok]
      have hge : n ≤ it.start.val := by rw [← hi, ← he]; omega
      intro r hr
      exact ho r (by omega)
  · exact ⟨hs1, hs, he, ho⟩

/-- `invert_round_keys` expands `KeyExpansionEIC`'s round keys from the cipher's, in reverse. -/
theorem invert_round_keys_spec {N : Usize} (alg : Algorithm) (hN : N.val = nr alg + 1)
    (rk : Std.Array (Std.Array Std.U8 16#usize) N) :
    low.aarch64.aes.invert_round_keys rk ⦃ out =>
      out.val.reverse = (eqInvRoundKeys alg (rk.val.map (fun x => loadBytes x.val))).map bytesOf ⦄ := by
  have hnr : 1 ≤ nr alg := by cases alg <;> decide
  unfold low.aarch64.aes.invert_round_keys
  step*
  apply WP.spec_bind (invert_round_keys_loop_spec (nr alg) i (by omega) _ rk a2 hN (by simp) (by simp; omega) rfl ?_)
  · intro out1 h1
    step*
    have hload : (out.val.map (fun x => loadBytes x.val)).reverse =
        eqInvRoundKeys alg (rk.val.map (fun x => loadBytes x.val)) := by
      apply invKeys_reverse alg (rk.val.map (fun x => loadBytes x.val)) _ (by simp [hN])
      intro r hr
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map]
      by_cases h : r = nr alg
      · subst r
        have hzero : nr alg ≠ 0 := by omega
        simp [out_post, a3_post, i_post, invKey, hN, hzero]
      · have hir : ¬(N.val - 1 = r) := by omega
        have hri : r < out1.val.length := by simp [out1.property, hN]; omega
        rw [out_post, Std.Array.set_val_eq, List.getElem?_set]
        simp only [i_post, hir, ite_false]
        rw [List.getElem?_eq_getElem hri, Option.map_some, Option.getD_some]
        have h1' : out1.val[r] = bytesOf (invKey (List.map (fun x => loadBytes x.val) rk.val) (nr alg) r) := by
          rw [← getElem!_pos out1.val r (by omega)]
          exact h1 r (by omega)
        rw [h1', loadBytes_bytesOf]
    rw [← hload, List.map_reverse]
    simp [Function.comp_def]
  · intro r hr
    have : r = 0 := by simpa using hr
    subst this
    rw [a2_post, Std.Array.set_val_eq, getElem!_set _ _ _ (by simp; omega), a1_post,
      ite_eq_left (by rfl),
      invKey, ite_eq_left rfl]
    have hi : i.val = nr alg := by omega
    have hir : i.val < rk.val.length := by simp [rk.property, hN]; omega
    rw [← hi, List.getElem!_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hir, Option.map_some, Option.getD_some, bytesOf_loadBytes]

/-! ## `AesKey`: its CPU check, key expansion, and block cipher -/

/-- rind runs its key expansion and block cipher on the crypto extension's AES
instructions on this CPU: its entry guard passes, and its CPU-feature check
finds the crypto extension. Neither reads an input. -/
def RunsAesHw : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧
  (∃ hw, low.aarch64.cpu.HaveCryptoExt.check = ok (some hw))

/-- `expand_key` of a key of 16 bytes expands a copy of it that `expand_copy` makes. -/
theorem expand_key_16_eq (key : Slice U8) (hk : key.length = 16) :
    mid.aes.expand_key key = mid.aes.expand_copy 16#usize key := by
  have hv : key.len.val = 16 := by rw [Slice.len_val]; exact hk
  have hl : key.len = 16#usize := by scalar_tac
  unfold mid.aes.expand_key
  simp (config := { decide := true }) [hl]

/-- `expand_key` of a key of 24 bytes expands a copy of it that `expand_copy` makes. -/
theorem expand_key_24_eq (key : Slice U8) (hk : key.length = 24) :
    mid.aes.expand_key key = mid.aes.expand_copy 24#usize key := by
  have hv : key.len.val = 24 := by rw [Slice.len_val]; exact hk
  have hl : key.len = 24#usize := by scalar_tac
  unfold mid.aes.expand_key
  simp (config := { decide := true }) [hl]

/-- `expand_key` of a key of 32 bytes expands a copy of it that `expand_copy` makes. -/
theorem expand_key_32_eq (key : Slice U8) (hk : key.length = 32) :
    mid.aes.expand_key key = mid.aes.expand_copy 32#usize key := by
  have hv : key.len.val = 32 := by rw [Slice.len_val]; exact hk
  have hl : key.len = 32#usize := by scalar_tac
  unfold mid.aes.expand_key
  simp (config := { decide := true }) [hl]

/-- `expand_dec_copy` passes `AesDecKey::new` its key unchanged. -/
theorem expand_dec_copy_eq (n : Usize) (key : Slice U8) (hn : n.val ≤ 32) (hk : key.length = n.val) :
    mid.aes.expand_dec_copy n key = low.aarch64.aes.AesDecKey.new key := by
  have h1 : n.val ≤ (Std.Array.repeat 32#usize 0#u8).to_slice.length := by simpa using hn
  simp only [mid.aes.expand_dec_copy, core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, h1, ite_true, bind_ok,
    core.slice.Slice.copy_from_slice, low.ct.secret_slice]
  simp
  split
  · simp only [bind_ok]
  · rename_i hne
    exact absurd (by apply UScalar.eq_of_val_eq; simpa [List.slice, hn] using hk.symm) hne

/-- `mid::aes::expand_dec_key` passes `AesDecKey::new` its key unchanged. -/
theorem expand_dec_key_eq (key : Slice U8) (hk : key.length = 16 ∨ key.length = 24 ∨ key.length = 32) :
    mid.aes.expand_dec_key key = low.aarch64.aes.AesDecKey.new key := by
  rcases hk with hk | hk | hk
  · have hv : key.len.val = 16 := by rw [Slice.len_val]; exact hk
    have hl : key.len = 16#usize := by scalar_tac
    rw [show mid.aes.expand_dec_key key = mid.aes.expand_dec_copy 16#usize key by
      unfold mid.aes.expand_dec_key; simp (config := { decide := true }) [hl]]
    exact expand_dec_copy_eq _ key (by simp) (by simpa using hk)
  · have hv : key.len.val = 24 := by rw [Slice.len_val]; exact hk
    have hl : key.len = 24#usize := by scalar_tac
    rw [show mid.aes.expand_dec_key key = mid.aes.expand_dec_copy 24#usize key by
      unfold mid.aes.expand_dec_key; simp (config := { decide := true }) [hl]]
    exact expand_dec_copy_eq _ key (by simp) (by simpa using hk)
  · have hv : key.len.val = 32 := by rw [Slice.len_val]; exact hk
    have hl : key.len = 32#usize := by scalar_tac
    rw [show mid.aes.expand_dec_key key = mid.aes.expand_dec_copy 32#usize key by
      unfold mid.aes.expand_dec_key; simp (config := { decide := true }) [hl]]
    exact expand_dec_copy_eq _ key (by simp) (by simpa using hk)

theorem expand_key128_spec (h : RunsAesHw) (key : Slice U8) (hk : key.length = 16) :
    mid.aes.expand_key key ⦃ k => ∃ k128, k = .Hw (.Aes128 k128) ∧
      k128.round_keys.val = (keyToRoundKeys .AES_128 (seqNat8ToSeqNat32LE (bvs key.val))).map bytesOf ⦄ := by
  obtain ⟨-, ⟨hw, hhw⟩⟩ := h
  rw [expand_key_16_eq key hk]
  unfold mid.aes.expand_copy low.aarch64.aes.AesKey.new low.aarch64.aes.AesKey128.new
  step*
  have hl : copy_key1.len.val = 16 := by rw [Slice.len_val, copy_key1_post]; exact hk
  have hl' : copy_key1.len = 16#usize := by scalar_tac
  simp only [low.ct.secret_slice, hhw, bind_ok, core.array.TryFromSharedArraySlice.try_from,
    hl', ↓reduceDIte, core.result.Result.unwrap, zero_eq]
  apply WP.spec_bind (aes128_expand_spec _ _)
  intro rk hrk
  rw [WP.spec_ok]
  refine ⟨_, rfl, ?_⟩
  rw [hrk, Std.Array.from_val, copy_key1_post]

theorem expand_key256_spec (h : RunsAesHw) (key : Slice U8) (hk : key.length = 32) :
    mid.aes.expand_key key ⦃ k => ∃ k256, k = .Hw (.Aes256 k256) ∧
      k256.round_keys.val = (keyToRoundKeys .AES_256 (seqNat8ToSeqNat32LE (bvs key.val))).map bytesOf ⦄ := by
  obtain ⟨-, ⟨hw, hhw⟩⟩ := h
  rw [expand_key_32_eq key hk]
  unfold mid.aes.expand_copy low.aarch64.aes.AesKey.new low.aarch64.aes.AesKey256.new
  step*
  have hl : copy_key1.len.val = 32 := by rw [Slice.len_val, copy_key1_post]; exact hk
  have hl' : copy_key1.len = 32#usize := by scalar_tac
  simp only [low.ct.secret_slice, hhw, bind_ok, core.array.TryFromSharedArraySlice.try_from,
    hl', ↓reduceDIte, core.result.Result.unwrap, zero_eq]
  apply WP.spec_bind (aes256_expand_spec _ _)
  intro rk hrk
  rw [WP.spec_ok]
  refine ⟨_, rfl, ?_⟩
  rw [hrk, Std.Array.from_val, copy_key1_post]

theorem expand_key192_spec (h : RunsAesHw) (key : Slice U8) (hk : key.length = 24) :
    mid.aes.expand_key key ⦃ k => ∃ k192, k = .Hw (.Aes192 k192) ∧
      k192.round_keys.val = (keyToRoundKeys .AES_192 (seqNat8ToSeqNat32LE (bvs key.val))).map bytesOf ⦄ := by
  obtain ⟨-, ⟨hw, hhw⟩⟩ := h
  rw [expand_key_24_eq key hk]
  unfold mid.aes.expand_copy low.aarch64.aes.AesKey.new low.aarch64.aes.AesKey192.new
  step*
  have hl : copy_key1.len.val = 24 := by rw [Slice.len_val, copy_key1_post]; exact hk
  have hl' : copy_key1.len = 24#usize := by scalar_tac
  simp only [low.ct.secret_slice, hhw, bind_ok, core.array.TryFromSharedArraySlice.try_from,
    hl', ↓reduceDIte, core.result.Result.unwrap]
  apply WP.spec_bind (aes192_expand_spec _)
  intro rk hrk
  rw [WP.spec_ok]
  refine ⟨_, rfl, ?_⟩
  rw [hrk, Std.Array.from_val, copy_key1_post]

/-- The crypto extension's key holds Vale's round keys of the AES key `kw` for `alg`. -/
def HwKeyIs (alg : Algorithm) (kw : List (BitVec 32)) : low.aarch64.aes.HwKey → Prop
  | .Aes128 k => alg = .AES_128 ∧ k.round_keys.val = (keyToRoundKeys .AES_128 kw).map bytesOf
  | .Aes192 k => alg = .AES_192 ∧ k.round_keys.val = (keyToRoundKeys .AES_192 kw).map bytesOf
  | .Aes256 k => alg = .AES_256 ∧ k.round_keys.val = (keyToRoundKeys .AES_256 kw).map bytesOf

theorem hw_encrypt_block (hk : low.aarch64.aes.HwKey) (alg : Algorithm) (kw : List (BitVec 32))
    (h : HwKeyIs alg kw hk) (b : Std.Array U8 16#usize) :
    low.aarch64.aes.AesKey.encrypt_block (.Hw hk) b =
      ok (storeBytes (aesEncrypt alg kw (loadBytes b.val))) := by
  cases hk with
  | Aes128 k =>
    obtain ⟨rfl, hrk⟩ := h
    simp [Function.comp_def, low.aarch64.aes.AesKey.encrypt_block,
      low.aarch64.aes.AesKey128.encrypt_block, aes128_block_spec, hrk, aesEncrypt, loadBytes_bytesOf]
  | Aes192 k =>
    obtain ⟨rfl, hrk⟩ := h
    simp [Function.comp_def, low.aarch64.aes.AesKey.encrypt_block, low.aarch64.aes.AesKey192.encrypt_block,
      aes_block_eq (N := 13#usize) .AES_192 rfl, hrk, aesEncrypt, loadBytes_bytesOf]
  | Aes256 k =>
    obtain ⟨rfl, hrk⟩ := h
    simp [Function.comp_def, low.aarch64.aes.AesKey.encrypt_block,
      low.aarch64.aes.AesKey256.encrypt_block, aes256_block_spec, hrk, aesEncrypt, loadBytes_bytesOf]

/-- The crypto extension's decryption key holds `KeyExpansionEIC`'s round keys
for the AES key `kw` and `alg`, in reverse. -/
def HwDecKeyIs (alg : Algorithm) (kw : List (BitVec 32)) : low.aarch64.aes.HwDecKey → Prop
  | .Aes128 k => alg = .AES_128 ∧ k.val.reverse = (eqInvRoundKeys alg (keyToRoundKeys alg kw)).map bytesOf
  | .Aes192 k => alg = .AES_192 ∧ k.val.reverse = (eqInvRoundKeys alg (keyToRoundKeys alg kw)).map bytesOf
  | .Aes256 k => alg = .AES_256 ∧ k.val.reverse = (eqInvRoundKeys alg (keyToRoundKeys alg kw)).map bytesOf

/-- `AesDecKey::new` expands `KeyExpansionEIC`'s round keys for the key bytes,
which `alg` sizes. -/
theorem dec_key_new_spec (h : RunsAesHw) (alg : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk alg) :
    low.aarch64.aes.AesDecKey.new key ⦃ k => ∃ hk, k = .Hw hk ∧
      HwDecKeyIs alg (seqNat8ToSeqNat32LE (bvs key.val)) hk ⦄ := by
  obtain ⟨-, ⟨hw, hhw⟩⟩ := h
  have hl : key.len.val = 4 * nk alg := by simpa using hk
  unfold low.aarch64.aes.AesDecKey.new
  cases alg
  · have hl' : key.len = 16#usize := by simp [nk] at hl; scalar_tac
    simp only [hhw, bind_ok, hl', show ((16#usize : Usize) : Nat) = 16 from rfl,
      core.array.TryFromSharedArraySlice.try_from, ↓reduceDIte, core.result.Result.unwrap,
      low.aarch64.aes.AesKey128.new, low.aarch64.aes.AesKey128.decryption_round_keys]
    step*
    apply WP.spec_bind (invert_round_keys_spec .AES_128 rfl _)
    intro out hout
    rw [WP.spec_ok]
    refine ⟨_, rfl, rfl, ?_⟩
    rw [hout, x_post, Std.Array.from_val]
    simp [List.map_map, Function.comp_def, loadBytes_bytesOf]
  · have hl' : key.len = 24#usize := by simp [nk] at hl; scalar_tac
    simp only [hhw, bind_ok, hl', show ((24#usize : Usize) : Nat) = 24 from rfl,
      core.array.TryFromSharedArraySlice.try_from, ↓reduceDIte, core.result.Result.unwrap,
      low.aarch64.aes.AesKey192.new, low.aarch64.aes.AesKey192.decryption_round_keys]
    step*
    apply WP.spec_bind (invert_round_keys_spec .AES_192 rfl _)
    intro out hout
    rw [WP.spec_ok]
    refine ⟨_, rfl, rfl, ?_⟩
    rw [hout, x_post, Std.Array.from_val]
    simp [List.map_map, Function.comp_def, loadBytes_bytesOf]
  · have hl' : key.len = 32#usize := by simp [nk] at hl; scalar_tac
    simp only [hhw, bind_ok, hl', show ((32#usize : Usize) : Nat) = 32 from rfl,
      core.array.TryFromSharedArraySlice.try_from, ↓reduceDIte, core.result.Result.unwrap,
      low.aarch64.aes.AesKey256.new, low.aarch64.aes.AesKey256.decryption_round_keys]
    step*
    apply WP.spec_bind (invert_round_keys_spec .AES_256 rfl _)
    intro out hout
    rw [WP.spec_ok]
    refine ⟨_, rfl, rfl, ?_⟩
    rw [hout, x_post, Std.Array.from_val]
    simp [List.map_map, Function.comp_def, loadBytes_bytesOf]

/-- Loading the aligned decryption schedule recovers the inverse cipher's keys. -/
theorem load_dec_keys {N : Usize} {k : low.aarch64.aes.AlignedRoundKeys N} {keys : List (BitVec 128)}
    (h : k.val.reverse = keys.map bytesOf) :
    (k.val.map (fun x => loadBytes x.val)).reverse = keys := by
  simp [← List.map_reverse, h, Function.comp_def]

/-- `AesDecKey::decrypt_block` replaces the block with FIPS 197's decryption of it. -/
theorem hw_decrypt_block_spec (hk : low.aarch64.aes.HwDecKey) (alg : Algorithm) (kw : List (BitVec 32))
    (h : HwDecKeyIs alg kw hk) (b : Std.Array U8 16#usize) :
    low.aarch64.aes.AesDecKey.decrypt_block (.Hw hk) b = ok (storeBytes (aesDecrypt alg kw (loadBytes b.val))) := by
  cases hk with
  | Aes128 k =>
    obtain ⟨rfl, hrk⟩ := h
    simp [low.aarch64.aes.AesDecKey.decrypt_block, hw_decrypt_block_eq (N := 11#usize) .AES_128 rfl,
      load_dec_keys hrk, aesDecrypt]
  | Aes192 k =>
    obtain ⟨rfl, hrk⟩ := h
    simp [low.aarch64.aes.AesDecKey.decrypt_block, hw_decrypt_block_eq (N := 13#usize) .AES_192 rfl,
      load_dec_keys hrk, aesDecrypt]
  | Aes256 k =>
    obtain ⟨rfl, hrk⟩ := h
    simp [low.aarch64.aes.AesDecKey.decrypt_block, hw_decrypt_block_eq (N := 15#usize) .AES_256 rfl,
      load_dec_keys hrk, aesDecrypt]

/-! ## Dispatch on the public crypto-extension check -/

/-- Either result of the public CPU test selects a verified path. -/
def RunsAes : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧
  (∃ opt, low.aarch64.cpu.HaveCryptoExt.check = ok opt)

def EncKeyIs (alg : Algorithm) (kw : List (BitVec 32)) (k : mid.aes.Aes) : Prop :=
  (∃ hk, k = .Hw hk ∧ HwKeyIs alg kw hk) ∨ k = .Vpaes ⟨alg, kw⟩

def AesIs (alg : Algorithm) (key : List (BitVec 8)) (k : mid.aes.Aes) : Prop :=
  key.length = 4 * nk alg ∧ EncKeyIs alg (seqNat8ToSeqNat32LE key) k

def AesDecIs (alg : Algorithm) (key : List (BitVec 8)) (k : low.aarch64.aes.AesDecKey) : Prop :=
  key.length = 4 * nk alg ∧
    ((∃ hk, k = .Hw hk ∧ HwDecKeyIs alg (seqNat8ToSeqNat32LE key) hk) ∨
     k = .Vpaes ⟨alg, seqNat8ToSeqNat32LE key⟩)

theorem encrypt_dispatch (alg : Algorithm) (kw : List (BitVec 32)) (k : mid.aes.Aes)
    (hk : EncKeyIs alg kw k) (b : Std.Array U8 16#usize) :
    low.aarch64.aes.AesKey.encrypt_block k b = ok (storeBytes (aesEncrypt alg kw (loadBytes b.val))) := by
  rcases hk with ⟨hwk, rfl, hwk_is⟩ | rfl
  · exact hw_encrypt_block hwk alg _ hwk_is b
  · rfl

theorem aes_encrypt (alg : Algorithm) (key : List (BitVec 8)) (k : mid.aes.Aes) (hk : AesIs alg key k)
    (b : Std.Array U8 16#usize) :
    low.aarch64.aes.AesKey.encrypt_block k b =
      ok (storeBytes (aesEncrypt alg (seqNat8ToSeqNat32LE key) (leBytesToQuad32 (bvs b.val)))) :=
  encrypt_dispatch alg _ k hk.2 b

theorem aes_decrypt (alg : Algorithm) (key : List (BitVec 8)) (k : low.aarch64.aes.AesDecKey)
    (hk : AesDecIs alg key k) (b : Std.Array U8 16#usize) :
    low.aarch64.aes.AesDecKey.decrypt_block k b =
      ok (storeBytes (aesDecrypt alg (seqNat8ToSeqNat32LE key) (loadBytes b.val))) := by
  rcases hk.2 with ⟨hwk, rfl, hwk_is⟩ | rfl
  · exact hw_decrypt_block_spec hwk alg _ hwk_is b
  · rfl

theorem dec_key_new_mode_spec (h : RunsAes) (alg : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk alg) :
    low.aarch64.aes.AesDecKey.new key ⦃ k => AesDecIs alg (bvs key.val) k ⦄ := by
  obtain ⟨he, _ | tok, hc⟩ := h
  · cases alg <;> simp [nk] at hk <;>
      simp [low.aarch64.aes.AesDecKey.new, hc, hk, low.aarch64.vpaes_armv8.VpaesDecKey.new,
        low.aarch64.vpaes_armv8.expand, WP.spec_ok, AesDecIs, bvs, nk]
  · exact WP.spec_mono (dec_key_new_spec ⟨he, tok, hc⟩ alg key hk) fun _ h => ⟨by simpa using hk, .inl h⟩

theorem vpaes_expand (hc : low.aarch64.cpu.HaveCryptoExt.check = ok none)
    (alg : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk alg) :
    mid.aes.expand_key key = ok (.Vpaes ⟨alg, seqNat8ToSeqNat32LE (bvs key.val)⟩) := by
  have hcopy : mid.aes.expand_key key = mid.aes.expand_copy key.len key := by
    cases alg <;> simp [nk] at hk <;>
      simp only [mid.aes.expand_key, Slice.len_val, hk] <;> congr 1 <;> scalar_tac
  have hn : key.length ≤ 32 := by rw [hk]; cases alg <;> decide
  rw [hcopy]
  have he : mid.aes.expand_copy key.len key = low.aarch64.aes.AesKey.new key := by
    simp only [mid.aes.expand_copy, core.array.Array.index_mut, core.ops.index.IndexMutSlice,
      core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeToUsizeSlice,
      core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, core.slice.Slice.copy_from_slice,
      low.ct.secret_slice]
    simp [hn]
    split
    · simp only [bind_ok]
    · rename_i hne
      exact absurd (by apply UScalar.eq_of_val_eq; simp [hn]) hne
  rw [he]
  cases alg <;> simp [nk] at hk <;>
    simp [low.aarch64.aes.AesKey.new, hc, hk, low.aarch64.vpaes_armv8.VpaesKey.new,
      low.aarch64.vpaes_armv8.expand, bvs]

theorem expand_key_mode_spec (h : RunsAes) (alg : Algorithm) (key : Slice U8) (hk : key.length = 4 * nk alg) :
    mid.aes.expand_key key ⦃ k => AesIs alg (bvs key.val) k ⦄ := by
  have hl : (bvs key.val).length = 4 * nk alg := by simp [bvs, hk]
  obtain ⟨he, _ | tok, hc⟩ := h
  · rw [vpaes_expand hc alg key hk, WP.spec_ok]
    exact ⟨hl, .inr rfl⟩
  have h : RunsAesHw := ⟨he, tok, hc⟩
  cases alg
  · exact WP.spec_mono (expand_key128_spec h key (by simpa [nk] using hk))
      fun k ⟨k128, hk1, hk2⟩ => ⟨hl, .inl ⟨_, hk1, rfl, hk2⟩⟩
  · exact WP.spec_mono (expand_key192_spec h key (by simpa [nk] using hk))
      fun k ⟨k192, hk1, hk2⟩ => ⟨hl, .inl ⟨_, hk1, rfl, hk2⟩⟩
  · exact WP.spec_mono (expand_key256_spec h key (by simpa [nk] using hk))
      fun k ⟨k256, hk1, hk2⟩ => ⟨hl, .inl ⟨_, hk1, rfl, hk2⟩⟩

end rind.aarch64
