module
public import Rind.Aarch64.AesCipher
public import Rind.Aarch64.CtrBlocks
public import Rind.Aarch64.VpaesBinding
public import Rind.Aarch64.Sha3
public import Rind.AesModes
public import Rind.ValeBytes
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd

/-!
# AES-CTR and AES-CBC on both AArch64 paths

`low::aarch64::aes_ctr::apply` and `low::aarch64::aes_cbc`'s `encrypt` and
`decrypt` compute `Rind.AesModes`'s SP 800-38A modes on bytes, under a key
`Rind.Aarch64.AesKey` proves holds FIPS 197's round keys. CTR runs eight
blocks at a time through `generic::ctr::by8`, each a counter block built from
the nonce and the big-endian 32-bit counter; CBC encryption chains one block
at a time, with its first `AESE` the inline-assembly `aese_chained`, which
`Rind.Aarch64.FunsExternal` models by hand as the `AESE` it runs, and CBC
decryption runs eight independent blocks at a time, then the rest one at a
time. Each regroups the cipher's rounds on the crypto extension as `AESE`, `AESMC`, `AESD`, and
`AESIMC` run them, which `evalCipher_fold` and `eqInvCipher_fold` show are
Vale's `eval_cipher` and FIPS 197's `EqInvCipher`. Without it,
`VpaesBinding` supplies the block results for the CBC chain and the shared
`generic::ctr::blocks` loop, including its partial tail.
-/

namespace rind.aarch64
open rind.aarch64.aes

/-! ## Loops over a range -/

theorem ite_t {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a :=
  ite_eq_left_of_eq_true a b (eq_true h)

theorem ite_f {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : (if c then a else b) = b :=
  ite_eq_right_of_eq_false a b (eq_false h)

/-- A loop over the range `it` to `e`, its state `s` meeting `P` of the index
each step. -/
theorem range_loop {σ β : Type}
    (F : core.ops.range.Range Usize × σ → Result (ControlFlow (core.ops.range.Range Usize × σ) β))
    (e : Usize) (P : Nat → σ → Prop) (Q : β → Prop)
    (hstep : ∀ (it : core.ops.range.Range Usize) (s : σ), it.end = e → it.start.val < e.val →
      P it.start.val s →
      F (it, s) ⦃ r => ∃ it' s', r = .cont (it', s') ∧ it'.start.val = it.start.val + 1 ∧ it'.end = e ∧
        P (it.start.val + 1) s' ⦄)
    (hdone : ∀ (it : core.ops.range.Range Usize) (s : σ), it.end = e → it.start.val = e.val →
      P it.start.val s → F (it, s) ⦃ r => ∃ y, r = .done y ∧ Q y ⦄)
    (it : core.ops.range.Range Usize) (s : σ) (he : it.end = e) (hs : it.start.val ≤ e.val)
    (hP : P it.start.val s) :
    loop F (it, s) ⦃ Q ⦄ := by
  apply loop.spec_decr_nat (fun x => e.val - x.1.start.val)
    (fun x => x.1.end = e ∧ x.1.start.val ≤ e.val ∧ P x.1.start.val x.2)
  · rintro ⟨it0, s0⟩ ⟨he0, hs0, hP0⟩
    simp only at he0 hs0 hP0
    by_cases hlt : it0.start.val < e.val
    · apply WP.spec_mono (hstep it0 s0 he0 hlt hP0)
      rintro r ⟨it', s', rfl, h1, h2, h3⟩
      simp only
      refine ⟨⟨h2, by omega, by rw [h1]; exact h3⟩, by omega⟩
    · apply WP.spec_mono (hdone it0 s0 he0 (by omega) hP0)
      rintro r ⟨y, rfl, hy⟩
      exact hy
  · exact ⟨he, hs, hP⟩

theorem usize_sub_ok (N c : Usize) (hc : c.val ≤ N.val) :
    ∃ i : Usize, N - c = ok i ∧ i.val = N.val - c.val := by
  refine ⟨⟨BitVec.ofNat _ (N.val - c.val)⟩, ?_, ?_⟩
  · show UScalar.sub _ _ = _
    rw [UScalar.sub, ite_eq_right (by omega)]
  · have h1 : N.val - c.val < 2 ^ UScalarTy.Usize.numBits := by have := N.hBounds; omega
    show (BitVec.ofNat _ (N.val - c.val)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]

abbrev V := core.core_arch.arm_shared.neon.uint8x16_t

/-! ## Blocks as bytes -/

theorem leBytesToQuad32_zipWith (a b : List (BitVec 8)) (ha : a.length = 16) (hb : b.length = 16) :
    leBytesToQuad32 (List.zipWith (· ^^^ ·) a b) = leBytesToQuad32 a ^^^ leBytesToQuad32 b := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_xor, getLsbD_leBytesToQuad32 _ hk, getLsbD_leBytesToQuad32 _ hk,
    getLsbD_leBytesToQuad32 _ hk, List.getElem!_eq_getElem?_getD, List.getElem?_zipWith,
    List.getElem?_eq_getElem (show k / 8 < a.length by omega),
    List.getElem?_eq_getElem (show k / 8 < b.length by omega),
    getElem!_pos a _ (by omega), getElem!_pos b _ (by omega)]
  simp

theorem leBytesToQuad32_leQuad32ToBytes' (q : Quad32) : leBytesToQuad32 (leQuad32ToBytes q) = q := by
  apply eq_of_byte_eq; intro i hi
  rw [byte_leBytesToQuad32 _ hi, leQuad32ToBytes_getElem! _ hi]

theorem length_leQuad32ToBytes (q : Quad32) : (leQuad32ToBytes q).length = 16 := by
  simp [leQuad32ToBytes]

theorem bvs_length_16 (a : Std.Array U8 16#usize) : (bvs a.val).length = 16 := by simp

/-- A block's bytes, which `cbcEncrypt` and `cbcDecrypt` read. -/
abbrev blockBytes (a : Std.Array U8 16#usize) : List (BitVec 8) := bvs a.val

theorem aesBlock_eq (alg : Algorithm) (key : List (BitVec 8)) (p c : List (BitVec 8)) (hp : p.length = 16)
    (hc : c.length = 16) :
    aesBlock alg key (List.zipWith (· ^^^ ·) p c) =
      leQuad32ToBytes (aesEncrypt alg (seqNat8ToSeqNat32LE key) (leBytesToQuad32 p ^^^ leBytesToQuad32 c)) := by
  rw [aesBlock, leBytesToQuad32_zipWith _ _ hp hc]

theorem cbcEncrypt_nil (alg : Algorithm) (key iv : List (BitVec 8)) : cbcEncrypt alg key iv [] = [] := by
  rw [cbcEncrypt]; simp

theorem cbcEncrypt_cons (alg : Algorithm) (key iv p rest : List (BitVec 8)) (hp : p.length = 16) :
    cbcEncrypt alg key iv (p ++ rest) =
      aesBlock alg key (List.zipWith (· ^^^ ·) p iv) ++
        cbcEncrypt alg key (aesBlock alg key (List.zipWith (· ^^^ ·) p iv)) rest := by
  rw [cbcEncrypt]
  simp [hp]

theorem cbcDecrypt_nil (alg : Algorithm) (key iv : List (BitVec 8)) : cbcDecrypt alg key iv [] = [] := by
  rw [cbcDecrypt]; simp

theorem cbcDecrypt_cons (alg : Algorithm) (key iv c rest : List (BitVec 8)) (hc : c.length = 16) :
    cbcDecrypt alg key iv (c ++ rest) =
      List.zipWith (· ^^^ ·) (aesBlockDecrypt alg key c) iv ++ cbcDecrypt alg key c rest := by
  rw [cbcDecrypt]
  simp [hc]

/-! ## CBC encryption -/

theorem encrypt_rounds_loop_eq (s : Slice (Std.Array U8 16#usize)) (n : Nat) :
    ∀ i b, s.val.length - i = n →
      low.aarch64.aes_cbc.encrypt_rounds_loop ⟨s, i⟩ b = ok (((s.val.drop i).map (fun k => loadBytes k.val)).foldl aeseMc b) := by
  induction n with
  | zero =>
    intro i b hn
    unfold low.aarch64.aes_cbc.encrypt_rounds_loop
    rw [loop_done (z := b)]
    · simp [List.drop_eq_nil_of_le (show s.val.length ≤ i by omega)]
    · simp only [low.aarch64.aes_cbc.encrypt_rounds_loop.body, core.slice.iter.IteratorSliceIter.next]
      rw [dite_eq_right (by simp [Slice.len]; omega)]
      simp
  | succ n ih =>
    intro i b hn
    have hi : i < s.val.length := by omega
    unfold low.aarch64.aes_cbc.encrypt_rounds_loop
    rw [loop_cont (y := (⟨s, i + 1⟩, aeseMc b (loadBytes s.val[i].val)))]
    · rw [List.drop_eq_getElem_cons hi, List.map_cons, List.foldl_cons]
      exact ih (i + 1) _ (by omega)
    · simp only [low.aarch64.aes_cbc.encrypt_rounds_loop.body, core.slice.iter.IteratorSliceIter.next]
      rw [dite_eq_left (by simp [Slice.len]; omega)]
      simp [load_eq, aese_eq, aesmc_eq, aeseMc]
      rfl

theorem encrypt_rounds_spec {N : Usize} (hN : 3 ≤ N.val) (rk : Std.Array (Std.Array U8 16#usize) N) (b : V) :
    low.aarch64.aes_cbc.encrypt_rounds rk b ⦃ r =>
      r = shiftRows (subBytes ((((rk.val.drop 1).take (N.val - 3)).map (fun k => loadBytes k.val)).foldl aeseMc b ^^^ loadBytes rk.val[N.val - 2]!.val)) ⦄ := by
  have hl : rk.val.length = N.val := by simp
  obtain ⟨i, hi, hiv⟩ := usize_sub_ok N 2#usize (by simp; omega)
  have hiv : i.val = N.val - 2 := by simpa using hiv
  unfold low.aarch64.aes_cbc.encrypt_rounds
  simp only [hi, bind_ok]
  step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec as ⟨s, hs, hsl⟩
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  rw [encrypt_rounds_loop_eq s _ 0 _ rfl, bind_ok]
  step*
  rw [a_post, load_eq, bind_ok, aese_eq, WP.spec_ok, hs, ← getElem!_pos, hiv, List.drop_zero]
  simp [List.slice]
  rw [show N.val - 2 - 1 = N.val - 3 by omega]

/-- `aese_chained`'s `AESE` and an `AESMC` of the plaintext block XORed with
the first round key and the chaining block. -/
theorem xor_chain (p c k l : BitVec 128) : (c ^^^ l) ^^^ (p ^^^ (k ^^^ l)) = (p ^^^ c) ^^^ k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor]
  cases p.getLsbD i <;> cases c.getLsbD i <;> cases k.getLsbD i <;> cases l.getLsbD i <;> rfl

/-- One block of `hw_encrypt`'s chain: `aese_chained` of the chaining block
and the plaintext block, each XORed with the last round key off the chain,
then the rounds of `encrypt_rounds`, are the cipher of the plaintext XORed
with the chaining block, less the last round key. -/
theorem enc_chain {N : Usize} (alg : Algorithm) (hN : N.val = nr alg + 1) (rk : Std.Array (Std.Array U8 16#usize) N)
    (p c : BitVec 128) :
    shiftRows (subBytes ((((rk.val.drop 1).take (N.val - 3)).map (fun k => loadBytes k.val)).foldl aeseMc
      (mixColumns (shiftRows (subBytes ((c ^^^ (loadBytes rk.val[N.val - 1]!.val)) ^^^
        (p ^^^ ((loadBytes rk.val[0]!.val) ^^^ (loadBytes rk.val[N.val - 1]!.val))))))) ^^^ (loadBytes rk.val[N.val - 2]!.val))) =
      evalCipher alg (p ^^^ c) (rk.val.map (fun k => loadBytes k.val)) ^^^ (loadBytes rk.val[N.val - 1]!.val) := by
  have hnr : 2 ≤ nr alg := by cases alg <;> decide
  have hl : rk.val.length = nr alg + 1 := by simp [hN]
  have htake : (rk.val.map (fun k => loadBytes k.val)).take (nr alg - 1) = (loadBytes rk.val[0]!.val) :: ((rk.val.map (fun k => loadBytes k.val)).drop 1).take (N.val - 3) := by
    obtain ⟨l, hl'⟩ : ∃ l, l = rk.val := ⟨_, rfl⟩
    rw [← hl'] at hl ⊢
    cases l with
    | nil => simp at hl
    | cons a t => rw [show nr alg - 1 = (N.val - 3) + 1 by omega]; simp
  rw [xor_chain, evalCipher_fold alg _ (by rw [List.length_map, hl]),
    show N.val - 1 = nr alg by omega,
    getElem!_pos (rk.val.map _) (nr alg) (by rw [List.length_map, hl]; omega),
    List.getElem_map, ← getElem!_pos, BitVec.xor_assoc (shiftRows _),
    BitVec.xor_self, BitVec.xor_zero, htake, List.foldl_cons, show N.val - 2 = nr alg - 1 by omega,
    List.map_take, List.map_drop, getElem!_pos (rk.val.map _) (nr alg - 1) (by rw [List.length_map, hl]; omega),
    List.getElem_map, ← getElem!_pos]
  rfl

theorem getElem!_of_drop_eq {α : Type _} [Inhabited α] {l l' : List α} {j : Nat} (h : l.drop j = l'.drop j) :
    l[j]! = l'[j]! := by
  have := congrArg (fun x => x[0]!) h
  simpa [List.getElem!_eq_getElem?_getD, List.getElem?_drop] using this

theorem drop_set_succ {α : Type _} (l : List α) (j : Nat) (x : α) :
    (l.set j x).drop (j + 1) = l.drop (j + 1) := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_drop, List.getElem_set]
  rw [ite_f (by omega)]

private theorem take_set_succ {α : Type _} (l : List α) (j : Nat) (x : α) (hj : j < l.length) :
    (l.set j x).take (j + 1) = l.take j ++ [x] := by
  apply List.ext_getElem (by simp; omega)
  intro k h1 h2
  simp only [List.getElem_take, List.getElem_set, List.getElem_append]
  by_cases hk : k < j
  · rw [dite_eq_left_of_eq_true (eq_true (by simp; omega)), ite_f (by omega)]
  · rw [dite_eq_right_of_eq_false (eq_false (by simp; omega)), ite_t (by simp at h1; omega)]
    simp

theorem bvs_storeBytes (q : BitVec 128) : blockBytes (storeBytes q) = leQuad32ToBytes q := store_bytes q

theorem hw_encrypt_spec {N : Usize} (alg : Algorithm) (hN : N.val = nr alg + 1) (key : List (BitVec 8))
    (rk : Std.Array (Std.Array U8 16#usize) N) (hrk : rk.val.map (fun k => loadBytes k.val) = keyToRoundKeys alg (seqNat8ToSeqNat32LE key))
    (iv : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize)) :
    low.aarch64.aes_cbc.hw_encrypt rk iv blocks ⦃ r =>
      r.val.flatMap blockBytes = cbcEncrypt alg key (blockBytes iv) (blocks.val.flatMap blockBytes) ⦄ := by
  have hnr : 2 ≤ nr alg := by cases alg <;> decide
  have hl : rk.val.length = N.val := by simp
  obtain ⟨i, hi, hiv⟩ := usize_sub_ok N 1#usize (by simp; omega)
  have hiv : i.val = N.val - 1 := by simpa using hiv
  unfold low.aarch64.aes_cbc.hw_encrypt
  simp only [hi, bind_ok, load_eq, core.core_arch.arm_shared.neon.generated.veorq_u8]
  step as ⟨last, hlast⟩
  step as ⟨k0, hk0⟩
  rw [← getElem!_pos, hiv] at hlast
  rw [← getElem!_pos] at hk0
  subst hlast hk0
  unfold low.aarch64.aes_cbc.hw_encrypt_loop
  apply range_loop _ (Slice.len blocks)
    (fun j (st : Slice (Std.Array U8 16#usize) × V) =>
      st.1.val.length = blocks.val.length ∧ st.1.val.drop j = blocks.val.drop j ∧
      ∃ cB : List (BitVec 8), cB.length = 16 ∧ st.2 = leBytesToQuad32 cB ^^^ (loadBytes rk.val[N.val - 1]!.val) ∧
        cbcEncrypt alg key (blockBytes iv) (blocks.val.flatMap blockBytes) =
          (st.1.val.take j).flatMap blockBytes ++ cbcEncrypt alg key cB ((blocks.val.drop j).flatMap blockBytes))
  · rintro it ⟨bl, y⟩ he hlt ⟨hlen, hdrop, cB, hcB, hy, hW⟩
    simp only at hlen hdrop hy hW
    have hlt : it.start.val < blocks.val.length := by simpa [he] using hlt
    unfold low.aarch64.aes_cbc.hw_encrypt_loop.body
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
    subst ho
    step as ⟨a, ha⟩
    rw [← getElem!_pos, getElem!_of_drop_eq hdrop] at ha
    subst ha
    simp only [load_eq, core.core_arch.arm_shared.neon.generated.veorq_u8,
      low.aarch64.aes_cbc.aese_chained, aese_eq, aesmc_eq, bind_ok, hy]
    step with encrypt_rounds_spec (N := N) (by omega) as ⟨y1, hy1⟩
    rw [enc_chain alg hN rk] at hy1
    simp only [store_eq, bind_ok, hy1, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    step as ⟨s', hs'⟩
    refine ⟨it', (s', _), rfl, hst, by rw [hen, he], ?_⟩
    have hp : blocks.val.drop it.start.val =
        blocks.val[it.start.val]! :: blocks.val.drop (it.start.val + 1) := by
      rw [List.drop_eq_getElem_cons hlt, getElem!_pos]
    rw [hs', Slice.set_val_eq]
    refine ⟨by simp [hlen], by rw [drop_set_succ, ← List.drop_drop, hdrop, List.drop_drop],
      leQuad32ToBytes (evalCipher alg (loadBytes (blocks.val[it.start.val]!).val ^^^ leBytesToQuad32 cB)
        (rk.val.map fun k => loadBytes k.val)),
      length_leQuad32ToBytes _, ?_, ?_⟩
    · simp only [leBytesToQuad32_leQuad32ToBytes']
    · rw [hW, take_set_succ _ _ _ (by omega), hp, List.flatMap_cons, cbcEncrypt_cons _ _ _ _ _ (by simp),
        aesBlock_eq _ _ _ _ (by simp) hcB, List.flatMap_append, List.append_assoc]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, bvs_storeBytes, aesEncrypt, hrk]
      rfl
  · rintro it ⟨bl, y⟩ he hst ⟨hlen, hdrop, cB, hcB, hy, hW⟩
    simp only at hlen hdrop hy hW
    have hst : it.start.val = blocks.val.length := by simpa [he] using hst
    unfold low.aarch64.aes_cbc.hw_encrypt_loop.body
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
    subst ho
    simp only [WP.spec_ok]
    refine ⟨bl, rfl, ?_⟩
    rw [hW, hst, List.drop_length, List.flatMap_nil, cbcEncrypt_nil, List.append_nil,
      List.take_of_length_le (by omega)]
  · rfl
  · simp
  · refine ⟨rfl, rfl, blockBytes iv, by simp, by simp [loadBytes], by simp⟩

namespace vpaes
open low.aarch64.vpaes_armv8

theorem ctr32Is (alg : Algorithm) (kw : List (BitVec 32)) :
    Ctr32Is VpaesKey.Insts.RindLowGenericCtrCtr32 alg kw ⟨alg,kw⟩ := by
  intro iv bs
  simp only [VpaesKey.Insts.RindLowGenericCtrCtr32.ctr32,
    VpaesKey.ctr32, WP.spec_ok, blocks_length, true_and]
  exact fun i hi => blocks_read bs _ i hi

theorem cbc_spec (d : Bool) (alg : Algorithm) (key : List (BitVec 8))
    (iv : Block) (bs : Slice Block) :
    applyMode (if d then .dec else .enc) alg (seqNat8ToSeqNat32LE key) iv bs ⦃ r =>
      r.val.flatMap (fun b => bvs b.val) =
        (if d then cbcDecrypt else cbcEncrypt) alg key (bvs iv.val) (bs.val.flatMap fun b => bvs b.val) ⦄ := by
  have flat (l : List Block) : l.flatMap (fun b => bvs b.val) = (l.flatMap (·.val)).map (·.bv) := by
    simp [bvs, List.map_flatMap]
  have h : bvs iv.val = leQuad32ToBytes (loadBytes iv.val) :=
    (rind.modes.leQuad32ToBytes_leBytesToQuad32 _ (by simp)).symm
  cases d <;> simp only [Bool.false_eq_true, ↓reduceIte, applyMode, VpaesKey.cbc_encrypt,
    VpaesDecKey.cbc_decrypt, WP.spec_ok, flat, h]
  · refine rind.modes.cbc_encrypt_chain alg key _ (fun _ => rfl) _ _ _ (blocks_length _ _) ?_
    intro i hi
    rw [show loadBytes _ = _ from blocks_read bs _ i hi, chain]
    cases i with
    | zero => rfl
    | succ i =>
      rw [ite_eq_right (by omega), Nat.add_sub_cancel, show loadBytes _ = _ from blocks_read bs _ i (by
        change i < bs.val.length; omega)]
      rfl
  · exact rind.modes.cbc_decrypt_chain alg key _ (fun _ => rfl) _ _ _ (blocks_length _ _)
      (fun i hi => blocks_read bs _ i hi)

end vpaes

/-! ## CBC -/

/-- `low::aarch64::aes_cbc::encrypt` is SP 800-38A's CBC encryption of the
blocks, chained from `iv`. -/
theorem aes_cbc_encrypt_spec (alg : Algorithm) (key : List (BitVec 8)) (k : low.aarch64.aes.AesKey)
    (hk : AesIs alg key k) (iv : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize)) :
    low.aarch64.aes_cbc.encrypt k iv blocks ⦃ r =>
      r.val.flatMap (fun b => bvs b.val) =
        cbcEncrypt alg key (bvs iv.val) (blocks.val.flatMap fun b => bvs b.val) ⦄ := by
  rcases hk.2 with h | rfl
  · obtain ⟨hwk, rfl, hwk_is⟩ := h
    cases hwk with
    | Aes128 k =>
      obtain ⟨rfl, hrk⟩ := hwk_is
      simp only [low.aarch64.aes_cbc.encrypt, low.aarch64.aes.AesKey128.impl.round_keys, bind_ok]
      exact hw_encrypt_spec .AES_128 (by simp [nr]) key k.round_keys (by simp [hrk, Function.comp_def]) iv blocks
    | Aes192 k =>
      obtain ⟨rfl, hrk⟩ := hwk_is
      simp only [low.aarch64.aes_cbc.encrypt, low.aarch64.aes.AesKey192.impl.round_keys, bind_ok]
      exact hw_encrypt_spec .AES_192 (by simp [nr]) key k.round_keys (by simp [hrk, Function.comp_def]) iv blocks
    | Aes256 k =>
      obtain ⟨rfl, hrk⟩ := hwk_is
      simp only [low.aarch64.aes_cbc.encrypt, low.aarch64.aes.AesKey256.impl.round_keys, bind_ok]
      exact hw_encrypt_spec .AES_256 (by simp [nr]) key k.round_keys (by simp [hrk, Function.comp_def]) iv blocks
  · exact vpaes.cbc_spec false alg key iv blocks

theorem decrypt_rounds_loop_eq (s : Slice (Std.Array U8 16#usize)) (n : Nat) :
    ∀ i b, s.val.length - i = n →
      low.aarch64.aes_cbc.decrypt_rounds_loop ⟨s, i⟩ b = ok (((s.val.drop i).map (fun k => loadBytes k.val)).foldl aesdImc' b) := by
  induction n with
  | zero =>
    intro i b hn
    unfold low.aarch64.aes_cbc.decrypt_rounds_loop
    rw [loop_done (z := b)]
    · simp [List.drop_eq_nil_of_le (show s.val.length ≤ i by omega)]
    · simp only [low.aarch64.aes_cbc.decrypt_rounds_loop.body, core.slice.iter.IteratorSliceIter.next]
      rw [dite_eq_right (by simp [Slice.len]; omega)]
      simp
  | succ n ih =>
    intro i b hn
    have hi : i < s.val.length := by omega
    unfold low.aarch64.aes_cbc.decrypt_rounds_loop
    rw [loop_cont (y := (⟨s, i + 1⟩, aesdImc' b (loadBytes s.val[i].val)))]
    · rw [List.drop_eq_getElem_cons hi, List.map_cons, List.foldl_cons]
      exact ih (i + 1) _ (by omega)
    · simp only [low.aarch64.aes_cbc.decrypt_rounds_loop.body, core.slice.iter.IteratorSliceIter.next]
      rw [dite_eq_left (by simp [Slice.len]; omega)]
      simp [load_eq, core.core_arch.arm_shared.neon.generated.vaesimcq_u8,
        core.core_arch.arm_shared.neon.generated.vaesdq_u8, aesdImc']
      rfl

/-- The inverse cipher's rounds as `AESD` and `AESIMC` run them, all but the
last round key's XOR. -/
def decRounds {N : Usize} (rk : Std.Array (Std.Array U8 16#usize) N) (x : BitVec 128) : BitVec 128 :=
  invSubBytes (invShiftRows (((rk.val.take (N.val - 2)).map (fun k => loadBytes k.val)).foldl aesdImc' x ^^^ loadBytes rk.val[N.val - 2]!.val))

theorem decrypt_rounds_spec {N : Usize} (hN : 2 ≤ N.val) (rk : Std.Array (Std.Array U8 16#usize) N) (b : V) :
    low.aarch64.aes_cbc.decrypt_rounds rk b ⦃ r => r = decRounds rk b ⦄ := by
  have hl : rk.val.length = N.val := by simp
  obtain ⟨i, hi, hiv⟩ := usize_sub_ok N 2#usize (by simp; omega)
  have hiv : i.val = N.val - 2 := by simpa using hiv
  unfold low.aarch64.aes_cbc.decrypt_rounds
  simp only [hi, bind_ok]
  step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec as ⟨s, hs, hsl⟩
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  rw [decrypt_rounds_loop_eq s _ 0 _ rfl, bind_ok]
  step*
  simp only [load_eq, bind_ok, core.core_arch.arm_shared.neon.generated.vaesdq_u8, WP.spec_ok]
  rw [a_post, hs, ← getElem!_pos, hiv, List.drop_zero, decRounds]
  simp [List.slice]

/-- `decRounds` and the last round key's XOR are FIPS 197's decryption under
the key whose `KeyExpansionEIC` round keys are `rk` reversed. -/
theorem decRounds_eq {N : Usize} (alg : Algorithm) (hN : N.val = nr alg + 1) (kw : List (BitVec 32))
    (rk : Std.Array (Std.Array U8 16#usize) N) (hrk : (rk.val.map (fun k => loadBytes k.val)).reverse = eqInvRoundKeys alg (keyToRoundKeys alg kw)) (x : BitVec 128) :
    decRounds rk x ^^^ (loadBytes rk.val[N.val - 1]!.val) = aesDecrypt alg kw x := by
  have hl : rk.val.length = nr alg + 1 := by simp [hN]
  rw [aesDecrypt, ← hrk, eqInvCipher_fold alg _ (by rw [List.length_map, hl]), decRounds, show N.val - 2 = nr alg - 1 by omega,
    show N.val - 1 = nr alg by omega, List.map_take,
    getElem!_pos (rk.val.map _) (nr alg - 1) (by rw [List.length_map, hl]; omega),
    getElem!_pos (rk.val.map _) (nr alg) (by rw [List.length_map, hl]; omega),
    List.getElem_map, List.getElem_map, ← getElem!_pos, ← getElem!_pos]

theorem decrypt_round_8_spec (b : Std.Array V 8#usize) (k : BitVec 128) :
    low.aarch64.aes_cbc.decrypt_round_8 b k ⦃ r => ∀ i < 8, r.val[i]! = aesdImc' b.val[i]! k ⦄ := by
  unfold low.aarch64.aes_cbc.decrypt_round_8 low.aarch64.aes_cbc.decrypt_round_8_loop
  apply range_loop _ 8#usize
    (fun j (b' : Std.Array V 8#usize) => ∀ i < 8, b'.val[i]! = if i < j then aesdImc' b.val[i]! k else b.val[i]!)
  · intro it b' he hlt hP
    have hlt : it.start.val < 8 := by simpa using hlt
    unfold low.aarch64.aes_cbc.decrypt_round_8_loop.body
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
    subst ho
    simp only [core.core_arch.arm_shared.neon.generated.vaesimcq_u8,
      core.core_arch.arm_shared.neon.generated.vaesdq_u8, bind_ok]
    step*
    refine ⟨it', _, rfl, hst, by rw [hen, he], ?_⟩
    intro i hi
    rw [a_post, Std.Array.set_val_eq, getElem!_set _ _ _ (by simp; omega)]
    by_cases h1 : it.start.val = i
    · subst h1
      rw [ite_t rfl, ite_t (by omega), uxt_post, ← getElem!_pos, hP _ hlt, ite_f (by omega)]
      rfl
    · rw [ite_f h1, hP _ hi]
      by_cases h2 : i < it.start.val
      · rw [ite_t h2, ite_t (by omega)]
      · rw [ite_f h2, ite_f (by omega)]
  · intro it b' he hst hP
    unfold low.aarch64.aes_cbc.decrypt_round_8_loop.body
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
    subst ho
    simp only [WP.spec_ok]
    refine ⟨b', rfl, ?_⟩
    intro i hi
    rw [hP _ hi, ite_t (by simp at hst; omega)]
  · rfl
  · simp
  · intro i hi; simp

/-- `decrypt_8` decrypts eight blocks, each XORed with the one before it, the
first with `prev`, and returns the last ciphertext block. -/
theorem decrypt_8_spec {N : Usize} (hN : 3 ≤ N.val) (rk : Std.Array (Std.Array U8 16#usize) N) (prev : V)
    (chunk : Std.Array (Std.Array U8 16#usize) 8#usize) :
    low.aarch64.aes_cbc.decrypt_8 rk prev chunk ⦃ next chunk' =>
      next = loadBytes (chunk.val[7]!).val ∧
      ∀ j < 8, chunk'.val[j]! = storeBytes (decRounds rk (loadBytes (chunk.val[j]!).val) ^^^
        ((loadBytes rk.val[N.val - 1]!.val) ^^^ if j = 0 then prev else loadBytes (chunk.val[j - 1]!).val)) ⦄ := by
  have hl : rk.val.length = N.val := by simp
  obtain ⟨i, hi, hiv⟩ := usize_sub_ok N 1#usize (by simp; omega)
  have hiv : i.val = N.val - 1 := by simpa using hiv
  obtain ⟨i1, hi1, hi1v⟩ := usize_sub_ok N 2#usize (by simp; omega)
  have hi1v : i1.val = N.val - 2 := by simpa using hi1v
  unfold low.aarch64.aes_cbc.decrypt_8
  simp only [hi, hi1, bind_ok]
  step as ⟨last, hlast⟩
  rw [← getElem!_pos, hiv] at hlast
  subst hlast
  rw [load_eq, bind_ok]
  -- The eight ciphertext blocks.
  apply WP.spec_bind (Pₘ := fun b1 : Std.Array V 8#usize => ∀ j < 8, b1.val[j]! = loadBytes (chunk.val[j]!).val)
  · unfold low.aarch64.aes_cbc.decrypt_8_loop0
    apply range_loop _ 8#usize (fun r (b' : Std.Array V 8#usize) =>
      ∀ j < 8, b'.val[j]! = if j < r then loadBytes (chunk.val[j]!).val else prev)
    · intro it b' he hlt hP
      have hlt : it.start.val < 8 := by simpa using hlt
      unfold low.aarch64.aes_cbc.decrypt_8_loop0.body
      step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      simp only [load_eq, bind_ok]
      step*
      refine ⟨it', _, rfl, hst, by rw [hen, he], ?_⟩
      intro j hj
      rw [a1_post, Std.Array.set_val_eq, getElem!_set _ _ _ (by simp; omega)]
      by_cases h1 : it.start.val = j
      · subst h1
        rw [ite_t rfl, ite_t (by omega), a_post, ← getElem!_pos]
      · rw [ite_f h1, hP _ hj]
        by_cases h2 : j < it.start.val
        · rw [ite_t h2, ite_t (by omega)]
        · rw [ite_f h2, ite_f (by omega)]
    · intro it b' he hst hP
      unfold low.aarch64.aes_cbc.decrypt_8_loop0.body
      step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      refine ⟨b', rfl, ?_⟩
      intro j hj
      rw [hP _ hj, ite_t (by simp at hst; omega)]
    · rfl
    · simp
    · intro j hj
      rw [Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
      simp [hj]
  intro b1 hb1
  step as ⟨next, hnext⟩
  rw [← getElem!_pos, hb1 7 (by decide)] at hnext
  subst hnext
  -- Their rounds but the last.
  apply WP.spec_bind (Pₘ := fun b2 : Std.Array V 8#usize =>
    ∀ j < 8, b2.val[j]! = ((rk.val.take (N.val - 2)).map (fun k => loadBytes k.val)).foldl aesdImc' (loadBytes (chunk.val[j]!).val))
  · unfold low.aarch64.aes_cbc.decrypt_8_loop1
    apply range_loop _ i1 (fun r (b' : Std.Array V 8#usize) =>
      ∀ j < 8, b'.val[j]! = ((rk.val.take r).map (fun k => loadBytes k.val)).foldl aesdImc' (loadBytes (chunk.val[j]!).val))
    · intro it b' he hlt hP
      unfold low.aarch64.aes_cbc.decrypt_8_loop1.body
      step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      step as ⟨a, ha⟩
      subst ha
      simp only [load_eq, bind_ok]
      step with decrypt_round_8_spec as ⟨b3, hb3⟩
      refine ⟨it', b3, rfl, hst, by rw [hen, he], ?_⟩
      intro j hj
      rw [hb3 j hj, hP j hj, List.take_add_one, List.map_append, List.foldl_append,
        List.getElem?_eq_getElem (show it.start.val < rk.val.length by rw [← he] at hlt; omega)]
      rfl
    · intro it b' he hst hP
      unfold low.aarch64.aes_cbc.decrypt_8_loop1.body
      step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      refine ⟨b', rfl, ?_⟩
      intro j hj
      rw [hP j hj, hst, hi1v]
    · rfl
    · simp
    · intro j hj; simp [hb1 j hj]
  intro b2 hb2
  -- The last round's `AESD` and the chaining XOR, backwards.
  apply WP.spec_bind (Pₘ := fun c' : Std.Array (Std.Array U8 16#usize) 8#usize =>
    ∀ j < 8, c'.val[j]! = storeBytes (decRounds rk (loadBytes (chunk.val[j]!).val) ^^^
      ((loadBytes rk.val[N.val - 1]!.val) ^^^ if j = 0 then prev else loadBytes (chunk.val[j - 1]!).val)))
  swap
  · intro c' hc'
    simp only [WP.spec_ok]
    exact ⟨rfl, hc'⟩
  unfold low.aarch64.aes_cbc.decrypt_8_loop2
  apply range_loop _ 8#usize (fun r (c' : Std.Array (Std.Array U8 16#usize) 8#usize) =>
    ∀ j < 8, c'.val[j]! = if 8 - r ≤ j then storeBytes (decRounds rk (loadBytes (chunk.val[j]!).val) ^^^
        ((loadBytes rk.val[N.val - 1]!.val) ^^^ if j = 0 then prev else loadBytes (chunk.val[j - 1]!).val))
      else chunk.val[j]!)
  · intro it c' he hlt hP
    have hlt : it.start.val < 8 := by simpa using hlt
    unfold low.aarch64.aes_cbc.decrypt_8_loop2.body
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
    subst ho
    step as ⟨j, hj⟩
    have hj : j.val = 7 - it.start.val := by simpa using hj
    apply WP.spec_bind (Pₘ := fun chain : V => chain = if j.val = 0 then prev else loadBytes (chunk.val[j.val - 1]!).val)
    · by_cases hz : j = 0#usize
      · have : j.val = 0 := by simp [hz]
        rw [ite_t hz, WP.spec_ok, ite_t this]
      · have : j.val ≠ 0 := fun h => hz (by scalar_tac)
        rw [ite_f hz, ite_f this]
        step as ⟨j1, hj1⟩
        step as ⟨a, ha⟩
        rw [← getElem!_pos, hP _ (by omega), ite_f (by omega), hj1] at ha
        subst ha
        rw [load_eq, WP.spec_ok]
    intro chain hchain
    step as ⟨u, hu⟩
    step as ⟨u1, hu1⟩
    rw [← getElem!_pos, hb2 _ (by omega)] at hu
    rw [← getElem!_pos, hi1v] at hu1
    subst hu hu1
    simp only [load_eq, core.core_arch.arm_shared.neon.generated.vaesdq_u8,
      core.core_arch.arm_shared.neon.generated.veorq_u8, store_eq, bind_ok]
    step as ⟨c2, hc2⟩
    refine ⟨it', c2, rfl, hst, by rw [hen, he], ?_⟩
    intro k hk
    rw [hc2, Std.Array.set_val_eq, getElem!_set _ _ _ (by simp; omega)]
    by_cases h1 : j.val = k
    · subst h1
      rw [ite_t rfl, ite_t (show 8 - (it.start.val + 1) ≤ j.val by omega), hchain, decRounds]
    · rw [ite_f h1, hP _ hk]
      by_cases h2 : 8 - it.start.val ≤ k
      · rw [ite_t h2, ite_t (show 8 - (it.start.val + 1) ≤ k by omega)]
      · rw [ite_f h2, ite_f (show ¬ 8 - (it.start.val + 1) ≤ k by omega)]
  · intro it c' he hst hP
    unfold low.aarch64.aes_cbc.decrypt_8_loop2.body
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
    subst ho
    simp only [WP.spec_ok]
    refine ⟨c', rfl, ?_⟩
    intro j hj
    rw [hP _ hj, ite_t (show 8 - it.start.val ≤ j by simp at hst; omega)]
  · rfl
  · simp
  · intro j hj
    have : ¬ 8 ≤ j := by omega
    simp [this]

theorem leQuad32ToBytes_leBytesToQuad32 (l : List (BitVec 8)) (hl : l.length = 16) :
    leQuad32ToBytes (leBytesToQuad32 l) = l := by
  apply List.ext_getElem (by rw [length_leQuad32ToBytes, hl])
  intro i h1 h2
  rw [length_leQuad32ToBytes] at h1
  rw [← getElem!_pos, ← getElem!_pos, leQuad32ToBytes_getElem! _ h1, byte_leBytesToQuad32 _ h1]

theorem zipWith_leQuad32ToBytes (q : BitVec 128) (c : List (BitVec 8)) (hc : c.length = 16) :
    List.zipWith (· ^^^ ·) (leQuad32ToBytes q) c = leQuad32ToBytes (q ^^^ leBytesToQuad32 c) := by
  rw [← leQuad32ToBytes_leBytesToQuad32 (List.zipWith _ _ _) (by simp [length_leQuad32ToBytes, hc]),
    leBytesToQuad32_zipWith _ _ (length_leQuad32ToBytes q) hc, leBytesToQuad32_leQuad32ToBytes']

theorem loadBytes_eq (a : Std.Array U8 16#usize) : loadBytes a.val = leBytesToQuad32 (blockBytes a) := rfl

/-- One block of CBC decryption: `decRounds`, then the XOR with the last
round key and the chaining block `cB`. -/
theorem dec_block {N : Usize} (alg : Algorithm) (hN : N.val = nr alg + 1) (key : List (BitVec 8))
    (rk : Std.Array (Std.Array U8 16#usize) N)
    (hrk : (rk.val.map (fun k => loadBytes k.val)).reverse = eqInvRoundKeys alg (keyToRoundKeys alg (seqNat8ToSeqNat32LE key)))
    (a : Std.Array U8 16#usize) (cB rest : List (BitVec 8)) (hcB : cB.length = 16) :
    blockBytes (storeBytes (decRounds rk (loadBytes a.val) ^^^ ((loadBytes rk.val[N.val - 1]!.val) ^^^ leBytesToQuad32 cB))) ++
      cbcDecrypt alg key (blockBytes a) rest = cbcDecrypt alg key cB (blockBytes a ++ rest) := by
  rw [cbcDecrypt_cons _ _ _ _ _ (bvs_length_16 a), aesBlockDecrypt, zipWith_leQuad32ToBytes _ _ hcB,
    bvs_storeBytes, ← BitVec.xor_assoc, decRounds_eq alg hN _ rk hrk, loadBytes_eq]

/-- A run of blocks of CBC decryption, each chained from the one before it,
the first from `cB`. -/
theorem dec_chain {N : Usize} (alg : Algorithm) (hN : N.val = nr alg + 1) (key : List (BitVec 8))
    (rk : Std.Array (Std.Array U8 16#usize) N)
    (hrk : (rk.val.map (fun k => loadBytes k.val)).reverse = eqInvRoundKeys alg (keyToRoundKeys alg (seqNat8ToSeqNat32LE key)))
    (R : List (BitVec 8)) :
    ∀ (xs ds : List (Std.Array U8 16#usize)) (cB : List (BitVec 8)), cB.length = 16 →
      ds.length = xs.length →
      (∀ j < xs.length, ds[j]! = storeBytes (decRounds rk (loadBytes (xs[j]!).val) ^^^
        ((loadBytes rk.val[N.val - 1]!.val) ^^^ if j = 0 then leBytesToQuad32 cB else loadBytes (xs[j - 1]!).val))) →
      ds.flatMap blockBytes ++ cbcDecrypt alg key ((cB :: xs.map blockBytes).getLast (by simp)) R =
        cbcDecrypt alg key cB (xs.flatMap blockBytes ++ R)
  | [], ds, cB, _, hl, _ => by
    rw [List.length_nil, List.length_eq_zero_iff] at hl
    subst hl
    simp
  | a :: xs, [], cB, _, hl, _ => by simp at hl
  | a :: xs, d :: ds, cB, hcB, hl, hd => by
    have h0 : d = storeBytes (decRounds rk (loadBytes a.val) ^^^ ((loadBytes rk.val[N.val - 1]!.val) ^^^ leBytesToQuad32 cB)) := by
      simpa using hd 0 (by simp)
    have ih := dec_chain alg hN key rk hrk R xs ds (blockBytes a) (bvs_length_16 a) (by simpa using hl) (by
      intro j hj
      have := hd (j + 1) (by simp; omega)
      cases j with
      | zero => simpa [loadBytes_eq] using this
      | succ j => simpa using this)
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc,
      ← dec_block alg hN key rk hrk a cB _ hcB, ← ih, h0]
    simp only [List.map_cons, List.getLast_cons_cons]

/-- Eight blocks of CBC decryption xs `decrypt_8_spec` gives them. -/
theorem dec_chunk {N : Usize} (alg : Algorithm) (hN : N.val = nr alg + 1) (key : List (BitVec 8))
    (rk : Std.Array (Std.Array U8 16#usize) N)
    (hrk : (rk.val.map (fun k => loadBytes k.val)).reverse = eqInvRoundKeys alg (keyToRoundKeys alg (seqNat8ToSeqNat32LE key)))
    (ch ch' : Std.Array (Std.Array U8 16#usize) 8#usize) (cB : List (BitVec 8)) (hcB : cB.length = 16)
    (R : List (BitVec 8))
    (h : ∀ j < 8, ch'.val[j]! = storeBytes (decRounds rk (loadBytes (ch.val[j]!).val) ^^^
        ((loadBytes rk.val[N.val - 1]!.val) ^^^ if j = 0 then leBytesToQuad32 cB else loadBytes (ch.val[j - 1]!).val))) :
    ch'.val.flatMap blockBytes ++ cbcDecrypt alg key (blockBytes ch.val[7]!) R =
      cbcDecrypt alg key cB (ch.val.flatMap blockBytes ++ R) := by
  rw [← dec_chain alg hN key rk hrk R ch.val ch'.val cB hcB (by simp) (by simpa using h)]
  have : (cB :: ch.val.map blockBytes).getLast (by simp) = blockBytes ch.val[7]! := by
    rw [List.getLast_eq_getElem, getElem!_pos ch.val 7 (by simp)]
    simp
  rw [this]

/-- The chunks `as_chunks_mut` splits off are the slice's start. -/
theorem flatMap_chunks {T : Type} [Inhabited T] {M : Usize} :
    ∀ (cs : List (Std.Array T M)) (s : List T),
      (∀ i < cs.length, (cs[i]!).val = (s.drop (i * M.val)).take M.val) →
      cs.flatMap (·.val) = s.take (cs.length * M.val)
  | [], s, _ => by simp
  | c :: cs, s, h => by
    have h0 : c.val = s.take M.val := by simpa using h 0 (by simp)
    have ih := flatMap_chunks cs (s.drop M.val) (fun i hi => by
      have := h (i + 1) (by simp; omega)
      simpa [List.drop_drop, Nat.add_mul, Nat.add_comm] using this)
    rw [List.flatMap_cons, h0, ih, List.length_cons,
      show (cs.length + 1) * M.val = M.val + cs.length * M.val by rw [Nat.succ_mul, Nat.add_comm],
      List.take_add]

theorem length_flatMap_val {T : Type} {M : Usize} (cs : List (Std.Array T M)) :
    (cs.flatMap (·.val)).length = cs.length * M.val := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.flatMap_cons, List.length_append, ih, c.property, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem hw_decrypt_spec {N : Usize} (alg : Algorithm) (hN : N.val = nr alg + 1) (key : List (BitVec 8))
    (rk : Std.Array (Std.Array U8 16#usize) N)
    (hrk : (rk.val.map (fun k => loadBytes k.val)).reverse = eqInvRoundKeys alg (keyToRoundKeys alg (seqNat8ToSeqNat32LE key)))
    (iv : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize)) :
    low.aarch64.aes_cbc.hw_decrypt rk iv blocks ⦃ r =>
      r.val.flatMap blockBytes = cbcDecrypt alg key (blockBytes iv) (blocks.val.flatMap blockBytes) ⦄ := by
  have hnr : 2 ≤ nr alg := by cases alg <;> decide
  obtain ⟨i, hi, hiv⟩ := usize_sub_ok N 1#usize (by simp; omega)
  have hiv : i.val = N.val - 1 := by simpa using hiv
  unfold low.aarch64.aes_cbc.hw_decrypt
  simp only [hi, bind_ok, load_eq]
  step as ⟨last, hlast⟩
  rw [← getElem!_pos, hiv] at hlast
  subst hlast
  step with as_chunks_mut_spec 8#usize blocks (by simp) as ⟨chunks, tail, back, hcl, hci, htl, hback⟩
  have hcl' : chunks.val.length = blocks.val.length / 8 := by simpa using hcl
  have htl' : tail.val = blocks.val.drop (blocks.val.length / 8 * 8) := by simpa using htl
  have hjoin : blocks.val.flatMap blockBytes =
      chunks.val.flatMap (fun ch => ch.val.flatMap blockBytes) ++ tail.val.flatMap blockBytes := by
    have h1 := flatMap_chunks (M := 8#usize) chunks.val blocks.val (fun i hi => by simpa using hci i hi)
    have h1' : chunks.val.flatMap (·.val) = blocks.val.take (blocks.val.length / 8 * 8) := by
      simpa [hcl'] using h1
    rw [← List.flatMap_assoc, h1', htl', ← List.flatMap_append, List.take_append_drop]
  -- The eight-block chunks.
  apply WP.spec_bind (Pₘ := fun st : V × Slice (Std.Array (Std.Array U8 16#usize) 8#usize) =>
    st.2.val.length = chunks.val.length ∧ ∃ cB : List (BitVec 8), cB.length = 16 ∧ st.1 = leBytesToQuad32 cB ∧
      cbcDecrypt alg key (blockBytes iv) (blocks.val.flatMap blockBytes) =
        st.2.val.flatMap (fun ch => ch.val.flatMap blockBytes) ++
          cbcDecrypt alg key cB (tail.val.flatMap blockBytes))
  · unfold low.aarch64.aes_cbc.hw_decrypt_loop0
    apply range_loop _ (Slice.len chunks)
      (fun c (st : V × Slice (Std.Array (Std.Array U8 16#usize) 8#usize)) =>
        st.2.val.length = chunks.val.length ∧ st.2.val.drop c = chunks.val.drop c ∧
        ∃ cB : List (BitVec 8), cB.length = 16 ∧ st.1 = leBytesToQuad32 cB ∧
          cbcDecrypt alg key (blockBytes iv) (blocks.val.flatMap blockBytes) =
            (st.2.val.take c).flatMap (fun ch => ch.val.flatMap blockBytes) ++
              cbcDecrypt alg key cB ((chunks.val.drop c).flatMap (fun ch => ch.val.flatMap blockBytes) ++
                tail.val.flatMap blockBytes))
    · rintro it ⟨pv, cs⟩ he hlt ⟨hlen, hdrop, cB, hcB, hpv, hW⟩
      simp only at hlen hdrop hpv hW
      subst hpv
      have hlt : it.start.val < chunks.val.length := by simpa [he] using hlt
      unfold low.aarch64.aes_cbc.hw_decrypt_loop0.body
      step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      step as ⟨a, bk, ha, hbk⟩
      rw [← getElem!_pos, getElem!_of_drop_eq hdrop] at ha
      subst ha hbk
      step with decrypt_8_spec (N := N) (by omega) as ⟨next, ch', hnext, hch'⟩
      refine ⟨it', (next, cs.set it.start ch'), rfl, hst, by rw [hen, he], ?_⟩
      have hp : chunks.val.drop it.start.val =
          chunks.val[it.start.val]! :: chunks.val.drop (it.start.val + 1) := by
        rw [List.drop_eq_getElem_cons hlt, getElem!_pos]
      simp only [Slice.set_val_eq]
      refine ⟨by simp [hlen], by rw [drop_set_succ, ← List.drop_drop, hdrop, List.drop_drop], _, bvs_length_16 _,
        by rw [hnext, loadBytes_eq], ?_⟩
      rw [hW, take_set_succ _ _ _ (by omega), hp]
      simp only [List.flatMap_cons, List.flatMap_nil, List.flatMap_append, List.append_nil, List.append_assoc]
      rw [← dec_chunk alg hN key rk hrk _ ch' cB hcB _ hch']
    · rintro it ⟨pv, cs⟩ he hst ⟨hlen, hdrop, cB, hcB, hpv, hW⟩
      simp only at hlen hdrop hpv hW
      have hst : it.start.val = chunks.val.length := by simpa [he] using hst
      unfold low.aarch64.aes_cbc.hw_decrypt_loop0.body
      step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      refine ⟨(pv, cs), rfl, hlen, cB, hcB, hpv, ?_⟩
      rw [hW, hst, List.drop_length, List.flatMap_nil, List.nil_append, List.take_of_length_le (by omega)]
    · rfl
    · simp
    · refine ⟨rfl, rfl, blockBytes iv, by simp, loadBytes_eq iv, ?_⟩
      simp [hjoin]
  rintro ⟨prev1, chunks1⟩ ⟨hlen1, cB1, hcB1, hprev1, hW1⟩
  simp only at hlen1 hprev1 hW1 ⊢
  -- The blocks left over.
  apply WP.spec_bind (Pₘ := fun tl : Slice (Std.Array U8 16#usize) =>
    tl.val.length = tail.val.length ∧
      cbcDecrypt alg key cB1 (tail.val.flatMap blockBytes) = tl.val.flatMap blockBytes)
  · unfold low.aarch64.aes_cbc.hw_decrypt_loop1
    apply range_loop _ (Slice.len tail)
      (fun t (st : V × Slice (Std.Array U8 16#usize)) =>
        st.2.val.length = tail.val.length ∧ st.2.val.drop t = tail.val.drop t ∧
        ∃ cB : List (BitVec 8), cB.length = 16 ∧ st.1 = leBytesToQuad32 cB ∧
          cbcDecrypt alg key cB1 (tail.val.flatMap blockBytes) =
            (st.2.val.take t).flatMap blockBytes ++ cbcDecrypt alg key cB ((tail.val.drop t).flatMap blockBytes))
    · rintro it ⟨pv, tl⟩ he hlt ⟨hlen, hdrop, cB, hcB, hpv, hW⟩
      simp only at hlen hdrop hpv hW
      subst hpv
      have hlt : it.start.val < tail.val.length := by simpa [he] using hlt
      unfold low.aarch64.aes_cbc.hw_decrypt_loop1.body
      step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, it', ho, hst, hen⟩
      subst ho
      step as ⟨a, ha⟩
      rw [← getElem!_pos, getElem!_of_drop_eq hdrop] at ha
      subst ha
      simp only [load_eq, bind_ok]
      step with decrypt_rounds_spec (N := N) (by omega) as ⟨b, hb⟩
      subst hb
      simp only [core.core_arch.arm_shared.neon.generated.veorq_u8, store_eq, bind_ok]
      step as ⟨s', hs'⟩
      refine ⟨it', (_, s'), rfl, hst, by rw [hen, he], ?_⟩
      have hp : tail.val.drop it.start.val = tail.val[it.start.val]! :: tail.val.drop (it.start.val + 1) := by
        rw [List.drop_eq_getElem_cons hlt, getElem!_pos]
      rw [hs', Slice.set_val_eq]
      refine ⟨by simp [hlen], by rw [drop_set_succ, ← List.drop_drop, hdrop, List.drop_drop], _, bvs_length_16 _,
        loadBytes_eq _, ?_⟩
      rw [hW, take_set_succ _ _ _ (by omega), hp]
      simp only [List.flatMap_cons, List.flatMap_nil, List.flatMap_append, List.append_nil, List.append_assoc]
      rw [← dec_block alg hN key rk hrk _ cB _ hcB]
    · rintro it ⟨pv, tl⟩ he hst ⟨hlen, hdrop, cB, hcB, hpv, hW⟩
      simp only at hlen hdrop hpv hW
      have hst : it.start.val = tail.val.length := by simpa [he] using hst
      unfold low.aarch64.aes_cbc.hw_decrypt_loop1.body
      step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, it', ho, hit⟩
      subst ho
      simp only [WP.spec_ok]
      refine ⟨tl, rfl, hlen, ?_⟩
      rw [hW, hst, List.drop_length, List.flatMap_nil, cbcDecrypt_nil, List.append_nil,
        List.take_of_length_le (by omega)]
    · rfl
    · simp
    · refine ⟨rfl, rfl, cB1, hcB1, hprev1, by simp⟩
  rintro tail1 ⟨hlen2, hW2⟩
  have hbound : (chunks1.val.flatMap (·.val) ++ tail1.val).length ≤ Usize.max := by
    have h1 := Slice.length_ineq blocks
    have h2 := Nat.div_mul_le_self blocks.val.length 8
    rw [List.length_append, length_flatMap_val, hlen1, hlen2, hcl', htl', List.length_drop,
      show (8#usize).val = 8 by simp]
    omega
  rw [WP.spec_ok, hback _ _ hbound, List.flatMap_append, List.flatMap_assoc, hW1, hW2]

/-- `low::aarch64::aes_cbc::decrypt` is SP 800-38A's CBC decryption of the
blocks, chained from `iv`. -/
theorem aes_cbc_decrypt_spec (alg : Algorithm) (key : List (BitVec 8)) (k : low.aarch64.aes.AesDecKey)
    (hk : AesDecIs alg key k) (iv : Std.Array U8 16#usize) (blocks : Slice (Std.Array U8 16#usize)) :
    low.aarch64.aes_cbc.decrypt k iv blocks ⦃ r =>
      r.val.flatMap (fun b => bvs b.val) =
        cbcDecrypt alg key (bvs iv.val) (blocks.val.flatMap fun b => bvs b.val) ⦄ := by
  rcases hk.2 with h | rfl
  · obtain ⟨hwk, rfl, hwk_is⟩ := h
    cases hwk with
    | Aes128 k =>
      obtain ⟨rfl, hrk⟩ := hwk_is
      simp only [low.aarch64.aes_cbc.decrypt]
      exact hw_decrypt_spec .AES_128 (by simp [nr]) key k (load_dec_keys hrk) iv blocks
    | Aes192 k =>
      obtain ⟨rfl, hrk⟩ := hwk_is
      simp only [low.aarch64.aes_cbc.decrypt]
      exact hw_decrypt_spec .AES_192 (by simp [nr]) key k (load_dec_keys hrk) iv blocks
    | Aes256 k =>
      obtain ⟨rfl, hrk⟩ := hwk_is
      simp only [low.aarch64.aes_cbc.decrypt]
      exact hw_decrypt_spec .AES_256 (by simp [nr]) key k (load_dec_keys hrk) iv blocks
  · exact vpaes.cbc_spec true alg key iv blocks

/-! ## CTR -/

/-- `data` XORed with the keystream whose block `j` is `ks j`, from block `m`. -/
def ctrXor (ks : Nat → List (BitVec 8)) (m : Nat) (data : List (BitVec 8)) : List (BitVec 8) :=
  (List.range data.length).map fun i => data[i]! ^^^ (ks (m + i / 16))[i % 16]!

theorem length_ctrXor (ks : Nat → List (BitVec 8)) (m : Nat) (data : List (BitVec 8)) :
    (ctrXor ks m data).length = data.length := by
  simp [ctrXor]

theorem getElem!_ctrXor (ks : Nat → List (BitVec 8)) (m : Nat) (data : List (BitVec 8)) (i : Nat)
    (hi : i < data.length) :
    (ctrXor ks m data)[i]! = data[i]! ^^^ (ks (m + i / 16))[i % 16]! := by
  rw [ctrXor, getElem!_pos _ _ (by simpa using hi)]
  simp

theorem aesCtr_eq (alg : Algorithm) (key : List (BitVec 8)) (m : Nat) (t0 data : List (BitVec 8)) :
    aesCtr alg key m t0 data = ctrXor (fun j => aesBlock alg key (be128 (ctrBlock m (ofBe t0) j))) 0 data := by
  simp [aesCtr, ctrXor]

theorem bvs_getElem! (l : List U8) (i : Nat) (hi : i < l.length) : (bvs l)[i]! = (l[i]!).bv := by
  rw [getElem!_pos (bvs l) i (by simpa using hi), getElem!_pos l i hi, List.getElem_map]

theorem getElem!_append_left' {α : Type _} [Inhabited α] (a b : List α) (i : Nat) (h : i < a.length) :
    (a ++ b)[i]! = a[i]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_left h]

theorem getElem!_append_right' {α : Type _} [Inhabited α] (a b : List α) (i : Nat) (h : a.length ≤ i) :
    (a ++ b)[i]! = b[i - a.length]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_right h]

/-- Byte `i` of chunks of `N` is byte `i % N` of chunk `i / N`. -/
theorem getElem!_flatMap_val {T : Type} [Inhabited T] {N : Usize} (hN : 0 < N.val) :
    ∀ (cs : List (Std.Array T N)) (i : Nat), i < cs.length * N.val →
      (cs.flatMap (·.val))[i]! = (cs[i / N.val]!).val[i % N.val]!
  | [], i, h => by simp at h
  | c :: cs, i, h => by
    rw [List.flatMap_cons]
    by_cases hi : i < N.val
    · rw [getElem!_append_left' _ _ _ (by rw [c.property]; exact hi), Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
      simp
    · rw [getElem!_append_right' _ _ _ (by rw [c.property]; omega), c.property,
        Nat.div_eq_sub_div hN (by omega), Nat.mod_eq_sub_mod (by omega)]
      rw [getElem!_flatMap_val hN cs (i - N.val) (by simp [Nat.succ_mul] at h; omega)]
      simp

/-! ### Counter blocks -/

theorem ofBe_foldl (l : List (BitVec 8)) (a : Nat) :
    l.foldl (fun a b => 256 * a + b.toNat) a = a * 256 ^ l.length + ofBe l := by
  induction l generalizing a with
  | nil => simp [ofBe]
  | cons b l ih =>
    simp only [List.foldl_cons, ofBe, List.length_cons]
    rw [ih, ih (256 * 0 + b.toNat)]
    ring

theorem ofBe_append (a b : List (BitVec 8)) : ofBe (a ++ b) = ofBe a * 256 ^ b.length + ofBe b := by
  rw [ofBe, List.foldl_append, ofBe_foldl]
  rfl

theorem ofBe_single (b : BitVec 8) : ofBe [b] = b.toNat := by
  simp [ofBe]

theorem ofBe_lt (l : List (BitVec 8)) : ofBe l < 256 ^ l.length := by
  induction l using List.reverseRecOn with
  | nil => simp [ofBe]
  | append_singleton l b ih =>
    rw [ofBe_append, ofBe_single, List.length_append, List.length_singleton, pow_add, pow_one]
    have hb : b.toNat < 256 := b.isLt
    have := Nat.mul_le_mul_right 256 (Nat.succ_le_of_lt ih)
    rw [Nat.succ_mul] at this
    omega

/-- Byte `i` of a big-endian integer, with `n` bytes after it. -/
theorem ofBe_digit (l : List (BitVec 8)) (i : Nat) (hi : i < l.length) (n : Nat) (hn : l.length = i + 1 + n) :
    ofBe l / 256 ^ n % 256 = (l[i]).toNat := by
  have hl : l.take i ++ ([l[i]] ++ l.drop (i + 1)) = l := by
    rw [List.singleton_append, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hB : (l.drop (i + 1)).length = n := by simp; omega
  have hx : (l[i]).toNat < 256 := (l[i]).isLt
  have hlt := ofBe_lt (l.drop (i + 1))
  rw [hB] at hlt
  have he : ofBe l = ofBe (l.drop (i + 1)) + (ofBe (l.take i) * 256 + (l[i]).toNat) * 256 ^ n := by
    conv_lhs => rw [← hl]
    rw [ofBe_append, ofBe_append, ofBe_single]
    simp only [List.length_append, List.length_singleton, hB]
    ring
  rw [he, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt, Nat.zero_add]
  omega

theorem be128_ofBe (l : List (BitVec 8)) (hl : l.length = 16) : be128 (ofBe l) = l := by
  apply List.ext_getElem (by simp [be128, hl])
  intro i h1 h2
  simp only [be128, List.getElem_map, List.getElem_range]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← ofBe_digit l i h2 (15 - i) (by omega)]

theorem length_be32 (c : Nat) : (be32 c).length = 4 := by
  simp [be32, be128]

theorem ofBe_be32 (c : Nat) (hc : c < 2 ^ 32) : ofBe (be32 c) = c := by
  have : be32 c = [BitVec.ofNat 8 (c / 256 ^ 3), BitVec.ofNat 8 (c / 256 ^ 2), BitVec.ofNat 8 (c / 256 ^ 1),
      BitVec.ofNat 8 (c / 256 ^ 0)] := by
    simp [be32, be128, List.range_succ]
  rw [this]
  simp [ofBe]
  omega

/-- CTR's counter block `j`, counting in the last four bytes, has the nonce
and the counter plus `j`, modulo `2^32`. -/
theorem ctr_block_eq (n : List (BitVec 8)) (hn : n.length = 12) (c j : Nat) (hc : c < 2 ^ 32) :
    be128 (ctrBlock 32 (ofBe (n ++ be32 c)) j) = n ++ be32 ((c + j) % 2 ^ 32) := by
  rw [← be128_ofBe (n ++ be32 ((c + j) % 2 ^ 32)) (by simp [hn, length_be32])]
  congr 1
  rw [ctrBlock, ofBe_append, ofBe_append, ofBe_be32 _ hc, ofBe_be32 _ (Nat.mod_lt _ (by positivity))]
  simp only [length_be32]
  generalize ofBe n = A
  norm_num
  omega

/-! ### The counter blocks on the vector unit -/

theorem swap_wbyte (x : BitVec 32) (b : Nat) (hb : b < 4) :
    wbyte (x.extractLsb' 0 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 24 8) b =
      x.extractLsb' (8 * (3 - b)) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  obtain rfl | rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  all_goals
    simp only [wbyte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hk]
    try (split_ifs <;> first | omega | (rw [decide_eq_true (by omega), Bool.true_and]; congr 1; omega))

theorem extract_eq_ofNat (x : BitVec 32) (k : Nat) :
    x.extractLsb' (8 * k) 8 = BitVec.ofNat 8 (x.toNat / 256 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, pow_mul]
  norm_num

theorem be32_getElem! (v b : Nat) (hb : b < 4) : (be32 v)[b]! = BitVec.ofNat 8 (v / 256 ^ (3 - b)) := by
  obtain rfl | rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
  all_goals simp [be32, be128, List.range_succ]

/-- Counter block `c` of `aesBlock.ctr8_correct`, from the loaded nonce, is
CTR's: the nonce, then `c` big-endian. -/
theorem ctrIn_eq (nonce : Std.Array U8 12#usize) (c : BitVec 32) :
    aesBlock.ctrIn ((loadBytes nonce.val).setWidth 96) c =
      leBytesToQuad32 (bvs nonce.val ++ be32 c.toNat) := by
  have hn : (bvs nonce.val).length = 12 := by simp
  apply eq_of_byte_eq
  intro k hk
  rw [byte_leBytesToQuad32 _ hk]
  by_cases h : k < 12
  · rw [getElem!_append_left' _ _ _ (by omega), ← byte_leBytesToQuad32 (bvs nonce.val) hk]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [byte, aesBlock.ctrIn, loadBytes, bvs, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
      BitVec.getLsbD_setWidth, hj, decide_true, Bool.true_and, show 8 * k + j < 96 by omega, ↓reduceIte]
  · rw [getElem!_append_right' _ _ _ (by omega), hn, be32_getElem! _ _ (by omega), ← extract_eq_ofNat,
      show 3 - (k - 12) = 3 - (k - 12) from rfl, ← swap_wbyte _ _ (by omega), ← VG.AArch64.rev32]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp only [byte, wbyte, aesBlock.ctrIn, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hj,
      decide_true, Bool.true_and, show ¬ 8 * k + j < 96 by omega, ↓reduceIte,
      show 8 * k + j - 96 = 8 * (k - 12) + j by omega]

/-- The bytes of a stored vector. -/
private theorem storeBytes_getElem! (v : BitVec 128) {k : Nat} (hk : k < 16) :
    ((storeBytes v).val[k]!).bv = (leQuad32ToBytes v)[k]! := by
  rw [storeBytes, Std.Array.from_val, getElem!_pos _ k (by simp [leQuad32ToBytes, hk]), List.getElem_map,
    ← getElem!_pos]

private theorem blocks_length (f : Nat → BitVec 128) :
    (((List.range 8).map fun j => storeBytes (f j)).flatMap (fun b : Std.Array U8 16#usize => b.val)).length = 128 := by
  rw [rind.modes.length_flatMap16]; simp

private theorem blocks_getElem! (f : Nat → BitVec 128) {i : Nat} (hi : i < 128) :
    ((((List.range 8).map fun j => storeBytes (f j)).flatMap (fun b : Std.Array U8 16#usize => b.val))[i]!).bv =
      byte (f (i / 16)) (i % 16) := by
  rw [rind.modes.getElem!_flatMap16 _ (by simp; omega), getElem!_pos _ (i / 16) (by simp; omega),
    List.getElem_map, List.getElem_range, storeBytes_getElem! _ (Nat.mod_lt _ (by norm_num)),
    leQuad32ToBytes_getElem! _ (Nat.mod_lt _ (by norm_num))]

private theorem getElem!_mapIdx' {α β : Type _} [Inhabited α] [Inhabited β] (f : Nat → α → β) (l : List α)
    {q : Nat} (hq : q < l.length) : (l.mapIdx f)[q]! = f q l[q]! := by
  rw [getElem!_pos _ q (by simpa using hq), List.getElem_mapIdx, getElem!_pos l q hq]

private theorem ctr_chunks_spec {N : Usize} (alg : Algorithm) (hN : N.val = nr alg + 1)
    (key : List (BitVec 8)) (rk : Std.Array (Std.Array U8 16#usize) N)
    (hrk : rk.val = (keyToRoundKeys alg (seqNat8ToSeqNat32LE key)).map bytesOf)
    (nonce : Std.Array U8 12#usize) (counter : U32) (chunks : Slice (Std.Array U8 128#usize)) :
    ctrChunks nonce rk chunks counter ⦃ out => out.length = chunks.length ∧ ∀ q < chunks.length,
      bvs (out.val[q]!).val = ctrXor (fun j => aesBlock alg key (bvs nonce.val ++ be32 ((counter.val + j) % 2 ^ 32)))
        (8 * q) (bvs (chunks.val[q]!).val) ⦄ := by
  have e (x : BitVec 128) : aesBlock.result false (N.val - 1) x
      (rk.val.map fun k => loadBytes k.val) = aesEncrypt alg (seqNat8ToSeqNat32LE key) x := by
    rw [hrk, aesEncrypt, evalCipher_fold _ _ (by simp [keyToRoundKeys_eq]), hN]
    simp only [List.map_map, Function.comp_def, loadBytes_bytesOf, List.map_id']
    rfl
  simp only [ctrChunks, WP.spec_ok]
  refine ⟨by simp [Slice.from_val], fun q hq => ?_⟩
  have hq' : q < chunks.val.length := hq
  have hc : (chunks.val[q]!).val.length = 128 := (chunks.val[q]!).property
  rw [Slice.from_val, getElem!_mapIdx' _ _ hq', Std.Array.from_val]
  apply ext_getElem! (by rw [bvs, List.length_map, blocks_length, length_ctrXor, bvs, List.length_map, hc])
  intro i hi
  rw [bvs, List.length_map, blocks_length] at hi
  rw [bvs_getElem! _ _ (by rw [blocks_length]; exact hi), blocks_getElem! _ hi, byte_xor,
    getElem!_ctrXor _ _ _ _ (by rw [bvs, List.length_map, hc]; exact hi), bvs_getElem! _ _ (by rw [hc]; exact hi),
    loadBytes, byte_leBytesToQuad32 _ (Nat.mod_lt _ (by norm_num)),
    rind.modes.getElem!_bvs _ (by simp; omega), getElem!_take_drop _ _ _ _ (Nat.mod_lt _ (by norm_num)),
    show 16 * (i / 16) + i % 16 = i by omega, aesBlock.keystream, e, ctrIn_eq, aesBlock,
    leQuad32ToBytes_getElem! _ (Nat.mod_lt _ (by norm_num))]
  congr 6
  have := counter.bv.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  show (counter.bv.toNat + (8 * q + i / 16) % 2 ^ 32) % 2 ^ 32 = (counter.bv.toNat + (8 * q + i / 16)) % 2 ^ 32
  omega

/-- The assembly CTR kernels XOR CTR's keystream into each chunk, from the
counter eight blocks on a chunk. -/
theorem ctr8_spec (alg : Algorithm) (key : List (BitVec 8)) (hk : low.aarch64.aes.HwKey)
    (h : HwKeyIs alg (seqNat8ToSeqNat32LE key) hk) (nonce : Std.Array U8 12#usize) (counter : U32)
    (chunks : Slice (Std.Array U8 128#usize)) :
    low.aarch64.aes.HwKey.Insts.RindLowGenericCtrCtr8.ctr8 hk nonce counter chunks ⦃ out =>
      out.length = chunks.length ∧ ∀ q < chunks.length,
        bvs (out.val[q]!).val = ctrXor (fun j => aesBlock alg key (bvs nonce.val ++ be32 ((counter.val + j) % 2 ^ 32)))
          (8 * q) (bvs (chunks.val[q]!).val) ⦄ := by
  cases hk with
  | Aes128 k =>
    obtain ⟨rfl, hrk⟩ := h
    simpa only [low.aarch64.aes.HwKey.Insts.RindLowGenericCtrCtr8.ctr8,
      low.aarch64.aes.AesKey128.impl.round_keys, low.aarch64.aes_ctr.aes128_ctr8, bind_ok] using
      (ctr_chunks_spec .AES_128 (by simp [nr]) key k.round_keys hrk nonce counter chunks)
  | Aes192 k =>
    obtain ⟨rfl, hrk⟩ := h
    simpa only [low.aarch64.aes.HwKey.Insts.RindLowGenericCtrCtr8.ctr8,
      low.aarch64.aes.AesKey192.impl.round_keys, low.aarch64.aes_ctr.aes192_ctr8, bind_ok] using
      (ctr_chunks_spec .AES_192 (by simp [nr]) key k.round_keys hrk nonce counter chunks)
  | Aes256 k =>
    obtain ⟨rfl, hrk⟩ := h
    simpa only [low.aarch64.aes.HwKey.Insts.RindLowGenericCtrCtr8.ctr8,
      low.aarch64.aes.AesKey256.impl.round_keys, low.aarch64.aes_ctr.aes256_ctr8, bind_ok] using
      (ctr_chunks_spec .AES_256 (by simp [nr]) key k.round_keys hrk nonce counter chunks)

/-- A counter block built in a vector holding the nonce: the nonce, then the
counter's bytes big-endian, which `swap_bytes` makes of its little-endian lane. -/
theorem ctr_vec (nonce : Std.Array U8 12#usize) (base : List U8) (hb : base.length = 16)
    (hbase : ∀ i < 12, base[i]! = nonce.val[i]!) (x : BitVec 32) :
    (ofLanes32 fun i => if i = 3 then
        x.extractLsb' 0 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 24 8
      else lane32 (loadBytes base) i) = leBytesToQuad32 (bvs nonce.val ++ be32 x.toNat) := by
  apply eq_of_byte_eq
  intro i hi
  rw [byte_ofLanes32 _ hi, byte_leBytesToQuad32 _ hi]
  have hn : (bvs nonce.val).length = 12 := by simp
  by_cases h : i < 12
  · rw [ite_f (show i / 4 ≠ 3 by omega), wbyte_lane32 _ _ (by omega), show 4 * (i / 4) + i % 4 = i by omega,
      loadBytes, byte_leBytesToQuad32 _ hi, getElem!_append_left' _ _ _ (by omega),
      bvs_getElem! base i (by omega), bvs_getElem! nonce.val i (by simp; omega), hbase i h]
  · rw [ite_t (show i / 4 = 3 by omega), getElem!_append_right' _ _ _ (by omega), hn,
      swap_wbyte _ _ (by omega), extract_eq_ofNat, be32_getElem! _ _ (by omega),
      show 3 - i % 4 = 3 - (i - 12) by omega]

theorem getElem!_take_drop {α : Type _} [Inhabited α] (l : List α) (a n k : Nat) (hk : k < n) :
    ((l.drop a).take n)[k]! = l[a + k]! := by
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_drop, hk]

/-- `by8` runs `ctr8` on the 128-byte chunks, then on the rest padded with
zeros, counting the counter up by eight blocks a chunk: CTR over the whole
input, whichever keystream `ctr8` XORs. -/
theorem by8_spec {T : Type} (inst : low.generic.ctr.Ctr8 T) (key : T) (nonce : Std.Array U8 12#usize)
    (counter : U32) (inout : Slice U8) (ks : Nat → List (BitVec 8))
    (hctr : ∀ (m : Nat) (ctr : U32) (cs : Slice (Std.Array U8 128#usize)),
      ctr.val = (counter.val + 8 * m) % 2 ^ 32 →
      inst.ctr8 key nonce ctr cs ⦃ out => out.length = cs.length ∧
        ∀ q < cs.length, bvs (out.val[q]!).val = ctrXor ks (8 * (m + q)) (bvs (cs.val[q]!).val) ⦄) :
    low.generic.ctr.by8 inst key nonce counter inout ⦃ r => bvs r.val = ctrXor ks 0 (bvs inout.val) ⦄ := by
  unfold low.generic.ctr.by8
  step with as_chunks_mut_spec 128#usize inout (by simp) as ⟨chunks, tail, back, hcl, hci, htl, hback⟩
  have hcl' : chunks.val.length = inout.val.length / 128 := by simpa using hcl
  have htl' : tail.val = inout.val.drop (inout.val.length / 128 * 128) := by simpa using htl
  have hci' : ∀ q < chunks.val.length, (chunks.val[q]!).val = (inout.val.drop (q * 128)).take 128 := by
    intro q hq
    simpa using hci q hq
  have htlen : tail.val.length = inout.val.length - chunks.val.length * 128 := by
    rw [htl', List.length_drop, hcl']
  have hdm := Nat.div_mul_le_self inout.val.length 128
  have hmd : inout.val.length - inout.val.length / 128 * 128 < 128 := by omega
  have hc0 : counter.val = (counter.val + 8 * 0) % 2 ^ 32 := by
    have := counter.bv.isLt
    exact (Nat.mod_eq_of_lt this).symm
  step with hctr 0 counter chunks hc0 as ⟨chunks1, hlen1, hdone1⟩
  have hlen1 : chunks1.val.length = chunks.val.length := hlen1
  -- The whole result, from the chunks and the rest.
  have hfin : ∀ tail1 : Slice U8, tail1.val.length = tail.val.length →
      (∀ t < tail.val.length, (tail1.val[t]!).bv =
        (tail.val[t]!).bv ^^^ (ks (8 * chunks.val.length + t / 16))[t % 16]!) →
      bvs (back (chunks1, tail1)).val = ctrXor ks 0 (bvs inout.val) := by
    intro tail1 htl1 hW
    rw [hback _ _ (by
      rw [List.length_append, length_flatMap_val, hlen1, htl1, htlen]
      have := Slice.length_ineq inout
      simp only [show (128#usize).val = 128 by simp]
      omega)]
    apply ext_getElem! (by
      simp only [length_ctrXor, bvs, List.length_map, List.length_append, length_flatMap_val, hlen1, htl1, htlen,
        show (128#usize).val = 128 by simp]
      omega)
    intro i hi
    have hi' : i < inout.val.length := by
      simp only [bvs, List.length_map, List.length_append, length_flatMap_val, hlen1, htl1, htlen,
        show (128#usize).val = 128 by simp] at hi
      omega
    rw [getElem!_ctrXor _ _ _ _ (by simpa using hi'), bvs_getElem! _ _ hi', Nat.zero_add,
      bvs_getElem! _ _ (by simpa using hi)]
    by_cases hq : i < chunks.val.length * 128
    · rw [getElem!_append_left' _ _ _ (by rw [length_flatMap_val, hlen1]; simpa using hq),
        getElem!_flatMap_val (by simp) _ _ (by rw [hlen1]; simpa using hq)]
      simp only [show (128#usize).val = 128 by simp]
      have hq1 : i / 128 < chunks.val.length := by omega
      rw [← bvs_getElem! (chunks1.val[i / 128]!).val (i % 128) (by
          rw [(chunks1.val[i / 128]!).property]; simp; omega),
        hdone1 _ hq1, getElem!_ctrXor _ _ _ _ (by
          rw [bvs, List.length_map, (chunks.val[i / 128]!).property]; simp; omega),
        bvs_getElem! _ _ (by rw [(chunks.val[i / 128]!).property]; simp; omega), hci' _ hq1,
        getElem!_take_drop _ _ _ _ (by omega), show i / 128 * 128 + i % 128 = i by omega,
        show 8 * (0 + i / 128) + i % 128 / 16 = i / 16 by omega, show i % 128 % 16 = i % 16 by omega]
    · rw [getElem!_append_right' _ _ _ (by rw [length_flatMap_val, hlen1]; simp; omega), length_flatMap_val,
        hlen1]
      simp only [show (128#usize).val = 128 by simp]
      have ht : i - chunks.val.length * 128 < tail.val.length := by omega
      rw [hW _ ht, htl', rind.spec.getElem!_drop', ← hcl', show chunks.val.length * 128 + (i - chunks.val.length * 128) = i by omega,
        show 8 * chunks.val.length + (i - chunks.val.length * 128) / 16 = i / 16 by omega,
        show (i - chunks.val.length * 128) % 16 = i % 16 by omega]
  step as ⟨b, hb⟩
  split
  · rename_i hz
    simp only [WP.spec_ok]
    have hz : tail.val.length = 0 := by simpa [hb] using hz
    exact hfin tail rfl (fun t ht => by omega)
  · rename_i hz
    have hz : tail.val.length ≠ 0 := by simpa [hb] using hz
    have hle : (Slice.len tail).val ≤ 128 := by simp; omega
    simp only [lift, bind_ok]
    step as ⟨a1, bk0, ha1, hbk0⟩
    obtain rfl : a1 = Array.repeat 128#usize 0#u8 := ha1
    step with Array.index_mut_SliceIndexRangeToUsizeSlice (Array.repeat 128#usize 0#u8) { «end» := Slice.len tail }
      (by rw [UScalar.le_equiv]; simpa using hle) as ⟨s, bk, hs, hsl, hbk⟩
    step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s tail (by rw [hsl]; simp) as ⟨s1, hs1⟩
    subst hs1
    simp only [Array.to_slice_mut]
    have hbuf : (bk0 (bk s1)).val = [bk s1] := by rw [hbk0]; rfl
    have hc1 : (core.num.U32.wrapping_add counter
        (core.num.U32.wrapping_mul (UScalar.cast UScalarTy.U32 chunks1.len) 8#u32)).val =
        (counter.val + 8 * chunks.val.length) % 2 ^ 32 := by
      rw [core.num.U32.wrapping_add_val_eq, core.num.U32.wrapping_mul_val_eq, UScalar.cast_val_eq, Slice.len_val,
        show chunks1.length = chunks.val.length from hlen1]
      simp only [UScalar.size, UScalarTy.numBits, show (8#u32).val = 8 from rfl]
      omega
    step with hctr chunks.val.length _ (bk0 (bk s1)).to_slice hc1 as ⟨s3, hl3, hs3⟩
    have hsl1 : (bk0 (bk s1)).to_slice.val = [bk s1] := by rw [Array.to_slice, Slice.from_val, hbuf]
    have hl3' : s3.val.length = 1 := by
      have : s3.val.length = (bk0 (bk s1)).to_slice.val.length := hl3
      rw [this, hsl1]; rfl
    have hfs : ((bk0 (bk s1)).from_slice s3).val = s3.val := Array.from_slice_val _ _ (by rw [hl3']; rfl)
    step with Array.index_usize_spec ((bk0 (bk s1)).from_slice s3) 0#usize (by simp [Std.Array.length, hfs, hl3'])
      as ⟨a3, ha3⟩
    have ha3' : a3 = s3.val[0]! := by rw [ha3, ← getElem!_pos]; simp only [hfs]
    have ha3l : a3.val.length = 128 := a3.property
    step with core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := s1.len } a3.to_slice
      (by simp [Array.to_slice, Slice.from_val, ha3l]; omega) as ⟨s4, hs4, hs4l⟩
    step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 s1 s4 (by rw [hs4l]; simp)
      as ⟨tail1, htail1⟩
    rw [htail1]
    have hs4l' : s4.val.length = s1.val.length := by rw [show s4.val.length = s4.length from rfl, hs4l]; simp
    refine hfin s4 hs4l' (fun t ht => ?_)
    have hb3 : (bvs (s3.val[0]!).val)[t]! = (ctrXor ks (8 * (chunks.val.length + 0))
        (bvs ((bk0 (bk s1)).to_slice.val[0]!).val))[t]! := by
      rw [hs3 0 (by simp [Slice.length, hsl1])]
    have hpad : (bk s1).val.length = 128 := (bk s1).property
    rw [bvs_getElem! _ _ (by rw [← ha3', ha3l]; omega),
      getElem!_ctrXor _ _ _ _ (by simp [bvs, hsl1, hpad]; omega), hsl1, List.getElem!_cons_zero,
      bvs_getElem! _ _ (by rw [hpad]; omega), hbk, Nat.add_zero] at hb3
    rw [hs4, List.getElem!_slice _ _ _ _ ⟨by simp; omega, by simp; omega⟩,
      Nat.zero_add, Array.to_slice, Slice.from_val, ha3', hb3,
      List.getElem!_setSlice!_middle _ _ _ _ (by simp [Std.Array.repeat_val]; omega), Nat.sub_zero]

/-- `low::aarch64::aes_ctr::apply` on a crypto-extension key is SP 800-38A's
CTR mode with the nonce and counter as the first counter block, counting in
its last four bytes. -/
theorem aes_ctr_apply_hw_spec (alg : Algorithm) (key : List (BitVec 8)) (hwk : low.aarch64.aes.HwKey)
    (hwk_is : HwKeyIs alg (seqNat8ToSeqNat32LE key) hwk) (nonce : Std.Array U8 12#usize) (counter : U32)
    (inout : Slice U8) :
    low.aarch64.aes_ctr.apply (.Hw hwk) nonce counter inout ⦃ r =>
      bvs r.val = aesCtr alg key 32 (bvs nonce.val ++ be32 counter.val) (bvs inout.val) ⦄ := by
  have hc : counter.val < 2 ^ 32 := by scalar_tac
  have hn : (bvs nonce.val).length = 12 := by simp
  simp only [low.aarch64.aes_ctr.apply]
  apply WP.spec_mono (by8_spec _ hwk nonce counter inout
    (fun j => aesBlock alg key (be128 (ctrBlock 32 (ofBe (bvs nonce.val ++ be32 counter.val)) j))) ?_)
  · intro r hr
    rw [hr, aesCtr_eq]
  · intro m ctr cs hctr
    apply WP.spec_mono (ctr8_spec alg key hwk hwk_is nonce ctr cs)
    rintro out ⟨hl, hout⟩
    refine ⟨hl, fun q hq => ?_⟩
    have hj : ∀ j, (ctr.val + (8 * q + j)) % 2 ^ 32 = (counter.val + (8 * (m + q) + j)) % 2 ^ 32 := by
      intro j
      rw [hctr]
      omega
    rw [hout q hq]
    simp only [ctrXor, ctr_block_eq _ hn _ _ hc, hj]

/-- CTR with either kind of expanded key. -/
theorem aes_ctr_apply_dispatch (alg : Algorithm) (key : List (BitVec 8)) (k : low.aarch64.aes.AesKey)
    (hk : EncKeyIs alg (seqNat8ToSeqNat32LE key) k) (nonce : Std.Array U8 12#usize) (counter : U32) (inout : Slice U8) :
    low.aarch64.aes_ctr.apply k nonce counter inout ⦃ r =>
      bvs r.val = aesCtr alg key 32 (bvs nonce.val ++ be32 counter.val) (bvs inout.val) ⦄ := by
  rcases hk with ⟨hwk, rfl, hwk_is⟩ | rfl
  · exact aes_ctr_apply_hw_spec alg key hwk hwk_is nonce counter inout
  · have hnl : (bvs nonce.val).length = 12 := by simp
    apply WP.spec_mono (ctr_blocks_spec _ alg key _ (vpaes.ctr32Is alg _) nonce counter inout)
    rintro r ⟨hl, hj⟩
    have hrl : r.val.length = inout.val.length := hl
    apply List.ext_getElem (by simp [aesCtr, bvs, hrl])
    intro j h1 h2
    have hj' : j < inout.length := by simpa [bvs, hrl] using h1
    simp only [aesCtr, List.getElem_map, List.getElem_range]
    rw [rind.modes.be128_ctrBlock _ hnl, aesBlock, rind.modes.getElem!_bvs _ hj', ← hj j hj',
      getElem!_pos r.val j (by rw [hrl]; exact hj')]

theorem aes_ctr_apply_spec (alg : Algorithm) (key : List (BitVec 8)) (k : low.aarch64.aes.AesKey)
    (hk : AesIs alg key k) (nonce : Std.Array U8 12#usize) (counter : U32) (inout : Slice U8) :
    low.aarch64.aes_ctr.apply k nonce counter inout ⦃ r =>
      bvs r.val = aesCtr alg key 32 (bvs nonce.val ++ be32 counter.val) (bvs inout.val) ⦄ :=
  aes_ctr_apply_dispatch alg key k hk.2 nonce counter inout

end rind.aarch64
