module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.BlakeSpec
public import Rind.Argon2.HaclBlake2
public section

/-! # rind's BLAKE2b is HACL*'s

`Blake.hash`, `Rind.Argon2.BlakeSpec`'s unkeyed BLAKE2b, equals
`Rind.Argon2.HaclBlake2`'s transliteration of HACL*'s `Spec.Blake2.blake2b`
without a key, for every message and every digest length HACL* admits.

HACL*'s state is four rows of four words: the chaining value's eight words,
then the IV's, which its compression leaves alone. `flat` reads it as rind's
sixteen-word working vector, and `ofChain` builds it from a chaining value.
-/

namespace Rind.Argon2.Hacl
open Aeneas Aeneas.Std
open rind.hacl.blake2 hiding State Word Row

abbrev HState := rind.hacl.blake2.State

def flat (s : HState) : State := Std.Array.make 16#usize
  [⟨s[0][0]⟩, ⟨s[0][1]⟩, ⟨s[0][2]⟩, ⟨s[0][3]⟩, ⟨s[1][0]⟩, ⟨s[1][1]⟩, ⟨s[1][2]⟩, ⟨s[1][3]⟩,
   ⟨s[2][0]⟩, ⟨s[2][1]⟩, ⟨s[2][2]⟩, ⟨s[2][3]⟩, ⟨s[3][0]⟩, ⟨s[3][1]⟩, ⟨s[3][2]⟩, ⟨s[3][3]⟩]

def ofChain (h : Blake.Chain) : HState :=
  let w (i : Nat) := (h.val[i]!).bv
  #v[#v[w 0, w 1, w 2, w 3], #v[w 4, w 5, w 6, w 7],
     #v[ivTable[0], ivTable[1], ivTable[2], ivTable[3]],
     #v[ivTable[4], ivTable[5], ivTable[6], ivTable[7]]]

/-- A message block's sixteen words, as HACL*'s `block_w`. -/
def msgs (m : State) : Vector (BitVec 64) 16 := Vector.ofFn fun i => (m.val[i.val]!).bv

private theorem usize_val (n : Nat) (h) : (Usize.ofNat n h).val = n := by scalar_tac
private theorem u32_val (n : Nat) (h) : (U32.ofNat n h).val = n := by scalar_tac
private theorem u64_lit (n : Nat) (h) : U64.ofNat n h = ⟨BitVec.ofNat 64 n⟩ := by
  apply U64.bv_eq_imp_eq; simp
private theorem bv_mk (x : BitVec 64) : U64.bv (UScalar.mk x) = x := rfl
private theorem xor_mk (x y : BitVec 64) :
    (UScalar.mk x : U64) ^^^ (UScalar.mk y : U64) = ⟨x ^^^ y⟩ := rfl

private theorem flat_inj {s t : HState} (h : flat s = flat t) : s = t := by
  have hv := congrArg (·.val) h
  simp only [flat, Array.make_val, List.cons.injEq, UScalar.mk.injEq, and_true] at hv
  obtain ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩ := hv
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
    assumption

/-! ## One round -/

/-- `blake2_round` after it gathers the message words. -/
private def core (wv m_s : HState) : HState :=
  undiag (blake2Mixing (diag (blake2Mixing wv m_s[0] m_s[1])) m_s[2] m_s[3])

/-- The rows `gather_state` builds from the message words a schedule picks. -/
private def rowsOf (msg : Usize → U64) : HState :=
  #v[#v[(msg 0#usize).bv, (msg 2#usize).bv, (msg 4#usize).bv, (msg 6#usize).bv],
     #v[(msg 1#usize).bv, (msg 3#usize).bv, (msg 5#usize).bv, (msg 7#usize).bv],
     #v[(msg 8#usize).bv, (msg 10#usize).bv, (msg 12#usize).bv, (msg 14#usize).bv],
     #v[(msg 9#usize).bv, (msg 11#usize).bv, (msg 13#usize).bv, (msg 15#usize).bv]]

set_option maxRecDepth 4096 in
/-- HACL*'s row-wise mixing, diagonalised, is RFC 7693's four column and four
diagonal mixes. -/
private theorem core_eq (wv : HState) (msg : Usize → U64) :
    flat (core wv (rowsOf msg)) =
      schedule (fun i j => mix (fun u w => add (add u w) (msg i)) add
        (fun u w => add (add u w) (msg j))) (flat wv) := by
  simp (config := { decide := true }) only [flat, core, rowsOf, blake2Mixing, g1, g2, g2z,
    diag, undiag, rotr, xorRow, addRow, rotateRow, rTable, Vector.getElem_set,
    Vector.getElem_zipWith, Vector.getElem_map, Vector.getElem_ofFn, Fin.isValue,
    Fin.coe_ofNat_eq_mod, Nat.zero_mod,
    Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
    Nat.reduceMod, Nat.reduceAdd, ↓reduceIte, Fin.getElem_fin, schedule, mix, word, rotateXor,
    add, Std.Array.set, Std.Array.make, Array.from_val, List.set_cons_succ, List.set_cons_zero,
    List.getElem!_cons_succ, List.getElem!_cons_zero, usize_val, u32_val, bv_mk]

private theorem gather_eq (m : State) (r : Nat) (hr : r < 12) :
    gatherState (msgs m) ((r % 10) * 16) =
      rowsOf (fun i => word m (index Blake.sigmas[r]! i)) := by
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨
    r = 9 ∨ r = 10 ∨ r = 11) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [gatherState, gatherRow, createRow, rowsOf, msgs,
      sigmaTable, Blake.sigmas, Blake.row, word, index, Vector.getElem_ofFn, Fin.isValue,
      Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd, List.take, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, Array.make_val, List.getElem!_cons_succ,
      List.getElem!_cons_zero, usize_val, Fin.getElem_fin] <;>
    rfl

private theorem round_eq (m : State) (r : Nat) (hr : r < 12) (wv : HState) :
    flat (blake2Round (msgs m) r wv) = blakeRound (flat wv) m Blake.sigmas[r]! := by
  rw [show blake2Round (msgs m) r wv = core wv (gatherState (msgs m) ((r % 10) * 16)) from rfl,
    gather_eq m r hr, core_eq]
  rfl

private theorem sigmas_length : Blake.sigmas.length = 12 := by decide

private theorem rounds_eq (m : State) (wv : HState) :
    flat (blake2Compress2 wv (msgs m)) = Blake.sigmas.foldl (fun v s => blakeRound v m s) (flat wv) := by
  suffices h : ∀ n ≤ 12, flat (repeati n (blake2Round (msgs m)) wv) =
      (Blake.sigmas.take n).foldl (fun v s => blakeRound v m s) (flat wv) by
    rw [blake2Compress2, rounds, h 12 le_rfl, List.take_of_length_le (by rw [sigmas_length])]
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [repeati, round_eq m n (by omega), ih (by omega), List.take_add_one,
      List.getElem?_eq_getElem (by rw [sigmas_length]; omega), Option.toList_some,
      List.foldl_append, List.foldl_cons, List.foldl_nil, getElem!_pos _ _ (by rw [sigmas_length]; omega)]

/-! ## Compression -/

private theorem chain_eta (h : Blake.Chain) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7, h = Std.Array.make 8#usize [a0, a1, a2, a3, a4, a5, a6, a7] := by
  have h8 : h.val.length = 8 := by simp
  rcases hl : h.val with
      _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    rw [hl] at h8 <;> simp only [List.length_cons, List.length_nil] at h8 <;>
    first
    | omega
    | exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, Std.Array.ext _ _ (by rw [hl, Array.make_val])⟩

private theorem natFromBytesLe_map (l : List U8) :
    natFromBytesLe (l.map (·.bv)) = rind.spec.leNat l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.map_cons, natFromBytesLe, ih, rind.spec.leNat, Nat.ofDigits_cons]
    rfl

private theorem compress0_eq (block : List U8) :
    blake2Compress0 (block.map (·.bv)) = msgs (leWords 16#usize block) := by
  apply Vector.ext
  intro i hi
  simp only [blake2Compress0, uintsFromBytesLe, msgs, leWords, Vector.getElem_ofFn, sub,
    Array.make_val, ← List.map_drop, ← List.map_take, natFromBytesLe_map]
  rw [getElem!_pos _ _ (by simp; omega), List.getElem_ofFn]
  simp only [Nat.mul_comm 8 i]

set_option maxRecDepth 4096 in
private theorem compress1_eq (h : Blake.Chain) (t : U128) (flag : Bool) :
    flat (blake2Compress1 (ofChain h) t.bv flag false) = Blake.working h t flag := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ := chain_eta h
  cases flag <;>
    simp (config := { decide := true }) only [flat, blake2Compress1, ofChain, Blake.working,
      Blake.iv, ivTable, limbToWord, createRow, xorRow, Vector.getElem_set, Vector.getElem_zipWith,
      Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
      ↓reduceIte, word, Std.Array.set, Std.Array.make,
      Array.from_val, List.cons_append, List.nil_append, List.set_cons_succ,
      List.set_cons_zero, List.getElem!_cons_succ, List.getElem!_cons_zero, usize_val,
      u64_lit, xor_mk, BitVec.xor_zero] <;>
    rfl

set_option maxRecDepth 4096 in
private theorem compress3_eq (wv : HState) (h : Blake.Chain) :
    blake2Compress3 wv (ofChain h) = ofChain (Blake.feedForward h (flat wv)) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ := chain_eta h
  apply flat_inj
  simp (config := { decide := true }) only [flat, blake2Compress3, ofChain, Blake.feedForward,
    xorRow, Vector.getElem_set, Vector.getElem_zipWith, Vector.getElem_mk, List.getElem_toArray,
    List.getElem_cons_zero, List.getElem_cons_succ, Fin.isValue, ↓reduceIte,
    Std.Array.make, Array.from_val, List.ofFn_succ, List.ofFn_zero,
    Fin.val_zero, Fin.val_succ, List.getElem!_cons_succ, List.getElem!_cons_zero,
    UScalar.bv_xor, BitVec.xor_assoc]

theorem compress_eq (h : Blake.Chain) (block : List U8) (t : U128) (flag : Bool) :
    blake2Compress (ofChain h) (block.map (·.bv)) t.bv flag false =
      ofChain (Blake.compress h block t flag) := by
  rw [blake2Compress, compress0_eq, compress3_eq, rounds_eq, compress1_eq, Blake.compress]

/-! ## The message -/

private theorem natToLimb_eq (x : Nat) : natToLimb x = BitVec.ofNat 128 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [natToLimb, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  rw [Nat.shiftLeft_eq, show 2 ^ 128 = 2 ^ 64 * 2 ^ 64 from by norm_num, Nat.mod_mul]
  omega

private theorem repeati_succ {α : Type} (n : Nat) (f : Nat → α → α) (acc : α) :
    repeati (n + 1) f acc = repeati n (fun i => f (i + 1)) (f 0 acc) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repeati, ih]; rfl

private theorem split_short (len : Nat) (h : len ≤ 128) : split len = (0, len) := by
  by_cases h' : len = 128
  · subst h'; rfl
  · have h1 : len / 128 = 0 := by omega
    have h2 : len % 128 = len := by omega
    simp [split, splitAtLastLazyNbRem, sizeBlock, h1, h2]

private theorem split_long (len : Nat) (h : 128 < len) :
    split len = ((split (len - 128)).1 + 1, (split (len - 128)).2) := by
  have e1 : (len - 128) / 128 = len / 128 - 1 := by omega
  have e2 : (len - 128) % 128 = len % 128 := by omega
  simp only [split, splitAtLastLazyNbRem, sizeBlock, e1, e2]
  by_cases hr : len % 128 = 0
  · simp [hr, show len / 128 - 1 > 0 by omega, show len / 128 > 0 by omega]
    omega
  · simp [hr]
    omega

private theorem split_spec (len : Nat) : (split len).1 * 128 + (split len).2 = len := by
  simp only [split, splitAtLastLazyNbRem, sizeBlock]
  split <;> simp <;> omega

private theorem update1_zero (prev : Nat) (m : List (BitVec 8)) (s : HState) :
    blake2Update1 prev m 0 s = blake2UpdateBlock false false (prev + 128) (m.take 128) s := by
  simp [blake2Update1, getBlocki, sub, sizeBlock]

private theorem update1_succ (prev : Nat) (m : List (BitVec 8)) (i : Nat) (s : HState) :
    blake2Update1 prev m (i + 1) s = blake2Update1 (prev + 128) (m.drop 128) i s := by
  simp only [blake2Update1, getBlocki, sub, sizeBlock, List.drop_drop]
  rw [show prev + (i + 1 + 1) * 128 = prev + 128 + (i + 1) * 128 by omega,
    show (i + 1) * 128 = 128 + i * 128 by omega]

private theorem updateLast_drop (lnf : Bool) (prev rem : Nat) (m : List (BitVec 8))
    (hm : 128 + rem ≤ m.length) (s : HState) :
    blake2UpdateLast lnf prev rem m s = blake2UpdateLast lnf (prev + 128) rem (m.drop 128) s := by
  simp only [blake2UpdateLast, getLastPaddedBlock, sub, List.length_drop, List.drop_drop]
  rw [show prev + 128 + (m.length - 128) = prev + m.length by omega,
    show 128 + (m.length - 128 - rem) = m.length - rem by omega]

private theorem updateBlocks_drop (lnf : Bool) (prev : Nat) (m : List (BitVec 8))
    (hm : 128 < m.length) (s : HState) :
    blake2UpdateBlocks lnf prev m s = blake2UpdateBlocks lnf (prev + 128) (m.drop 128)
      (blake2UpdateBlock false false (prev + 128) (m.take 128) s) := by
  have hspec := split_spec (m.length - 128)
  simp only [blake2UpdateBlocks, split_long m.length hm, List.length_drop]
  generalize split (m.length - 128) = p at hspec
  obtain ⟨nb, rem⟩ := p
  simp only at hspec ⊢
  have hf : (fun i => blake2Update1 prev m (i + 1)) = blake2Update1 (prev + 128) (m.drop 128) := by
    funext i s
    exact update1_succ prev m i s
  rw [repeati_succ, update1_zero, updateLast_drop lnf prev rem m (by omega), hf]

private theorem advance_ofNat (prev n : Nat) :
    Blake.advance ⟨BitVec.ofNat 128 prev⟩ n = ⟨BitVec.ofNat 128 (prev + n)⟩ := by
  simp only [Blake.advance, BitVec.ofNat_add]

private theorem blocks_eq (msg : List U8) (h : Blake.Chain) (prev : Nat) :
    ofChain (Blake.blocks h ⟨BitVec.ofNat 128 prev⟩ msg) =
      blake2UpdateBlocks false prev (msg.map (·.bv)) (ofChain h) := by
  rw [Blake.blocks]
  split
  · rename_i hlen
    simp only [blake2UpdateBlocks, List.length_map, split_short msg.length hlen, repeati,
      blake2UpdateLast, getLastPaddedBlock, sub, updateSub, blake2UpdateBlock, natToLimb_eq,
      sizeBlock, List.drop_zero, List.take_zero, List.nil_append, Nat.sub_self,
      List.drop_replicate]
    rw [← compress_eq, advance_ofNat, List.take_of_length_le (by simp)]
    simp
  · rename_i hlen
    rw [advance_ofNat, blocks_eq (msg.drop 128), ← compress_eq,
      updateBlocks_drop false prev _ (by simp; omega)]
    simp [blake2UpdateBlock, natToLimb_eq, List.map_drop, List.map_take]
termination_by msg.length
decreasing_by simp; omega

private theorem toLEBytes_eq : ∀ (k : Nat) {w : Nat} (b : BitVec w), w = 8 * k →
    b.toLEBytes = natToBytesLe k b.toNat
  | 0, w, b, hw => by
    subst hw
    simp [BitVec.toLEBytes, natToBytesLe]
  | k + 1, w, b, hw => by
    rw [BitVec.toLEBytes, ite_eq_left_of_eq_true _ _ (eq_true (by omega : w > 0)), natToBytesLe, toLEBytes_eq k _ (by omega)]
    congr 1
    · apply BitVec.eq_of_toNat_eq
      simp
    · congr 1
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      apply Nat.mod_eq_of_lt
      have hb := b.isLt
      subst hw
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add]
      simpa [show 8 * (k + 1) - 8 + 8 = 8 * (k + 1) by omega] using hb

private theorem finish_eq (h : Blake.Chain) (n : Nat) :
    blake2Finish (ofChain h) n = ((Blake.bytes h).map (·.bv)).take n := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ := chain_eta h
  have hb (w : U64) : w.bv.toLEBytes = natToBytesLe 8 w.bv.toNat := toLEBytes_eq 8 _ rfl
  simp only [blake2Finish, ofChain, uintsToBytesLe, sub, Blake.bytes, Array.make_val,
    List.drop_zero, Vector.getElem_mk, List.getElem_toArray,
    List.getElem_cons_zero, List.getElem_cons_succ, Vector.toList_mk, List.getElem!_cons_zero,
    List.getElem!_cons_succ, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.append_assoc, hb]
  simp [List.map_append, List.map_map, Function.comp_def]

private theorem natFromBytesLe_zero (k : Nat) :
    natFromBytesLe (List.replicate k (0 : BitVec 8)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, natFromBytesLe, ih]; rfl

private theorem serialize_eq (n : Nat) (hn : n < 256) :
    serializeBlake2bParams { blake2DefaultParams with
      keyLength := BitVec.ofNat 8 0, digestLength := BitVec.ofNat 8 n } =
      #v[0x01010000 ^^^ BitVec.ofNat 64 n, 0, 0, 0, 0, 0, 0, 0] := by
  have hw : (BitVec.ofNat 8 n).setWidth 64 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    simp
    omega
  apply Vector.ext
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [serializeBlake2bParams, blake2DefaultParams, hw, uintsFromBytesLe,
      Vector.getElem_ofFn, sub, List.drop_replicate, List.take_replicate, natFromBytesLe_zero,
      Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
  · rw [BitVec.xor_assoc, BitVec.xor_assoc, BitVec.xor_assoc,
      BitVec.xor_comm (BitVec.ofNat 64 n)]
    congr 1
  all_goals decide +kernel

private theorem init_eq (n : Nat) (hn : n < 256) :
    blake2InitHash { blake2DefaultParams with
      keyLength := BitVec.ofNat 8 0, digestLength := BitVec.ofNat 8 n } =
      ofChain (Blake.initial n) := by
  apply flat_inj
  simp only [flat, blake2InitHash, serialize_eq n hn, ofChain, Blake.initial, Blake.iv, ivTable,
    createRow, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
    List.getElem_cons_succ, Std.Array.set, Std.Array.make, Array.from_val,
    List.set_cons_zero, List.getElem!_cons_zero, List.getElem!_cons_succ, usize_val, u64_lit,
    xor_mk, bv_mk]
  rfl

/-- `Blake.hash`, rind's unkeyed BLAKE2b with an `n`-byte digest, is HACL*'s
`blake2b` without a key, for every message. -/
theorem hash_eq (n : Nat) (hn : n ≤ 64) (msg : List U8) :
    (Blake.hash n msg).map (·.bv) = blake2b (msg.map (·.bv)) 0 [] n := by
  have hz : (0#u128 : U128) = ⟨BitVec.ofNat 128 0⟩ := rfl
  simp only [Blake.hash, blake2b, blake2, blake2Update, BitVec.toNat_ofNat, Nat.zero_mod,
    gt_iff_lt, Nat.lt_irrefl, ite_false]
  rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 8), init_eq n (by omega), hz,
    ← blocks_eq, finish_eq, List.map_take]

end Rind.Argon2.Hacl
