module
public import Rind.X86_64.GhashSsse3Table
public import RindIsa.X86_64.GhashSsse3
import VerifiedGarbage.Proof.Gcm.Spec
import VerifiedGarbage.Proof.Gcm.X86_64.Rev
import Rind.Aes
public import Rind.VgGcm
@[expose] public section

/-!
# Multiplication by the transposed four-bit table

A shuffle in row i returns byte i of sixteen independent multiples.
The outer fold moves each of those bytes right by eight bits per
remaining row, reducing modulo the GHASH polynomial. By linearity we
can fold one column at a time. This reconstructs the selected multiple,
advanced by the position of its nibble in the input.
-/

namespace rind.x86_64.ssse3
open rind.vale
open VG.Proof.Gcm

/-- Advance a field element by n steps of SP 800-38D Algorithm 1. -/
def advance (n : Nat) (a : Quad32) := next^[n] a

theorem advance_add (n m : Nat) (a : Quad32) :
    advance (n + m) a = advance n (advance m a) := Function.iterate_add_apply _ _ _ _

theorem advance_xor (n : Nat) (a b : Quad32) :
    advance n (a ^^^ b) = advance n a ^^^ advance n b := by
  have linear (u v : Quad32) : next (u ^^^ v) = next u ^^^ next v := by
    unfold next
    bv_decide
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_comm, advance_add, advance_add, advance_add, ih]; exact linear _ _

private theorem advance_zero (n : Nat) : advance n 0 = 0 := by
  simpa using advance_xor n 0 0

private theorem advance_shift (v : Quad32) (n k : Nat) (hk : n + k ≤ 128) :
    advance n (v <<< (k + n)) = v <<< k &&& (BitVec.allOnes 128 >>> n) := by
  induction n generalizing k with
  | zero => simp [advance]; bv_decide
  | succ n ih =>
    rw [Nat.add_comm n, advance_add, ← Nat.add_assoc, ih _ (by omega)]
    have h (w : Quad32) : advance 1 ((v <<< (k + 1)) &&& w) = (v <<< (k + 1) &&& w) >>> 1 := by
      change next _ = _
      simp [next]
    rw [h]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_allOnes]
    simp [show 1 + i < k + 1 ↔ i < k by omega, show 1 + i - (k + 1) = i - k by omega,
      show n + (1 + i) = 1 + n + i by omega, hi]
    by_cases e : 1 + n + i < 128
    · simp [show 1 + i < 128 by omega]
    · simp [e]

/-- Place one byte at position j of a register. -/
def place (b : BitVec 8) (j : Nat) : Quad32 := b.setWidth 128 <<< (8 * j)

private theorem advance_place (b : BitVec 8) (j : Nat) (hj : j < 16) :
    advance (8 * (15 - j)) (place b 15) = place b j := by
  have e := advance_shift (b.setWidth 128) (8 * (15 - j)) (8 * j) (by omega)
  rw [show 8 * j + 8 * (15 - j) = 8 * 15 by omega] at e
  rw [place, e, place]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases h : 8 * (15 - j) + i < 128
  · simp [h]
  · simp [h, BitVec.getLsbD_of_ge b _ (show 8 ≤ i - 8 * j by omega)]

/-- Value after the first n table rows, reducing every row. -/
def rows (f : Nat → Quad32) : Nat → Quad32
  | 0 => 0
  | n + 1 => advance 8 (rows f n) ^^^ f n

private theorem rows_top (v : Quad32) (n : Nat) (hn : n ≤ 16) :
    rows (fun i => place (byte v i) 15) n = v <<< (8 * (16 - n)) := by
  induction n with
  | zero =>
    change 0 = v <<< 128
    bv_decide
  | succ n ih =>
    rw [rows, ih (by omega)]
    let w := v <<< (8 * (15 - n))
    have e : v <<< (8 * (16 - n)) = w <<< 8 := by
      rw [show 8 * (16 - n) = 8 * (15 - n) + 8 by omega, ← BitVec.shiftLeft_add]
    have hb : byte v n = byte w 15 := by
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp [byte, w, hk, show ¬120 + k < 8 * (15 - n) by omega,
        show 120 + k < 128 by omega, BitVec.getLsbD_eq_getElem (show 8 * n + k < 128 by omega), show 120 + k - 8 * (15 - n) = 8 * n + k by omega]
    rw [e, hb, show 16 - (n + 1) = 15 - n by omega]
    change advance 8 (w <<< (0 + 8)) ^^^ place (byte w 15) 15 = w
    rw [advance_shift _ 8 0 (by decide)]
    unfold place byte
    bv_decide

private theorem rows_advance (f : Nat → Quad32) (m n : Nat) :
    rows (fun i => advance m (f i)) n = advance m (rows f n) := by
  induction n with
  | zero => rw [rows, rows, advance_zero]
  | succ n ih =>
    rw [rows, rows, ih, advance_xor, ← advance_add, ← advance_add, Nat.add_comm 8]

private theorem rows_column (v : Quad32) (j : Nat) (hj : j < 16) :
    rows (fun i => place (byte v i) j) 16 = advance (8 * (15 - j)) v := by
  have h := rows_advance (fun i => place (byte v i) 15) (8 * (15 - j)) 16
  simp only [advance_place _ j hj, rows_top v 16 (by decide), Nat.sub_self, Nat.mul_zero,
    BitVec.shiftLeft_zero] at h
  exact h

/-- XOR of n columns, starting at the most significant byte. -/
def columns (f : Nat → Quad32) : Nat → Quad32
  | 0 => 0
  | n + 1 => columns f n ^^^ f (15 - n)

private theorem byte_place (b : BitVec 8) {i j : Nat} (hi : i < 16) :
    byte (place b j) i = if i = j then b else 0 := by
  rw [place, byte_shl8 _ j hi]
  split
  · rename_i h
    rw [ite_eq_right (by omega)]
  · rename_i h
    split
    · subst j
      simp [byte]
      bv_decide
    · apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp [byte, hk, BitVec.getLsbD_of_ge b _ (show 8 ≤ 8 * (i - j) + k by omega)]

private theorem columns_eq (v : Quad32) :
    columns (fun j => place (byte v j) j) 16 = v := by
  apply eq_of_byte_eq
  intro i hi
  suffices ∀ n ≤ 16, byte (columns (fun j => place (byte v j) j) n) i =
      if 16 ≤ i + n then byte v i else 0 by
    simpa using this 16 (by decide)
  intro n hn
  induction n with
  | zero => simp [columns, byte, show ¬16 ≤ i by omega]
  | succ n ih =>
    rw [columns, byte_xor, ih (by omega), byte_place _ hi]
    by_cases h : i = 15 - n
    · subst i
      simp [show ¬16 ≤ 15 - n + n by omega, show 16 ≤ 15 - n + (n + 1) by omega]
    · simp [h, show 16 ≤ i + (n + 1) ↔ 16 ≤ i + n by omega]

private theorem rows_xor (f g : Nat → Quad32) (n : Nat) :
    rows (fun i => f i ^^^ g i) n = rows f n ^^^ rows g n := by
  induction n with
  | zero => simp [rows]
  | succ n ih =>
    rw [rows, rows, rows, ih, advance_xor]
    ac_rfl

private theorem rows_matrix (f : Nat → Quad32) (n : Nat) (hn : n ≤ 16) :
    rows (fun i => columns (fun j => place (byte (f j) i) j) n) 16 =
      columns (fun j => advance (8 * (15 - j)) (f j)) n := by
  induction n with
  | zero =>
    have z (k : Nat) : rows (fun _ => 0) k = 0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [rows, ih, advance_zero]; rfl
    exact z 16
  | succ n ih =>
    simp only [columns]
    rw [rows_xor, ih (by omega), rows_column _ _ (by omega)]

/-- A row is one byte of each four-bit multiple, indexed by the nibble. -/
def TableRows (h : Quad32) (table : Nat → Quad32) : Prop :=
  ∀ i < 16, ∀ j < 16, byte (table i) j = byte (multiple h j) i

/-- One of the two register shuffles in the inner loop. -/
def select (table : Nat → Quad32) (indices : Quad32) (i : Nat) : Quad32 :=
  VG.X86_64.XBinOp.eval .pshufb (table i) indices

/-- The shuffle cannot take the zeroing branch because each index fits in four bits. -/
theorem select_rows (h : Quad32) (table : Nat → Quad32) (ht : TableRows h table)
    (indices : Quad32) (hb : ∀ j < 16, (byte indices j).toNat < 16) :
    rows (select table indices) 16 =
      columns (fun j => advance (8 * (15 - j)) (multiple h (byte indices j).toNat)) 16 := by
  let f := fun j => multiple h (byte indices j).toNat
  have one (i j : Nat) (hi : i < 16) (hj : j < 16) :
      byte (select table indices i) j = byte (f j) i := by
    have hm (b : BitVec 8) (h : b.toNat < 16) : b.msb = false ∧ (b.extractLsb' 0 4).toNat = b.toNat := by
      revert b
      decide +kernel
    have e := VG.Proof.Gcm.X86_64.byte_ofBytes (fun k =>
      let c := byte indices k
      if c.msb then 0 else byte (table i) (c.extractLsb' 0 4).toNat) hj
    obtain ⟨ha, he⟩ := hm _ (hb j hj)
    simp only [ha, he, Bool.false_eq_true, ite_false, ht i hi _ (hb j hj)] at e
    exact e
  have same (n : Nat) (hn : n ≤ 16) : rows (select table indices) n =
      rows (fun i => columns (fun j => place (byte (f j) i) j) 16) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [rows, rows, ih (by omega)]
      congr 1
      conv_lhs => rw [← columns_eq (select table indices n)]
      suffices ∀ k ≤ 16, columns (fun j => place (byte (select table indices n) j) j) k =
          columns (fun j => place (byte (f j) n) j) k from this _ le_rfl
      intro k hk
      induction k with
      | zero => rfl
      | succ k h => rw [columns, columns, h (by omega), one _ _ (by omega) (by omega)]
  rw [same _ le_rfl, rows_matrix f 16 le_rfl]

/-- One index per input byte, from the low or the high nibble. -/
def nibbles (x : Quad32) (k : Nat) : Quad32 :=
  ofBytes fun j => (byte x j >>> k) &&& 15

theorem nibble_lt (x : Quad32) (k j : Nat) (hj : j < 16) : (byte (nibbles x k) j).toNat < 16 := by
  rw [nibbles, byte_ofBytes _ hj]
  have h : ∀ b : BitVec 8, (b &&& (15 : BitVec 8)).toNat < 16 := by decide +kernel
  exact h _

private theorem nibble_bit (x : Quad32) (n k i : Nat) (hn : n < 16) (hk : k ≤ 4) (hi : i < 4) :
    (byte (nibbles x k) (15 - n)).toNat.testBit (3 - i) = x.getMsbD (8 * n + (4 - k) + i) := by
  rw [nibbles, byte_ofBytes _ (by omega), BitVec.testBit_toNat, BitVec.getMsbD_eq_getLsbD]
  have hm : (15#8).getLsbD (3 - i) = true := by interval_cases i <;> decide
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, show (15 : BitVec 8) = 15#8 from rfl, hm,
    Bool.and_true, getLsbD_byte _ _ (show k + (3 - i) < 8 by omega)]
  simp [show 8 * n + (4 - k) + i < 128 by omega]
  congr 1
  omega

private theorem next_advance (n : Nat) (v : Quad32) : next (advance n v) = advance n (next v) :=
  (Function.iterate_succ_apply' next n v).symm.trans (Function.iterate_succ_apply next n v)

private theorem mul_v (x h : Quad32) (n : Nat) : (mulSteps x h n).2 = advance n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mulSteps_succ]
    change next (mulSteps x h n).2 = _
    rw [ih, next_advance]
    rfl

private theorem mul_four (x h : Quad32) (n d : Nat)
    (hd : ∀ i < 4, d.testBit (3 - i) = x.getMsbD (n + i)) :
    (mulSteps x h (n + 4)).1 = (mulSteps x h n).1 ^^^ advance n (multiple h d) := by
  have bit (z v : Quad32) (b : Bool) :
      (if b then z ^^^ v else z) = z ^^^ (if b then v else 0) := by cases b <;> simp
  have adv (v : Quad32) (b : Bool) :
      advance n (if b then v else 0) = (if b then advance n v else 0) := by
    cases b
    · exact advance_zero n
    · rfl
  have step (i : Nat) : (mulSteps x h (i + 1)).1 =
      (mulSteps x h i).1 ^^^ (if x.getMsbD i then advance i h else 0) := by
    rw [mulSteps_succ, mulStep]
    simp only [mul_v, bit]
  have shift (i : Nat) : advance (n + i) h = advance n (advance i h) := advance_add _ _ _
  have hd0 := hd 0 (by decide)
  have hd1 := hd 1 (by decide)
  have hd2 := hd 2 (by decide)
  have hd3 := hd 3 (by decide)
  simp only [Nat.reduceSub, Nat.add_zero] at hd0 hd1 hd2 hd3
  rw [step (n + 3), step (n + 2), step (n + 1), step n, multiple, hd0, hd1, hd2, hd3,
    shift 1, shift 2, shift 3]
  simp only [advance_xor, adv, BitVec.xor_assoc]
  rfl

private theorem product_columns (x h : Quad32) (n : Nat) (hn : n ≤ 16) :
    (mulSteps x h (8 * n)).1 =
      columns (fun j => advance (8 * (15 - j)) (multiple h (byte (nibbles x 4) j).toNat)) n ^^^
      advance 4 (columns (fun j => advance (8 * (15 - j)) (multiple h (byte (nibbles x 0) j).toNat)) n) := by
  induction n with
  | zero => rw [Nat.mul_zero, mulSteps_zero, columns, columns, advance_zero]; rfl
  | succ n ih =>
    have hh := mul_four x h (8 * n + (4 - 4)) _ (nibble_bit x n 4 · (by omega) (by decide) ·)
    have hl := mul_four x h (8 * n + (4 - 0)) _ (nibble_bit x n 0 · (by omega) (by decide) ·)
    simp only [Nat.reduceSub, Nat.add_zero] at hh hl
    rw [show 8 * (n + 1) = 8 * n + 4 + 4 by omega, hl, hh, ih (by omega), columns,
      columns, show 15 - (15 - n) = n by omega, advance_xor, ← advance_add 4 (8 * n), Nat.add_comm 4 (8 * n)]
    ac_rfl

/-- The two shuffles of each row, in their SP 800-38D bit positions. -/
def contribution (table : Nat → Quad32) (x : Quad32) (i : Nat) : Quad32 :=
  select table (nibbles x 4) i ^^^ advance 4 (select table (nibbles x 0) i)

/-- Folding all sixteen rows computes Algorithm 1 for arbitrary input and hash key. -/
theorem product_spec (x h : Quad32) (table : Nat → Quad32) (ht : TableRows h table) :
    toPoly (rows (contribution table x) 16) = gf128MulRev (toPoly x) (toPoly h) := by
  rw [← vg.toPoly_mul]
  apply congrArg toPoly
  unfold contribution
  rw [rows_xor, rows_advance, select_rows h table ht _ (nibble_lt x 4),
    select_rows h table ht _ (nibble_lt x 0), VG.Proof.Gcm.mul_eq]
  exact (product_columns x h 16 le_rfl).symm

open Aeneas.Std rind.simd rind.x86_64.aes

private theorem byte_pair (v : Pair) (i : Nat) (hi : i < 16) :
    (bytes v)[i]!.bv = byte (block v) i := by
  have h : (bytes v).map (·.bv) = v.val[0]!.bv.toLEBytes ++ v.val[1]!.bv.toLEBytes := by
    simp [bytes, core.num.U64.to_le_bytes, List.map_map, Function.comp_def]
  have hl : i < (bytes v).length := by simpa [bytes] using hi
  rw [getElem!_pos (bytes v) i hl, ← List.getElem_map (f := fun x : U8 => x.bv)]
  rotate_left
  · simpa using hl
  simp only [h]
  apply BitVec.eq_of_getElem_eq
  intro j hj
  rw [block, byte, BitVec.getElem_extractLsb']
  have hap (a b : BitVec 64) (k : Nat) :
      BitVec.getLsbD (w := 128) (a ++ b) k = if k < 64 then b.getLsbD k else a.getLsbD (k - 64) :=
    BitVec.getLsbD_append
  rw [hap]
  by_cases h8 : i < 8
  · rw [List.getElem_append_left (by simpa [BitVec.toLEBytes_length] using h8),
      BitVec.getElem_toLEBytes_eq_getElem _ _ _ _ hj (by omega)]
    simp [show 8 * i + j < 64 by omega]
  · rw [List.getElem_append_right (by simp [BitVec.toLEBytes_length]; omega)]
    simp only [BitVec.toLEBytes_length]
    rw [BitVec.getElem_toLEBytes_eq_getElem _ _ _ _ hj (by omega)]
    simp [show ¬8 * i + j < 64 by omega, show 8 * (i - 8) + j < 64 by omega,
      show 8 * i + j - 64 = 8 * (i - 8) + j by omega]

/-- A 16-byte load of each row of Rust's transposed table. -/
def tableRow (t : low.x86_64.ghash_ssse3_x86_64.Ssse3Table) (i : Nat) : Quad32 :=
  loadBytes t.val[i]!.val

theorem TableFor.rows {h : Quad32} {t : low.x86_64.ghash_ssse3_x86_64.Ssse3Table}
    (ht : TableFor h t) : TableRows h (tableRow t) := by
  intro i hi j hj
  obtain ⟨v, hv, he⟩ := ht j hj
  rw [tableRow, loadBytes, byte_leBytesToQuad32 _ hj, ← hv, ← byte_pair v i hi, ← he i hi]
  simp [List.getElem!_eq_getElem?_getD]
  rfl

end rind.x86_64.ssse3
