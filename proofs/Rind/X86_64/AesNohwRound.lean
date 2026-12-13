module
public import Rind.X86_64.AesNohw
public import Rind.Aes
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd
set_option linter.dupNamespace false

/-! # Round operations on the eight SSE2 AES blocks

A register carries one bit plane. Its bytes have the same positions as
the bytes of a single AES block, so ShiftRows acts on the register itself.
-/

namespace rind.x86_64.low.x86_64.aes_nohw

/-- Block `i` uses bit `i` of every byte in each register. -/
def Batch.block (b : Batch) (i : Nat) : Quad32 := ofBytes fun k => b.byte (8 * k + i)

theorem byte_block (b : Batch) (i : Nat) {k : Nat} (hk : k < 16) :
    byte (b.block i) k = b.byte (8 * k + i) := byte_ofBytes _ hk

theorem sub_bytes_block (b : Batch) :
    sub_bytes b ⦃ r => ∀ i < 8, r.block i = subBytes (b.block i) ⦄ := by
  apply WP.spec_mono (sub_bytes_spec b)
  intro r hr i hi
  apply eq_of_byte_eq; intro k hk
  rw [byte_block _ _ hk, byte_subBytes _ hk, byte_block _ _ hk, hr _ (by omega)]

theorem inv_sub_bytes_block (b : Batch) :
    inv_sub_bytes b ⦃ r => ∀ i < 8, r.block i = invSubBytes (b.block i) ⦄ := by
  apply WP.spec_mono (inv_sub_bytes_spec b)
  intro r hr i hi
  apply eq_of_byte_eq; intro k hk
  rw [byte_block _ _ hk, byte_invSubBytes _ hk, byte_block _ _ hk, hr _ (by omega)]

theorem add_round_key_block (b key : Batch) :
    add_round_key b key ⦃ r => ∀ i < 8, r.block i = b.block i ^^^ key.block i ⦄ := by
  unfold add_round_key
  simp (disch := simp) only [index_word, UScalar.ofNatCore_val_eq, bind_ok, word.xor,
    core.core_arch.x86.sse2._mm_xor_si128, WP.spec_ok]
  intro i hi
  apply eq_of_byte_eq; intro k hk
  rw [byte_xor, byte_block _ _ hk, byte_block _ _ hk, byte_block _ _ hk]
  simp only [Batch.byte, bsByte, Std.Array.make, Std.Array.from_val, List.getElem!_cons_succ,
    List.getElem!_cons_zero, BitVec.getLsbD_xor, ← BitVec.ofBool_xor_ofBool, ← BitVec.xor_append]

open core.core_arch.x86.sse2

/- The row masks pick out bytes 0, 1, 2 and 3 in each of the four lanes. -/
private theorem masks :
    word.ROW0 = ok 0x000000ff000000ff000000ff000000ff#128 ∧
    word.ROW1 = ok 0x0000ff000000ff000000ff000000ff00#128 ∧
    word.ROW2 = ok 0x00ff000000ff000000ff000000ff0000#128 ∧
    word.ROW3 = ok 0xff000000ff000000ff000000ff000000#128 := by
  unfold word.ROW0 word.ROW1 word.ROW2 word.ROW3
  simp only [word.splat, Std.Array.repeat_val, UScalar.ofNatCore_val_eq, List.replicate_succ,
    List.getElem!_cons_succ, List.getElem!_cons_zero]
  exact ⟨rfl, rfl, rfl, rfl⟩

local macro "row_ops" : tactic => `(tactic| (
  simp only [masks.1, masks.2.1, masks.2.2.1, masks.2.2.2, word.and, word.or, word.shift_left,
    word.shift_right, _mm_and_si128, _mm_or_si128, _mm_slli_si128, _mm_srli_si128, bind_ok,
    show (4#i32).bv.toNat % 256 = 4 from rfl, show (8#i32).bv.toNat % 256 = 8 from rfl,
    show (12#i32).bv.toNat % 256 = 12 from rfl, show ¬ (4 > 15) by decide,
    show ¬ (8 > 15) by decide, show ¬ (12 > 15) by decide, ite_false]
  congr 1
  apply eq_of_byte_eq))

theorem shift_rows_word_eq (w : BitVec 128) : shift_rows_word w = ok (shiftRows w) := by
  unfold shift_rows_word
  row_ops
  intro k hk
  rw [byte_shiftRows _ hk]
  unfold byte
  interval_cases k <;> bv_decide

theorem inv_shift_rows_word_eq (w : BitVec 128) : inv_shift_rows_word w = ok (invShiftRows w) := by
  unfold inv_shift_rows_word
  row_ops
  intro k hk
  rw [byte_invShiftRows _ hk]
  unfold byte
  interval_cases k <;> bv_decide

theorem shift_rows_block (b : Batch) :
    shift_rows b ⦃ r => ∀ i < 8, r.block i = shiftRows (b.block i) ⦄ := by
  unfold shift_rows
  simp (disch := simp) only [index_word, UScalar.ofNatCore_val_eq, bind_ok, shift_rows_word_eq, WP.spec_ok]
  intro i hi
  apply eq_of_byte_eq; intro k hk
  rw [byte_block _ _ hk, byte_shiftRows _ hk, byte_block _ _ (by omega)]
  simp only [Batch.byte, bsByte, Std.Array.make, Std.Array.from_val, List.getElem!_cons_succ,
    List.getElem!_cons_zero, ← getLsbD_byte _ _ hi, byte_shiftRows _ hk]

theorem inv_shift_rows_block (b : Batch) :
    inv_shift_rows b ⦃ r => ∀ i < 8, r.block i = invShiftRows (b.block i) ⦄ := by
  unfold inv_shift_rows
  simp (disch := simp) only [index_word, UScalar.ofNatCore_val_eq, bind_ok, inv_shift_rows_word_eq, WP.spec_ok]
  intro i hi
  apply eq_of_byte_eq; intro k hk
  rw [byte_block _ _ hk, byte_invShiftRows _ hk, byte_block _ _ (by omega)]
  simp only [Batch.byte, bsByte, Std.Array.make, Std.Array.from_val, List.getElem!_cons_succ,
    List.getElem!_cons_zero, ← getLsbD_byte _ _ hi, byte_invShiftRows _ hk]

/- Each SSE2 lane holds the four bytes of one column. Reduce the rotates
once per lane width, then reason about the four bytes of an arbitrary
column, independently of the block's bit position. -/
private def row (k n : Nat) := k / 4 * 4 + (k % 4 + n) % 4

private theorem row_lt {k : Nat} (hk : k < 16) (n : Nat) : row k n < 16 := by
  unfold row; omega

private def rotate (n : Nat) (a : Quad32) : Quad32 := ofBytes fun k => byte a (row k n)

private theorem rotate_down (a : Quad32) : word.rotate_rows_down a = ok (rotate 1 a) := by
  simp only [word.rotate_rows_down, _mm_srli_epi32, _mm_slli_epi32, word.or, _mm_or_si128,
    bind_ok, show (8#i32).bv.toNat % 256 = 8 from rfl, show (24#i32).bv.toNat % 256 = 24 from rfl,
    Nat.reduceGT, ite_false]
  congr 1
  apply eq_of_byte_eq; intro k hk
  rw [rotate, byte_ofBytes _ hk]
  unfold row byte ofLanes32 lane32
  interval_cases k <;> bv_decide

private theorem rotate_twice (a : Quad32) : word.rotate_rows_twice a = ok (rotate 2 a) := by
  simp only [word.rotate_rows_twice, _mm_srli_epi32, _mm_slli_epi32, word.or, _mm_or_si128,
    bind_ok, show (16#i32).bv.toNat % 256 = 16 from rfl, Nat.reduceGT, ite_false]
  congr 1
  apply eq_of_byte_eq; intro k hk
  rw [rotate, byte_ofBytes _ hk]
  unfold row byte ofLanes32 lane32
  interval_cases k <;> bv_decide

private theorem rotate_bit (a : Quad32) (n : Nat) {k i : Nat} (hk : k < 16) (hi : i < 8) :
    (rotate n a).getLsbD (8 * k + i) = a.getLsbD (8 * row k n + i) := by
  rw [← getLsbD_byte _ _ hi, rotate, byte_ofBytes _ hk, getLsbD_byte _ _ hi]

private theorem mix_byte (a : Quad32) {k : Nat} (hk : k < 16) :
    byte (mixColumns a) k = xtime (byte a k) ^^^ xtime (byte a (row k 1)) ^^^
      byte a (row k 1) ^^^ byte a (row k 2) ^^^ byte a (row k 3) := by
  rw [mixColumns_eq, fips197MixColumns, byte_ofBytes _ hk]
  change xtime (byte a (row k 0)) ^^^ _ ^^^ _ ^^^ _ ^^^ _ = _
  rw [show row k 0 = k by unfold row; omega]
  rfl

set_option maxHeartbeats 1500000 in
/-- MixColumns acts independently on all eight bitsliced blocks. -/
theorem mix_columns_block (b : Batch) :
    mix_columns b ⦃ r => ∀ i < 8, r.block i = mixColumns (b.block i) ⦄ := by
  unfold mix_columns
  simp (disch := simp) only [index_word, UScalar.ofNatCore_val_eq, bind_ok, rotate_down,
    rotate_twice, word.xor, _mm_xor_si128, WP.spec_ok]
  intro i hi
  apply eq_of_byte_eq; intro k hk
  rw [byte_block _ _ hk, mix_byte _ hk, byte_block _ _ hk, byte_block _ _ (row_lt hk 1),
    byte_block _ _ (row_lt hk 2), byte_block _ _ (row_lt hk 3)]
  have h : row (row k 2) 1 = row k 3 := by unfold row; omega
  simp only [Batch.byte, bsByte, Std.Array.make, Std.Array.from_val, List.getElem!_cons_succ,
    List.getElem!_cons_zero, BitVec.getLsbD_xor, rotate_bit _ _ hk hi, rotate_bit _ _ (row_lt hk 2) hi, h]
  project_bits b at (8 * k + i)
  project_bits b at (8 * row k 1 + i)
  project_bits b at (8 * row k 2 + i)
  project_bits b at (8 * row k 3 + i)
  unfold xtime
  bv_decide

/- InvMixColumns first applies the circulant matrix with first row
[05 00 04 00]. Multiplication by 04 is two applications of xtime. -/
private def preMix (a : Quad32) : Quad32 :=
  ofBytes fun k => byte a k ^^^ xtime (xtime (byte a k ^^^ byte a (row k 2)))

private theorem preMix_byte (a : Quad32) {k : Nat} (hk : k < 16) :
    byte (preMix a) k = byte a k ^^^ xtime (xtime (byte a k ^^^ byte a (row k 2))) :=
  byte_ofBytes _ hk

private theorem mix_preMix (a : Quad32) : mixColumns (preMix a) = invMixColumns a := by
  apply eq_of_byte_eq; intro k hk
  rw [mix_byte _ hk, preMix_byte _ hk, preMix_byte _ (row_lt hk 1),
    preMix_byte _ (row_lt hk 2), preMix_byte _ (row_lt hk 3), invMixColumns_eq,
    fips197InvMixColumns, byte_ofBytes _ hk]
  rw [show row (row k 1) 2 = row k 3 by unfold row; omega,
      show row (row k 2) 2 = k by unfold row; omega,
      show row (row k 3) 2 = row k 1 by unfold row; omega]
  simp only [row, show k / 4 * 4 + (k % 4 + 0) % 4 = k by omega, gfMul,
    show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide, List.foldl_cons, List.foldl_nil, xtime]
  bv_decide

set_option maxHeartbeats 1500000 in
/-- The two-row preconditioning and forward mix implement InvMixColumns. -/
theorem inv_mix_columns_block (b : Batch) :
    inv_mix_columns b ⦃ r => ∀ i < 8, r.block i = invMixColumns (b.block i) ⦄ := by
  unfold inv_mix_columns
  simp (disch := simp) only [index_word, UScalar.ofNatCore_val_eq, bind_ok, rotate_twice,
    word.xor, _mm_xor_si128]
  apply WP.spec_mono (mix_columns_block _)
  intro r hr i hi
  rw [hr i hi, ← mix_preMix]
  congr 1
  apply eq_of_byte_eq; intro k hk
  rw [byte_block _ _ hk, preMix_byte _ hk, byte_block _ _ hk, byte_block _ _ (row_lt hk 2)]
  simp only [Batch.byte, bsByte, Std.Array.make, Std.Array.from_val, List.getElem!_cons_succ,
    List.getElem!_cons_zero, BitVec.getLsbD_xor, rotate_bit _ _ hk hi]
  project_bits b at (8 * k + i)
  project_bits b at (8 * row k 2 + i)
  unfold xtime
  bv_decide

end rind.x86_64.low.x86_64.aes_nohw
