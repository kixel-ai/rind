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

namespace rind.x86_64.symmetric.low.x86_64.aes_nohw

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

end rind.x86_64.symmetric.low.x86_64.aes_nohw
