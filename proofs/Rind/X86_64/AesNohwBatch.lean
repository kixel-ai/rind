module
public import Rind.X86_64.AesNohwRound
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd core.core_arch.x86.sse2
set_option linter.dupNamespace false

/-! # The eight-way transpose

The masked lane shifts cannot carry bits from byte to byte. Prove this
once per mask, then check the three stages on just eight input bytes.
-/

namespace rind.x86_64.symmetric.low.x86_64.aes_nohw

private def swapByte (n : Nat) (m a b : BitVec 8) : BitVec 8 × BitVec 8 :=
  let d := ((a >>> n) ^^^ b) &&& m
  (a ^^^ (d <<< n), b ^^^ d)

private def swapBytes (n : Nat) (m : BitVec 8) (a b : Quad32) : Quad32 × Quad32 :=
  (ofBytes fun k => (swapByte n m (byte a k) (byte b k)).1,
   ofBytes fun k => (swapByte n m (byte a k) (byte b k)).2)

local macro "prove_swap " hn:ident hm:ident : tactic => `(tactic| (
  simp only [word.swap_bits, word.xor, word.and, _mm_xor_si128, _mm_and_si128, _mm_set1_epi32,
    _mm_srli_epi32, _mm_slli_epi32, lift, bind_ok, swapBytes,
    ($hn), ($hm), Nat.reduceGT, ite_false]
  congr 1
  apply Prod.ext <;> apply eq_of_byte_eq
  all_goals
    intro k hk
    rw [byte_ofBytes _ hk]
    unfold swapByte byte ofLanes32 lane32
    interval_cases k <;> bv_decide))

set_option maxHeartbeats 1500000 in
private theorem swap1 (a b : Quad32) :
    word.swap_bits 1#i32 a b 1431655765#u32 = ok (swapBytes 1 0x55 a b) := by
  have hn : (1#i32).bv.toNat % 256 = 1 := rfl
  have hm : (UScalar.hcast .I32 1431655765#u32).bv = 1431655765#32 := rfl
  prove_swap hn hm

set_option maxHeartbeats 1500000 in
private theorem swap2 (a b : Quad32) :
    word.swap_bits 2#i32 a b 858993459#u32 = ok (swapBytes 2 0x33 a b) := by
  have hn : (2#i32).bv.toNat % 256 = 2 := rfl
  have hm : (UScalar.hcast .I32 858993459#u32).bv = 858993459#32 := rfl
  prove_swap hn hm

set_option maxHeartbeats 1500000 in
private theorem swap4 (a b : Quad32) :
    word.swap_bits 4#i32 a b 252645135#u32 = ok (swapBytes 4 0x0f a b) := by
  have hn : (4#i32).bv.toNat % 256 = 4 := rfl
  have hm : (UScalar.hcast .I32 252645135#u32).bv = 252645135#32 := rfl
  prove_swap hn hm

/-- An untransposed batch has one whole input block per register. -/
def Batch.compact (b : Batch) (i : Nat) : Quad32 := b.w.val[i]!

set_option maxHeartbeats 2000000 in
theorem transpose_spec (b : Batch) :
    transpose b ⦃ r => ∀ i < 8, r.block i = b.compact i ⦄ := by
  unfold transpose
  have h4 : word.BATCH_SIZE ≥ 4#usize := by rw [word.BATCH_SIZE]; decide
  have h8 : word.BATCH_SIZE ≥ 8#usize := by rw [word.BATCH_SIZE]
  simp (disch := simp) only [index_word, UScalar.ofNatCore_val_eq, bind_ok, swap1, swap2, swap4,
    h4, h8, ite_true, WP.spec_ok, swapBytes, uncurry_apply_pair]
  intro i hi
  apply eq_of_byte_eq
  intro k hk
  rw [byte_block _ _ hk]
  simp only [Batch.byte, bsByte, Std.Array.make, Std.Array.from_val, List.getElem!_cons_succ,
    List.getElem!_cons_zero, ← getLsbD_byte _ _ hi, byte_ofBytes _ hk, Batch.compact]
  interval_cases i <;> (
    generalize byte b.w.val[0]! k = a0
    generalize byte b.w.val[1]! k = a1
    generalize byte b.w.val[2]! k = a2
    generalize byte b.w.val[3]! k = a3
    generalize byte b.w.val[4]! k = a4
    generalize byte b.w.val[5]! k = a5
    generalize byte b.w.val[6]! k = a6
    generalize byte b.w.val[7]! k = a7
    unfold swapByte
    bv_decide)


private theorem bit_plane (b : Batch) (i : Nat) (hi : i < 8) (k : Nat) (hk : k < 16)
    (j : Nat) (hj : j < 8) :
    (byte (b.block i) k).getLsbD j = (byte (b.compact j) k).getLsbD i := by
  rw [byte_block _ _ hk, getLsbD_byte _ _ hi]
  interval_cases j <;> simp only [Batch.byte, Batch.compact, bsByte] <;> bv_decide

/-- The same transpose unpacks a bitsliced batch back to eight registers. -/
theorem untranspose_spec (b : Batch) :
    transpose b ⦃ r => ∀ i < 8, r.compact i = b.block i ⦄ := by
  apply WP.spec_mono (transpose_spec b)
  intro r hr i hi
  apply eq_of_byte_eq
  intro k hk
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [← bit_plane r j hj k hk i hi, hr j hj, bit_plane b i hi k hk j hj]

end rind.x86_64.symmetric.low.x86_64.aes_nohw
