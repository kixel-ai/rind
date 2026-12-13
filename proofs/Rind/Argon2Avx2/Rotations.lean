module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.X86_64.Simd
public import Rind.ValeBytes
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd rind.vale
namespace Rind.Argon2.Avx2
local notation "V" => BitVec 256

private theorem bits (f : Nat → BitVec 64) (k : Nat) (hk : k < 256) :
    (ofLanes64x4 f).getLsbD k = (f (k / 64)).getLsbD (k % 64) := by
  simp only [ofLanes64x4, BitVec.getLsbD_append]
  split_ifs <;>
    first
    | rw [show k / 64 = 0 by omega, show k % 64 = k by omega]
    | rw [show k / 64 = 1 by omega, show k % 64 = k - 64 by omega]
    | rw [show k / 64 = 2 by omega, show k % 64 = k - 64 - 64 by omega]
    | rw [show k / 64 = 3 by omega, show k % 64 = k - 64 - 64 - 64 by omega]

private theorem halves (f : Nat → BitVec 128) (k : Nat) (hk : k < 256) :
    (ofHalves f).getLsbD k = (f (k / 128)).getLsbD (k % 128) := by
  simp only [ofHalves, BitVec.getLsbD_append]
  split
  · rw [show k / 128 = 0 by omega, show k % 128 = k by omega]
  · rw [show k / 128 = 1 by omega, show k % 128 = k - 128 by omega]

/-- VPSHUFB indexes within one 128-bit half. Each mask rotates its two words separately. -/
theorem rotate_bytes (x mask : V) (n : Nat) (hn : n < 8)
    (hm : ∀ j < 2, ∀ i < 16, (byte (half mask j) i).msb = false ∧
      (byte (half mask j) i).toNat = i / 8 * 8 + (i + n) % 8) :
    core.core_arch.x86.avx2._mm256_shuffle_epi8 x mask =
      ok (ofLanes64x4 fun i => (lane64x4 x i).rotateRight (8 * n)) := by
  simp only [core.core_arch.x86.avx2._mm256_shuffle_epi8, ok.injEq]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [halves _ k hk, bits _ k hk, getLsbD_ofBytes _ (by omega)]
  have h := hm (k / 128) (by omega) (k % 128 / 8) (by omega)
  simp only [h.1, h.2, Bool.false_eq_true, ite_false]
  rw [getLsbD_byte _ _ (show k % 128 % 8 < 8 by omega)]
  simp only [half, lane64x4, BitVec.getLsbD_rotateRight, BitVec.getLsbD_extractLsb']
  split <;> simp (disch := omega) only [decide_eq_true, Bool.true_and] <;>
    congr 1 <;> omega

theorem rotate32 (x : V) :
    core.core_arch.x86.avx2._mm256_shuffle_epi32 177#i32 x =
      ok (ofLanes64x4 fun i => (lane64x4 x i).rotateRight 32) := by
  simp only [core.core_arch.x86.avx2._mm256_shuffle_epi32, ok.injEq]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [halves _ k hk, bits _ k hk]
  have h : (177#i32).bv.toNat = 177 := rfl
  simp only [ofLanes32, BitVec.getLsbD_append, h, lane32, half, lane64x4,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_rotateRight]
  interval_cases k <;> simp

private theorem double (x : BitVec 64) : x + x = x <<< 1 := by
  rw [← BitVec.mul_two, BitVec.shiftLeft_eq_mul_twoPow]
  rfl

private theorem rotate63_word (x : BitVec 64) :
    (x >>> 63) ^^^ (x + x) = x.rotateRight 63 := by
  rw [double]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_rotateRight]
  by_cases hz : k = 0
  · simp [hz]
  · rw [BitVec.getLsbD_of_ge x (63 + k) (by omega)]
    simp [hk, show ¬k < 1 by omega]

theorem rotate63 (x : V) :
    (ofLanes64x4 fun i => lane64x4 x i >>> 63) ^^^
      (ofLanes64x4 fun i => lane64x4 x i + lane64x4 x i) =
      ofLanes64x4 fun i => (lane64x4 x i).rotateRight 63 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_xor, bits _ k hk, ← rotate63_word]

theorem rotate24 (x : V) :
    core.core_arch.x86.avx2._mm256_shuffle_epi8 x
      0x0a09080f0e0d0c0b02010007060504030a09080f0e0d0c0b0201000706050403#256 =
      ok (ofLanes64x4 fun i => (lane64x4 x i).rotateRight 24) := by
  apply rotate_bytes x _ 3 (by decide)
  intro j hj i hi
  interval_cases j <;> interval_cases i <;> decide

theorem rotate16 (x : V) :
    core.core_arch.x86.avx2._mm256_shuffle_epi8 x
      0x09080f0e0d0c0b0a010007060504030209080f0e0d0c0b0a0100070605040302#256 =
      ok (ofLanes64x4 fun i => (lane64x4 x i).rotateRight 16) := by
  apply rotate_bytes x _ 2 (by decide)
  intro j hj i hi
  interval_cases j <;> interval_cases i <;> decide

end Rind.Argon2.Avx2
