module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Ssse3.Funs
public import Rind.Argon2.MixingSpec
public import Rind.Argon2.Rotations
public import Rind.ValeBytes
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd rind.vale
open rind.argon2ssse3.low.x86_64.argon2_ssse3
open core.core_arch.x86.sse2 core.core_arch.x86.ssse3

namespace Rind.Argon2.Ssse3

def pair (a b : U64) : BitVec 128 := b.bv ++ a.bv

theorem lo (x y : BitVec 64) : lane64 (x ++ y) 0 = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [lane64, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hk,
    decide_true, Bool.true_and, Nat.mul_zero, Nat.zero_add, ite_true]

theorem hi (x y : BitVec 64) : lane64 (x ++ y) 1 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [lane64, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hk,
    decide_true, Bool.true_and, Nat.mul_one, show ¬(64 + k < 64) by omega, ite_false, Nat.add_sub_cancel_left]

private theorem even (x y : BitVec 64) : lane32 (x ++ y) 0 = y.setWidth 32 ∧
    lane32 (x ++ y) 2 = x.setWidth 32 := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro k hk <;>
    simp only [lane32, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
      Nat.reduceMul, Nat.zero_add, show k < 64 by omega, show ¬(64 + k < 64) by omega,
      ite_true, ite_false, Nat.add_sub_cancel_left]

theorem blamka_spec (a b c d : U64) :
    ssse3_blamka (pair a b) (pair c d) = ok (pair (modifiedAdd a c) (modifiedAdd b d)) := by
  simp only [ssse3_blamka, _mm_mul_epu32, _mm_add_epi64, pair, even, lo, hi,
    bind_ok, modifiedAdd, blaMka, ← BitVec.mul_two]
  rfl

private theorem shuffle (a b : U64) (mask : BitVec 128) (n : Nat) (hn : n < 8)
    (hm : ∀ i < 16, (byte mask i).msb = false ∧
      (byte mask i).toNat % 16 = i / 8 * 8 + (i + n) % 8) :
    _mm_shuffle_epi8 (pair a b) mask =
      ok (b.bv.rotateRight (8 * n) ++ a.bv.rotateRight (8 * n)) := by
  simp only [_mm_shuffle_epi8, ok.injEq]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [getLsbD_ofBytes _ hk]
  have h := hm (k / 8) (by omega)
  simp only [h.1, h.2, Bool.false_eq_true, ite_false]
  rw [getLsbD_byte _ _ (show k % 8 < 8 by omega)]
  by_cases hk' : k < 64
  · simp only [pair, BitVec.getLsbD_append, hk', ite_true, BitVec.getLsbD_rotateRight,
      show k / 8 / 8 = 0 by omega, show 8 * n % 64 = 8 * n by omega]
    split_ifs <;> first | omega | (congr 1; omega)
  simp only [pair, BitVec.getLsbD_append, hk', ite_false, BitVec.getLsbD_rotateRight,
    show k / 8 / 8 = 1 by omega, show 8 * n % 64 = 8 * n by omega,
    show decide (k - 64 < 64) = true by simp; omega, Bool.true_and]
  split_ifs <;> first | omega | (congr 1; omega)

private theorem rotr32 (a b : U64) : ssse3_rotr32 (pair a b) =
    ok (b.bv.rotateRight 32 ++ a.bv.rotateRight 32) := by
  simp only [ssse3_rotr32, _mm_shuffle_epi32, ok.injEq]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have himm : (177#i32).bv.toNat = 177 := rfl
  simp only [ofLanes32, lane32, pair, himm, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append, BitVec.getLsbD_rotateRight]
  interval_cases k <;> simp

private theorem rotr24 (a b : U64) : ssse3_rotr24 (pair a b) =
    ok (b.bv.rotateRight 24 ++ a.bv.rotateRight 24) := by
  have hm : _mm_setr_epi8 3#i8 4#i8 5#i8 6#i8 7#i8 0#i8 1#i8 2#i8
      11#i8 12#i8 13#i8 14#i8 15#i8 8#i8 9#i8 10#i8 = ok 0x0a09080f0e0d0c0b0201000706050403#128 := rfl
  rw [ssse3_rotr24, hm, bind_ok]
  apply shuffle a b 0x0a09080f0e0d0c0b0201000706050403#128 3 (by decide)
  intro i hi
  interval_cases i <;> decide

private theorem rotr16 (a b : U64) : ssse3_rotr16 (pair a b) =
    ok (b.bv.rotateRight 16 ++ a.bv.rotateRight 16) := by
  have hm : _mm_setr_epi8 2#i8 3#i8 4#i8 5#i8 6#i8 7#i8 0#i8 1#i8
      10#i8 11#i8 12#i8 13#i8 14#i8 15#i8 8#i8 9#i8 = ok 0x09080f0e0d0c0b0a0100070605040302#128 := rfl
  rw [ssse3_rotr16, hm, bind_ok]
  apply shuffle a b 0x09080f0e0d0c0b0a0100070605040302#128 2 (by decide)
  intro i hi
  interval_cases i <;> decide

private theorem append_xor (a b c d : BitVec 64) :
    ((a ++ b : BitVec 128) ^^^ (c ++ d)) = (a ^^^ c) ++ (b ^^^ d) := BitVec.xor_append

private theorem rotr63 (a b : U64) : ssse3_rotr63 (pair a b) =
    ok (b.bv.rotateRight 63 ++ a.bv.rotateRight 63) := by
  have n : (63#i32).bv.toNat % 256 = 63 := rfl
  simp only [ssse3_rotr63, _mm_srli_epi64, _mm_add_epi64, _mm_xor_si128, n, pair,
    lo, hi, bind_ok, append_xor, rotate63_word]

theorem xor_pair (a b c d : U64) : pair a b ^^^ pair c d = pair (a ^^^ c) (b ^^^ d) := by
  exact BitVec.xor_append

theorem turn32 (a b c d : U64) :
    ssse3_rotr32 (pair a b ^^^ pair c d) =
      ok (pair (rotateXor a c 32#u32) (rotateXor b d 32#u32)) := by
  rw [xor_pair, rotr32]
  rfl

theorem turn24 (a b c d : U64) :
    ssse3_rotr24 (pair a b ^^^ pair c d) =
      ok (pair (rotateXor a c 24#u32) (rotateXor b d 24#u32)) := by
  rw [xor_pair, rotr24]
  rfl

theorem turn16 (a b c d : U64) :
    ssse3_rotr16 (pair a b ^^^ pair c d) =
      ok (pair (rotateXor a c 16#u32) (rotateXor b d 16#u32)) := by
  rw [xor_pair, rotr16]
  rfl

theorem turn63 (a b c d : U64) :
    ssse3_rotr63 (pair a b ^^^ pair c d) =
      ok (pair (rotateXor a c 63#u32) (rotateXor b d 63#u32)) := by
  rw [xor_pair, rotr63]
  rfl

theorem align (a b c d : U64) : _mm_alignr_epi8 8#i32 (pair a b) (pair c d) = ok (pair d a) := by
  have n : (8#i32).bv.toNat % 256 = 8 := rfl
  simp only [_mm_alignr_epi8, pair, ok.injEq, n]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
    hk, decide_true, Bool.true_and, Nat.reduceMul]
  split_ifs <;> first | omega | (congr 1; omega)

end Rind.Argon2.Ssse3
