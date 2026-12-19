module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Avx512.Mixing
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd
open rind.argon2avx512.low.x86_64.argon2_avx512_impl core.core_arch.x86.avx512f

namespace Rind.Argon2.Avx512
local notation "V" => BitVec 512

private theorem pair_of (f : Nat → BitVec 128) {i : Nat} (hi : i < 4) :
    lane128 (ofLanes128 f) i = f i := by
  interval_cases i <;> simp only [lane128, ofLanes128] <;>
    (repeat (rw [BitVec.extractLsb'_append_eq_of_le (by omega)])) <;>
    first | exact BitVec.extractLsb'_append_eq_right | exact BitVec.extractLsb'_eq_self

private theorem pair_lane (x : V) (i j : Nat) (hj : j < 2) :
    lane64 (lane128 x i) j = lane64x8 x (2 * i + j) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [lane64, lane128, lane64x8, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
    show 64 * j + k < 128 by omega, show 128 * i + (64 * j + k) = 64 * (2 * i + j) + k by omega]

private theorem shuffle (m : I32) (x y : V) :
    _mm512_shuffle_i64x2 m x y = ok (ofLanes64x8 fun i =>
      lane64x8 (if i / 2 < 2 then x else y) (2 * (m.bv.toNat / 4 ^ (i / 2) % 4) + i % 2)) := by
  simp only [_mm512_shuffle_i64x2, ok.injEq]
  apply lanes_eq
  intro i hi
  rw [lane_of _ hi, ← show 2 * (i / 2) + i % 2 = i by omega] -- split the output into pairs
  rw [← pair_lane _ _ _ (by omega), pair_of _ (by omega), pair_lane _ _ _ (by omega),
    show 2 * (i / 2) + i % 2 = i by omega]

theorem halves (a b c d e f g h i j k l m n o p : U64) :
    swap_halves (pack a b c d e f g h) (pack i j k l m n o p) =
      ok (pack a b c d i j k l, pack e f g h m n o p) := by
  simp +decide (disch := decide) only [swap_halves, shuffle, bind_ok, ofLanes64x8, ite_true,
    ite_false, lane_pack]
  rfl

private theorem middle (a b c d e f g h : U64) :
    (do
      let idx ← _mm512_setr_epi64 0#i64 1#i64 4#i64 5#i64 2#i64 3#i64 6#i64 7#i64
      _mm512_permutexvar_epi64 idx (pack a b c d e f g h)) = ok (pack a b e f c d g h) := by
  simp (disch := decide) only [_mm512_setr_epi64, _mm512_permutexvar_epi64, bind_ok, ofLanes64x8, lane_pack]
  rfl

theorem quarters (a b c d e f g h i j k l m n o p : U64) :
    swap_quarters (pack a b c d e f g h) (pack i j k l m n o p) =
      ok (pack a b i j c d k l, pack e f m n g h o p) ∧
    unswap_quarters (pack a b c d e f g h) (pack i j k l m n o p) =
      ok (pack a b e f i j m n, pack c d g h k l o p) := by
  have mid := middle
  simp only [_mm512_setr_epi64, bind_ok] at mid
  simp only [swap_quarters, unswap_quarters, halves, _mm512_setr_epi64, bind_ok,
    Aeneas.Std.uncurry, mid, and_self]

end Rind.Argon2.Avx512
