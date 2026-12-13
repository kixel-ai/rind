module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Avx2.Funs
public import Rind.X86_64.Ed25519Avx2Vec
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd rind.x86_64.Avx2Vec
open rind.argon2avx2.low.x86_64.argon2
namespace Rind.Argon2.Avx2

local notation "V" => BitVec 256

/-- For two contiguous rows, each register holds four successive words. -/
def shift (n : Nat) (x : V) : V := ofLanes64x4 fun i => lane64x4 x ((i + n) % 4)

/-- In a column pair, a register holds two words from each of two columns.
The next word after each odd word belongs to the other register. -/
def across (x y : V) : V :=
  lane64x4 y 2 ++ lane64x4 x 3 ++ lane64x4 y 0 ++ lane64x4 x 1

private def swapPairs (x : V) := ofLanes64x4 fun i => lane64x4 x (177 / 4 ^ i % 4)

private def blend (mask : Nat) (x y : V) :=
  ofLanes32x8 fun i => if mask.testBit i then lane32x8 y i else lane32x8 x i

private theorem pair (x y : V) (mask i : Nat) (hi : i < 4)
    (he : mask.testBit (2 * i) = mask.testBit (2 * i + 1)) :
    lane64x4 (blend mask x y) i = lane64x4 (if mask.testBit (2 * i) then y else x) i := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_lane64x4 _ hi, toNat_lane64x4 _ hi]
  simp only [blend, lane32x8_ofLanes32x8 _ (show 2 * i < 8 by omega),
    lane32x8_ofLanes32x8 _ (show 2 * i + 1 < 8 by omega), he]
  split <;> rfl

private theorem left (x y : V) : swapPairs (blend 51 x y) = across x y := by
  simp +decide (disch := decide) [swapPairs, ofLanes64x4, pair, across]

private theorem right (x y : V) : swapPairs (blend 204 x y) = across y x := by
  simp +decide (disch := decide) [swapPairs, ofLanes64x4, pair, across]

/-- The extracted two-row round aligns the diagonals and restores the row order. -/
theorem rows_spec (a0 a1 b0 b1 c0 c1 d0 d1 : V) :
    round_rows a0 a1 b0 b1 c0 c1 d0 d1 = (do
      let (a, b, c, d) ← gb a0 b0 c0 d0
      let (e, f, g, h) ← gb a1 b1 c1 d1
      let (a, b, c, d) ← gb a (shift 1 b) (shift 2 c) (shift 3 d)
      let (e, f, g, h) ← gb e (shift 1 f) (shift 2 g) (shift 3 h)
      ok (a, e, shift 3 b, shift 3 f, shift 2 c, shift 2 g, shift 1 d, shift 1 h)) := by
  have one (v : V) : core.core_arch.x86.avx2._mm256_permute4x64_epi64 57#i32 v = ok (shift 1 v) := rfl
  have two (v : V) : core.core_arch.x86.avx2._mm256_permute4x64_epi64 78#i32 v = ok (shift 2 v) := rfl
  have three (v : V) : core.core_arch.x86.avx2._mm256_permute4x64_epi64 147#i32 v = ok (shift 3 v) := rfl
  simp only [round_rows, one, two, three, bind_ok]

/-- The two column pairs gather the same diagonals across register boundaries. -/
theorem columns_spec (a0 a1 b0 b1 c0 c1 d0 d1 : V) :
    round_columns a0 a1 b0 b1 c0 c1 d0 d1 = (do
      let (a, b, c, d) ← gb a0 b0 c0 d0
      let (e, f, g, h) ← gb a1 b1 c1 d1
      let (a, b', c', d') ← gb a (across b f) g (across h d)
      let (e, f', g', h') ← gb e (across f b) c (across d h)
      ok (a, e, across f' b', across b' f', g', c', across d' h', across h' d')) := by
  have lo (x y : V) : core.core_arch.x86.avx2._mm256_blend_epi32 51#i32 x y = ok (blend 51 x y) := rfl
  have hi (x y : V) : core.core_arch.x86.avx2._mm256_blend_epi32 204#i32 x y = ok (blend 204 x y) := rfl
  have swap (x : V) : core.core_arch.x86.avx2._mm256_permute4x64_epi64 177#i32 x = ok (swapPairs x) := rfl
  simp only [round_columns, round_columns.closure.Insts.CoreOpsFunctionFnTuple__m256i__m256i.call,
    core.mem.swap, lo, hi, swap, bind_ok, left, right]
  rfl

end Rind.Argon2.Avx2
