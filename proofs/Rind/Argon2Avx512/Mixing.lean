module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Avx512.Funs
public import Rind.Argon2.Permutation
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd
open rind.argon2avx512.low.x86_64.argon2_avx512_impl core.core_arch.x86.avx512f

namespace Rind.Argon2.Avx512
local notation "V" => BitVec 512

theorem lane_of (f : Nat → BitVec 64) {i : Nat} (hi : i < 8) :
    lane64x8 (ofLanes64x8 f) i = f i := by
  interval_cases i <;> simp only [lane64x8, ofLanes64x8] <;>
    (repeat (rw [BitVec.extractLsb'_append_eq_of_le (by omega)])) <;>
    first | exact BitVec.extractLsb'_append_eq_right | exact BitVec.extractLsb'_eq_self

theorem lanes_eq {x y : V} (h : ∀ i < 8, lane64x8 x i = lane64x8 y i) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have := congrArg (fun w => w.getLsbD (k % 64)) (h (k / 64) (by omega))
  simpa only [lane64x8, BitVec.getLsbD_extractLsb', show 64 * (k / 64) + k % 64 = k by omega,
    show decide (k % 64 < 64) = true by simp [Nat.mod_lt], Bool.true_and] using this

def pack (a b c d e f g h : U64) : V :=
  ofLanes64x8 fun j => [a, b, c, d, e, f, g, h][j]!.bv

theorem lane_pack (a b c d e f g h : U64) {i : Nat} (hi : i < 8) :
    lane64x8 (pack a b c d e f g h) i = [a, b, c, d, e, f, g, h][i]!.bv :=
  lane_of _ hi

theorem lane_xor (x y : V) (i : Nat) :
    lane64x8 (x ^^^ y) i = lane64x8 x i ^^^ lane64x8 y i := by
  simp only [lane64x8, BitVec.extractLsb'_xor]

theorem muladd_spec (x y : V) :
    muladd x y = ok (ofLanes64x8 fun i => blaMka (lane64x8 x i) (lane64x8 y i)) := by
  simp only [muladd, _mm512_mul_epu32, _mm512_add_epi64, bind_ok, ok.injEq]
  apply lanes_eq
  intro i hi
  simp only [lane_of _ hi, blaMka]
  rw [← BitVec.mul_two]
  rfl

def rot (x : V) (n : Nat) := ofLanes64x8 fun i => (lane64x8 x i).rotateRight n

private theorem lane_or (x y : V) (i : Nat) :
    lane64x8 (x ||| y) i = lane64x8 x i ||| lane64x8 y i := by
  simp only [lane64x8, BitVec.extractLsb'_or]

private theorem rotations (x : V) :
    ror32 x = ok (rot x 32) ∧ ror24 x = ok (rot x 24) ∧
    ror16 x = ok (rot x 16) ∧ ror63 x = ok (rot x 63) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [ror32, ror24, ror16, ror63, _mm512_srli_epi64, _mm512_slli_epi64,
      _mm512_or_si512, bind_ok, ok.injEq, rot] <;>
    apply lanes_eq <;> intro i hi <;> rw [lane_or, lane_of _ hi, lane_of _ hi, lane_of _ hi] <;> rfl

private theorem plus_pack (a b c d e f g h i j k l m n o p : U64) :
    muladd (pack a b c d e f g h) (pack i j k l m n o p) = ok
      (pack (modifiedAdd a i) (modifiedAdd b j) (modifiedAdd c k) (modifiedAdd d l)
        (modifiedAdd e m) (modifiedAdd f n) (modifiedAdd g o) (modifiedAdd h p)) := by
  simp (disch := decide) only [muladd_spec, ofLanes64x8, lane_pack]
  rfl

private def turn (x y : U64) (r : Nat) : U64 := ⟨(x.bv ^^^ y.bv).rotateRight r⟩

private theorem rot_pack (a b c d e f g h i j k l m n o p : U64) (r : Nat) :
    rot (pack a b c d e f g h ^^^ pack i j k l m n o p) r =
      pack (turn a i r) (turn b j r) (turn c k r) (turn d l r)
        (turn e m r) (turn f n r) (turn g o r) (turn h p r) := by
  simp (disch := decide) only [rot, ofLanes64x8, lane_xor, lane_pack]
  rfl

private theorem shifts (a b c d e f g h : U64) :
    _mm512_permutex_epi64 57#i32 (pack a b c d e f g h) = ok (pack b c d a f g h e) ∧
    _mm512_permutex_epi64 78#i32 (pack a b c d e f g h) = ok (pack c d a b g h e f) ∧
    _mm512_permutex_epi64 147#i32 (pack a b c d e f g h) = ok (pack d a b c h e f g) := by
  simp (disch := decide) only [_mm512_permutex_epi64, ofLanes64x8, lane_pack]
  exact ⟨rfl, rfl, rfl⟩

/-- Each half of a register holds four words of a different 16-word line. -/
def group (x y : State) (j : Nat) :=
  pack x.val[j]! x.val[j + 1]! x.val[j + 2]! x.val[j + 3]!
    y.val[j]! y.val[j + 1]! y.val[j + 2]! y.val[j + 3]!

set_option maxHeartbeats 800000 in
/-- The two sets of four registers process four independent lines in parallel. -/
theorem round_spec (x y z w : State) :
    blake2_round (group x y 0) (group x y 4) (group x y 8) (group x y 12)
      (group z w 0) (group z w 4) (group z w 8) (group z w 12) =
      (let a := permute x
       let b := permute y
       let c := permute z
       let d := permute w
       ok (group a b 0, group a b 4, group a b 8, group a b 12,
         group c d 0, group c d 4, group c d 8, group c d 12)) := by
  simp (maxSteps := 1000000) only [blake2_round, group, g1, g2, diagonalize, undiagonalize,
    _mm512_xor_si512, plus_pack, rotations, rot_pack, shifts, bind_ok, Aeneas.Std.uncurry, permute_eq]
  rfl

end Rind.Argon2.Avx512
