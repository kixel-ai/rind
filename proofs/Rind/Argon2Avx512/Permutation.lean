module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Avx512.Rounds
public import Rind.Argon2.Permutation
@[expose] public section
open Aeneas Aeneas.Std

namespace Rind.Argon2.Avx512
local notation "V" => BitVec 512

theorem word_pack (a b c d e f g h : U64) {i : Nat} (hi : i < 8) :
    word (pack a b c d e f g h) i = [a, b, c, d, e, f, g, h][i]!.bv := by
  have h : pack a b c d e f g h = ofWords fun j => [a, b, c, d, e, f, g, h][j]!.bv := rfl
  rw [h, word_ofWords _ hi]

private theorem plus_pack (a b c d e f g h i j k l m n o p : U64) :
    plus (pack a b c d e f g h) (pack i j k l m n o p) =
      pack (modifiedAdd a i) (modifiedAdd b j) (modifiedAdd c k) (modifiedAdd d l)
        (modifiedAdd e m) (modifiedAdd f n) (modifiedAdd g o) (modifiedAdd h p) := by
  simp (disch := decide) only [plus, ofWords, word_pack]
  rfl

private def turn (x y : U64) (r : Nat) : U64 := ⟨(x.bv ^^^ y.bv).rotateRight r⟩

private theorem rot_pack (a b c d e f g h i j k l m n o p : U64) (r : Nat) :
    rot (pack a b c d e f g h ^^^ pack i j k l m n o p) r =
      pack (turn a i r) (turn b j r) (turn c k r) (turn d l r)
        (turn e m r) (turn f n r) (turn g o r) (turn h p r) := by
  have word_xor (x y : V) (i : Nat) : word (x ^^^ y) i = word x i ^^^ word y i := by
    simp only [word, BitVec.extractLsb'_xor]
  simp (disch := decide) only [rot, ofWords, word_xor, word_pack]
  rfl

private theorem mix_pack (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7
    c0 c1 c2 c3 c4 c5 c6 c7 d0 d1 d2 d3 d4 d5 d6 d7 : U64) :
    mix8 (pack a0 a1 a2 a3 a4 a5 a6 a7) (pack b0 b1 b2 b3 b4 b5 b6 b7)
      (pack c0 c1 c2 c3 c4 c5 c6 c7) (pack d0 d1 d2 d3 d4 d5 d6 d7) =
      (
       let q0 := quartet a0 b0 c0 d0
       let q1 := quartet a1 b1 c1 d1
       let q2 := quartet a2 b2 c2 d2
       let q3 := quartet a3 b3 c3 d3
       let q4 := quartet a4 b4 c4 d4
       let q5 := quartet a5 b5 c5 d5
       let q6 := quartet a6 b6 c6 d6
       let q7 := quartet a7 b7 c7 d7
       (pack q0.1 q1.1 q2.1 q3.1 q4.1 q5.1 q6.1 q7.1, pack q0.2.1 q1.2.1 q2.2.1 q3.2.1 q4.2.1 q5.2.1 q6.2.1 q7.2.1,
         pack q0.2.2.1 q1.2.2.1 q2.2.2.1 q3.2.2.1 q4.2.2.1 q5.2.2.1 q6.2.2.1 q7.2.2.1, pack q0.2.2.2 q1.2.2.2 q2.2.2.2 q3.2.2.2 q4.2.2.2 q5.2.2.2 q6.2.2.2 q7.2.2.2)) := by
  simp only [mix8, plus_pack, rot_pack]
  rfl

private theorem perm_pack (a b c d e f g h : U64) :
    perm (pack a b c d e f g h) 57 = pack b c d a f g h e ∧
    perm (pack a b c d e f g h) 78 = pack c d a b g h e f ∧
    perm (pack a b c d e f g h) 147 = pack d a b c h e f g := by
  simp only [perm, VG.X86_64.permQwords, VG.X86_64.qword256, lane, pack, BitVec.reduceExtractLsb',
    BitVec.reduceToNat, Nat.reduceMul]
  refine ⟨?_, ?_, ?_⟩ <;> bv_decide

private theorem halves_pack (a b c d e f g h i j k l m n o p : U64) :
    halves (pack a b c d e f g h) (pack i j k l m n o p) =
      (pack a b c d i j k l, pack e f g h m n o p) := by
  simp only [halves, shuf, VG.X86_64.shuf4Lanes, ofLanes, lane, pack, BitVec.reduceExtractLsb',
    BitVec.reduceToNat, Nat.reduceMul, Nat.reduceLT, ↓reduceIte, Prod.mk.injEq]
  refine ⟨?_, ?_⟩ <;> bv_decide

private theorem quarters_pack (a b c d e f g h i j k l m n o p : U64) :
    quarters (pack a b c d e f g h) (pack i j k l m n o p) =
      (pack a b i j c d k l, pack e f m n g h o p) := by
  simp only [quarters, shuf, VG.X86_64.shuf4Lanes, ofLanes, lane, pack, BitVec.reduceExtractLsb',
    BitVec.reduceToNat, Nat.reduceMul, Nat.reduceLT, ↓reduceIte, Prod.mk.injEq]
  refine ⟨?_, ?_⟩ <;> bv_decide

private theorem unquarters_pack (a b c d e f g h i j k l m n o p : U64) :
    unquarters (pack a b c d e f g h) (pack i j k l m n o p) =
      (pack a b e f i j m n, pack c d g h k l o p) := by
  simp only [unquarters, shuf, VG.X86_64.shuf4Lanes, ofLanes, lane, pack, BitVec.reduceExtractLsb',
    BitVec.reduceToNat, Nat.reduceMul, Nat.reduceLT, ↓reduceIte, Prod.mk.injEq]
  refine ⟨?_, ?_⟩ <;> bv_decide

/-- Each register holds eight successive words of one of four lines. -/
def rows (x y z w : State) : Registers :=
  let half := fun (s : State) (j : Nat) =>
    pack s.val[j]! s.val[j + 1]! s.val[j + 2]! s.val[j + 3]!
      s.val[j + 4]! s.val[j + 5]! s.val[j + 6]! s.val[j + 7]!
  (half x 0, half x 8, half y 0, half y 8, half z 0, half z 8, half w 0, half w 8)

/-- Each register holds one pair of words from each of four lines. -/
def columns (x y z w : State) : Registers :=
  let pairs := fun (j : Nat) =>
    pack x.val[j]! x.val[j + 1]! y.val[j]! y.val[j + 1]!
      z.val[j]! z.val[j + 1]! w.val[j]! w.val[j + 1]!
  (pairs 0, pairs 2, pairs 4, pairs 6, pairs 8, pairs 10, pairs 12, pairs 14)

set_option maxHeartbeats 4000000 in
/-- Each of the four contiguous lines runs the scalar permutation. -/
theorem runRows_spec (x y z w : State) :
    runRows (rows x y z w) = rows (permute x) (permute y) (permute z) (permute w) := by
  simp only [runRows, rows, halves_pack, round, mix_pack, perm_pack, permute_eq]
  rfl

set_option maxHeartbeats 4000000 in
/-- Each of the four interleaved lines runs the same scalar permutation. -/
theorem runColumns_spec (x y z w : State) :
    runColumns (columns x y z w) = columns (permute x) (permute y) (permute z) (permute w) := by
  simp only [runColumns, columns, quarters_pack, unquarters_pack, round, mix_pack, perm_pack,
    permute_eq]
  rfl

end Rind.Argon2.Avx512
