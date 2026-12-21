module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2.MixingSpec
public import Rind.X86_64.Argon2Avx512Binding
public import Mathlib.Tactic.IntervalCases
@[expose] public section
open Aeneas Aeneas.Std VG.X86_64
namespace Rind.Argon2.Avx512

local notation "V" => BitVec 512

/-- Quadword `i` of a register, and the register of eight quadwords. -/
def word (x : V) (i : Nat) : BitVec 64 := x.extractLsb' (64 * i) 64
def ofWords (f : Nat → BitVec 64) : V :=
  f 7 ++ f 6 ++ f 5 ++ f 4 ++ f 3 ++ f 2 ++ f 1 ++ f 0

/-- 128-bit lane `i` of a register, and the register `setZ` writes from its
four lanes. -/
def lane (x : V) (i : Nat) : BitVec 128 := x.extractLsb' (128 * i) 128
def ofLanes (f : Nat → BitVec 128) : V := (f 3 ++ f 2) ++ (f 1 ++ f 0)

theorem word_ofWords (f : Nat → BitVec 64) {i : Nat} (hi : i < 8) : word (ofWords f) i = f i := by
  interval_cases i <;> simp only [word, ofWords] <;>
    (repeat (rw [BitVec.extractLsb'_append_eq_of_le (by omega)])) <;>
    first | exact BitVec.extractLsb'_append_eq_right | exact BitVec.extractLsb'_eq_self

theorem words_ext {x y : V} (h : ∀ i < 8, word x i = word y i) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have := congrArg (fun w => w.getLsbD (k % 64)) (h (k / 64) (by omega))
  simpa only [word, BitVec.getLsbD_extractLsb', show 64 * (k / 64) + k % 64 = k by omega,
    show decide (k % 64 < 64) = true by simp [Nat.mod_lt], Bool.true_and] using this

private theorem ext_ext {w : Nat} (x : BitVec w) (a b c d : Nat) (h : c + d ≤ b) :
    (x.extractLsb' a b).extractLsb' c d = x.extractLsb' (a + c) d := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
    show c + k < b by omega, Nat.add_assoc]

theorem word_ofLanes (f : Nat → BitVec 128) {k : Nat} (hk : k < 8) :
    word (ofLanes f) k = qword (f (k / 2)) (k % 2) := by
  interval_cases k <;> simp only [word, ofLanes, qword, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod,
    BitVec.extractLsb'_append_eq_ite] <;> simp

theorem qword_lane (x : V) (k : Nat) : qword (lane x (k / 2)) (k % 2) = word x k := by
  simp only [qword, lane, word, ext_ext _ _ _ _ _ (show 64 * (k % 2) + 64 ≤ 128 by omega)]
  congr 1
  omega

theorem dword_lane (x : V) (k : Nat) :
    dword (lane x (k / 2)) (2 * (k % 2)) = (word x k).setWidth 32 := by
  simp only [dword, lane, word, ext_ext _ _ _ _ _ (show 32 * (2 * (k % 2)) + 32 ≤ 128 by omega),
    BitVec.setWidth_eq_extractLsb' (show 32 ≤ 64 by omega),
    ext_ext _ _ _ _ _ (show 0 + 32 ≤ 64 by omega)]
  congr 1
  omega

/-- BlaMka's sum and the rotation on each of the eight words. -/
def plus (x y : V) := ofWords fun i => blaMka (word x i) (word y i)
def rot (x : V) (n : Nat) := ofWords fun i => (word x i).rotateRight n

/-- Eight independent applications of the RFC's mixing function. -/
def mix8 (a b c d : V) :=
  let a := plus a b
  let d := rot (d ^^^ a) 32
  let c := plus c d
  let b := rot (b ^^^ c) 24
  let a := plus a b
  let d := rot (d ^^^ a) 16
  let c := plus c d
  (a, rot (b ^^^ c) 63, c, d)

/-! VG's semantics of each EVEX.512 form on whole registers (`ZOp.exec`). -/

def bin (op : ZBinOp) (x y : V) : V := ofLanes fun i => op.sse.eval (lane x i) (lane y i)
def ror (x : V) (n : BitVec 8) : V := ofLanes fun i => rorQwords (lane x i) n
def perm (x : V) (n : BitVec 8) : V :=
  permQwords (lane x 3 ++ lane x 2) n ++ permQwords (lane x 1 ++ lane x 0) n
def shuf (x y : V) (n : BitVec 8) : V := ofLanes (shuf4Lanes (lane x) (lane y) n)

theorem word_add (x y : V) {k : Nat} (hk : k < 8) :
    word (bin .vpaddq x y) k = word x k + word y k := by
  rw [bin, word_ofLanes _ hk]
  simp only [ZBinOp.sse, XBinOp.eval]
  rw [← qword_lane x k, ← qword_lane y k]
  rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h | h <;> rw [h] <;>
    simp only [qword, Nat.reduceMul, BitVec.extractLsb'_append_eq_right,
      BitVec.extractLsb'_append_eq_left]

theorem word_mul (x y : V) {k : Nat} (hk : k < 8) :
    word (bin .vpmuludq x y) k =
      ((word x k).setWidth 32).setWidth 64 * ((word y k).setWidth 32).setWidth 64 := by
  rw [bin, word_ofLanes _ hk]
  simp only [ZBinOp.sse, XBinOp.eval]
  rw [← dword_lane x k, ← dword_lane y k]
  rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with h | h <;> rw [h] <;>
    simp only [qword, Nat.reduceMul, BitVec.extractLsb'_append_eq_right,
      BitVec.extractLsb'_append_eq_left]

theorem xor_eq (x y : V) : bin .vpxord x y = x ^^^ y := by
  simp only [bin, ZBinOp.sse, XBinOp.eval, lane, ofLanes]
  bv_decide

theorem ror_eq (x : V) (n : BitVec 8) (h : n.toNat < 64) : ror x n = rot x n.toNat := by
  apply words_ext
  intro k hk
  rw [ror, rot, word_ofLanes _ hk, word_ofWords _ hk, rorQwords, ← qword_lane x k,
    Nat.mod_eq_of_lt h]
  rcases (by omega : k % 2 = 0 ∨ k % 2 = 1) with e | e <;> rw [e] <;>
    simp only [qword, Nat.reduceMul, BitVec.extractLsb'_append_eq_right,
      BitVec.extractLsb'_append_eq_left]

/-- The four instructions of BlaMka: `a + b + 2 * lo a * lo b` on each word. -/
theorem blamka (x y : V) :
    bin .vpaddq (bin .vpaddq x y) (bin .vpaddq (bin .vpmuludq x y) (bin .vpmuludq x y)) =
      plus x y := by
  apply words_ext
  intro k hk
  rw [word_add _ _ hk, word_add _ _ hk, word_add _ _ hk, word_mul _ _ hk, plus,
    word_ofWords _ hk, blaMka, ← BitVec.mul_two]
  rfl

end Rind.Argon2.Avx512
