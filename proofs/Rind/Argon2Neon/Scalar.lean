module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Neon.Funs
public import Rind.Argon2.Permutation
public import Rind.Argon2Neon.Access
@[expose] public section
open Aeneas Aeneas.Std Result
open rind.argon2neon.low.aarch64.argon2.scalar

namespace Rind.Argon2.Neon

def rider (s : State) : Result State := do
  let s ← half s COLUMNS 32#u32 24#u32
  let s ← half s COLUMNS 16#u32 63#u32
  let s ← half s DIAGONALS 32#u32 24#u32
  half s DIAGONALS 16#u32 63#u32

private theorem blamka_spec (x y : U64) : blamka x y = ok (modifiedAdd x y) := by
  simp only [blamka, lift, bind_ok, modifiedAdd, blaMka, core.num.U64.wrapping_mul,
    core.num.U64.wrapping_add, UScalar.wrapping_add, UScalar.wrapping_mul, UScalar.cast,
    ← BitVec.mul_two]
  rfl

private theorem rotate (x y : U64) (n : U32) :
    core.num.U64.rotate_right (x ^^^ y) n = rotateXor x y n := rfl

private theorem next (it : core.slice.iter.Iter (Std.Array Usize 4#usize))
    (h : it.i < it.slice.val.length) :
    core.slice.iter.IteratorSliceIter.next it =
      ok (some it.slice.val[it.i]!, { it with i := it.i + 1 }) := by
  unfold core.slice.iter.IteratorSliceIter.next
  rw [dite_eq_left (by simp; omega), getElem!_pos it.slice.val it.i h]
  rfl

private theorem stop (it : core.slice.iter.Iter (Std.Array Usize 4#usize))
    (h : it.slice.val.length ≤ it.i) :
    core.slice.iter.IteratorSliceIter.next it = ok (none, it) := by
  unfold core.slice.iter.IteratorSliceIter.next
  rw [dite_eq_right (by simp; omega)]

private def words (s : State) : State :=
  Std.Array.make 16#usize [s.val[0]!, s.val[1]!, s.val[2]!, s.val[3]!, s.val[4]!, s.val[5]!,
    s.val[6]!, s.val[7]!, s.val[8]!, s.val[9]!, s.val[10]!, s.val[11]!, s.val[12]!, s.val[13]!,
    s.val[14]!, s.val[15]!]

private theorem words_eq (s : State) : words s = s := by
  apply Std.Array.ext
  apply List.ext_getElem (by simp)
  intro i hi hj
  have h : i < 16 := by simpa using hj
  rw [← getElem!_pos s.val i hj]
  interval_cases i <;> rfl

set_option maxHeartbeats 1500000 in
theorem rider_spec (s : State) : rider s = ok (permute s) := by
  conv_lhs => rw [← words_eq s]
  rw [permute_eq]
  simp only [rider, half, half_loop, COLUMNS, DIAGONALS, words,
    SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
  iterate 20
    rw [loop]
    simp (disch := decide) only [half_loop.body, next, stop, bind_ok, Aeneas.Std.uncurry, lift,
      read, write, blamka_spec, rotate, Array.set_val_eq, Array.make_val, Slice.from_val, index_val,
      List.set_cons_succ, List.set_cons_zero, List.getElem!_cons_zero,
      List.getElem!_cons_nzero', Nat.reduceSub, Nat.reduceAdd]
  apply congrArg ok
  apply Std.Array.ext
  simp only [line, quartet, Array.set_val_eq, Array.make_val, index_val,
    List.set_cons_succ, List.set_cons_zero]

end Rind.Argon2.Neon
