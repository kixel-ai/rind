module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Neon.DriverModel
public import Rind.Argon2.Lines
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Rind.Argon2.Neon
open Pairs rind.argon2 rind.argon2.low.generic.argon2

private theorem unpack_pack (s : State) : unpack (pack s) = s := by
  apply Std.Array.ext
  rw [unpack, Array.make_val]
  apply List.ext_getElem (by simp)
  intro i h h'
  have hi' : i < 16 := by simpa using h'
  rw [List.getElem_ofFn, ← getElem!_pos s.val i h']
  dsimp only
  interval_cases i <;>
    simp (disch := decide) only [pack, Array.make_val, List.getElem!_cons_zero,
      List.getElem!_cons_nzero', Nat.reduceDiv, Nat.reduceMod, Nat.reduceSub, pair, lo, hi]

private def gather (f : Nat → State) : Lines :=
  Std.Array.make 8#usize (List.ofFn fun i : Fin 8 => f i.val)

private theorem run_spec (fill : Fill) (f : Nat → State) :
    run fill f = ok (gather fun i => permute (f i)) := by
  cases fill <;>
    simp only [run, round_spec, rider_spec, bind_ok, Aeneas.Std.uncurry] <;>
    simp (disch := decide) only [batch, Array.make_val,
      List.getElem!_cons_zero, List.getElem!_cons_nzero', Nat.reduceSub, unpack_pack] <;> rfl

private theorem gather_read (f : Nat → State) (i : Nat) (hi : i < 8) :
    (gather f).val[i]! = f i := by
  rw [gather, Array.make_val, getElem!_pos _ _ (by simp; omega), List.getElem_ofFn]

private theorem first (fill : Fill) (b : Argon2Block) :
    (do
      let v ← run fill (contiguous b)
      ok (writeContiguous v)) = ok ((List.range 8).foldl rowStep b) := by
  have h : contiguous b = row b := by
    funext i
    unfold contiguous row
    congr 2
    funext j
    rw [show 2 * (8 * i + j.val / 2) + j.val % 2 = 16 * i + j.val by omega]
  rw [h, run_spec, bind_ok]
  apply congrArg ok
  suffices ∀ z : Argon2Block, (∀ r < 8, row z r = permute (row b r)) →
      writeContiguous (gather fun r => permute (row b r)) = z from this _ (rows_permute b)
  intro z hz
  apply Std.Array.ext
  rw [writeContiguous, Array.make_val]
  apply List.ext_getElem (by simp)
  intro i hi hj
  have hi' : i < 128 := by simpa using hj
  rw [List.getElem_ofFn, gather_read _ _ (by omega), ← hz _ (by omega), row_word _ _ _ (by omega),
    Nat.div_add_mod, ← getElem!_pos z.val i hj]

private theorem second (fill : Fill) (b : Argon2Block) :
    (do
      let v ← run fill (strided b)
      ok (writeStrided v)) = ok ((List.range 8).foldl columnStep b) := by
  have h : strided b = column b := by
    funext i
    unfold strided column
    congr 2
    funext j
    rw [show 2 * (i + 8 * (j.val / 2)) + j.val % 2 =
      16 * (j.val / 2) + 2 * i + j.val % 2 by omega]
  rw [h, run_spec, bind_ok]
  apply congrArg ok
  apply Std.Array.ext
  rw [writeStrided, Array.make_val]
  apply List.ext_getElem (by simp)
  intro i hi hj
  have hi' : i < 128 := by simpa using hj
  rw [List.getElem_ofFn, gather_read _ _ (by omega), ← columns_permute b _ (by omega),
    column_word _ _ _ (by omega), ← getElem!_pos _ i hj]
  dsimp only
  congr 1
  have hd : i / 2 / 8 = i / 16 := by rw [Nat.div_div_eq_div_mul]
  omega

/-- Both NEON kernels write the RFC 9106 compression in Set and Xor mode. -/
theorem compress_spec (fill : Fill) (x y : Argon2Block) (out : Option Argon2Block) :
    compress fill x y out = ok (match out with
      | none => blockG x y
      | some old => low.argon2Xor old (blockG x y)) := by
  have h₁ := first fill (low.argon2Xor x y)
  have h₂ := second fill ((List.range 8).foldl rowStep (low.argon2Xor x y))
  simp only [run_spec, bind_ok, ok.injEq] at h₁ h₂
  simp only [compress, run_spec, bind_ok, h₁, h₂]
  cases out with
  | none => rfl
  | some old => rw [xor_swap _ _ old]; rfl

end Rind.Argon2.Neon
