module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Avx2.DriverModel
public import Rind.Argon2.Lines
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd

namespace Rind.Argon2.Avx2
open rind.argon2 rind.argon2.low.generic.argon2

private theorem unpack (b : Argon2Block) (i : Fin 32) (j : Nat) (hj : j < 4) :
    lane64x4 (load b i) j = b.val[4 * i.val + j]!.bv := by
  simp only [load, lane_pack _ _ _ _ hj]
  interval_cases j <;> rfl

private theorem store_load (b : Argon2Block) : store (load b) = b := by
  apply Std.Array.ext
  rw [store, Array.make_val]
  apply List.ext_getElem (by simp)
  intro i hi hi'
  rw [List.getElem_ofFn, unpack _ _ _ (by omega), ← getElem!_pos b.val i hi']
  simp only [show 4 * (i / 4) + i % 4 = i by omega]

private theorem load_xor (x y : Argon2Block) (i : Fin 32) :
    load (low.argon2Xor x y) i = load x i ^^^ load y i := by
  have lane (j : Nat) (hj : j < 4) :
      lane64x4 (load (low.argon2Xor x y) i) j = lane64x4 (load x i ^^^ load y i) j := by
    have h (a b : BitVec 256) : lane64x4 (a ^^^ b) j = lane64x4 a j ^^^ lane64x4 b j := by
      simp only [lane64x4, BitVec.extractLsb'_xor]
    rw [h, unpack _ _ _ hj, unpack _ _ _ hj, unpack _ _ _ hj, low.argon2Xor, Array.make_val,
      getElem!_pos _ _ (by simp; omega), List.getElem_zipWith, ← getElem!_pos x.val,
      ← getElem!_pos y.val]
    rfl
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have := congrArg (fun w => w.getLsbD (k % 64)) (lane (k / 64) (by omega))
  simpa only [lane64x4, BitVec.getLsbD_extractLsb', show 64 * (k / 64) + k % 64 = k by omega,
    show decide (k % 64 < 64) = true by simp [Nat.mod_lt], Bool.true_and] using this

private theorem readRows_load (b : Argon2Block) (i : Fin 4) :
    readRows (load b) i = rows (row b (2 * i.val)) (row b (2 * i.val + 1)) := by
  simp (disch := decide) only [readRows, rows, load, row_word]
  fin_cases i <;> rfl

private theorem readColumns_load (b : Argon2Block) (i : Fin 4) :
    readColumns (load b) i = columns (column b (2 * i.val)) (column b (2 * i.val + 1)) := by
  simp (disch := decide) only [readColumns, columns, load, column_word]
  fin_cases i <;> rfl

private theorem write_read_rows (v : Vectors) : writeRows (readRows v) = v := by
  funext i
  fin_cases i <;> rfl

private theorem write_read_columns (v : Vectors) : writeColumns (readColumns v) = v := by
  funext i
  fin_cases i <;> rfl

private theorem four_ok (f : Fin 4 → Result Registers) (v : Fin 4 → Registers)
    (h : ∀ i, f i = ok (v i)) : four f = ok v := by
  simp only [four, h, bind_ok, ok.injEq]
  funext i
  fin_cases i <;> rfl

private theorem allRows (b : Argon2Block) :
    (four fun i => runRows (readRows (load b) i)) =
      ok (readRows (load ((List.range 8).foldl rowStep b))) := by
  apply four_ok
  intro i
  rw [readRows_load, runRows_spec, readRows_load, rows_permute _ _ (by omega),
    rows_permute _ _ (by omega)]

private theorem allColumns (b : Argon2Block) :
    (four fun i => runColumns (readColumns (load b) i)) =
      ok (readColumns (load ((List.range 8).foldl columnStep b))) := by
  apply four_ok
  intro i
  rw [readColumns_load, runColumns_spec, readColumns_load, columns_permute _ _ (by omega),
    columns_permute _ _ (by omega)]

/-- The complete AVX2 kernel implements RFC 9106 §3.5 in either output mode. -/
theorem compress_spec (x y : Argon2Block) (out : Option Argon2Block) :
    compress x y out = ok (match out with
      | none => blockG x y
      | some old => low.argon2Xor old (blockG x y)) := by
  have xor (a b c : Argon2Block) :
      low.argon2Xor a (low.argon2Xor b c) = low.argon2Xor c (low.argon2Xor a b) := by
    apply Function.LeftInverse.injective (show Function.LeftInverse store load from store_load)
    funext i
    simp only [load_xor]
    rw [← BitVec.xor_assoc, BitVec.xor_comm]
  simp only [compress, ← load_xor, allRows, allColumns, bind_ok, write_read_rows,
    write_read_columns]
  cases out with
  | none => simp only [← load_xor, store_load]; rfl
  | some old =>
    simp only [← load_xor, store_load]
    rw [xor _ _ old]
    rfl

end Rind.Argon2.Avx2
