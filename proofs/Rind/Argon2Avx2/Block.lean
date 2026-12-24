module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Avx2.Permutation
public import Rind.Argon2.Lines
@[expose] public section
open Aeneas Aeneas.Std Result rind.simd

namespace Rind.Argon2.Avx2
open rind.argon2.low.generic.argon2

def store (v : Vectors) : Argon2Block :=
  Std.Array.make 128#usize (List.ofFn fun i : Fin 128 =>
    ⟨lane64x4 (v ⟨i.val / 4, by omega⟩) (i.val % 4)⟩) (by rw [List.length_ofFn]; rfl)

def readRows (v : Vectors) (i : Fin 4) : Registers :=
  let atRow (j : Fin 8) := v ⟨8 * i.val + j.val, by omega⟩
  (atRow 0, atRow 4, atRow 1, atRow 5, atRow 2, atRow 6, atRow 3, atRow 7)

def readColumns (v : Vectors) (i : Fin 4) : Registers :=
  let atColumn (j : Fin 8) := v ⟨i.val + 4 * j.val, by omega⟩
  (atColumn 0, atColumn 1, atColumn 2, atColumn 3, atColumn 4, atColumn 5, atColumn 6, atColumn 7)

open rind.argon2 rind.argon2.low.generic.argon2

theorem unpack (b : Argon2Block) (i : Fin 32) (j : Nat) (hj : j < 4) :
    lane64x4 (load b i) j = b.val[4 * i.val + j]!.bv := by
  simp only [load, lane_pack _ _ _ _ hj]
  interval_cases j <;> rfl

theorem store_load (b : Argon2Block) : store (load b) = b := by
  apply Std.Array.ext
  rw [store, Array.make_val]
  apply List.ext_getElem (by simp)
  intro i hi hi'
  rw [List.getElem_ofFn, unpack _ _ _ (by omega), ← getElem!_pos b.val i hi']
  simp only [show 4 * (i / 4) + i % 4 = i by omega]

theorem load_xor (x y : Argon2Block) (i : Fin 32) :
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

theorem allRows (b : Argon2Block) (i : Fin 4) :
    runRows (readRows (load b) i) =
      readRows (load ((List.range 8).foldl rowStep b)) i := by
  rw [readRows_load, runRows_spec, readRows_load, rows_permute _ _ (by omega),
    rows_permute _ _ (by omega)]

theorem allColumns (b : Argon2Block) (i : Fin 4) :
    runColumns (readColumns (load b) i) =
      readColumns (load ((List.range 8).foldl columnStep b)) i := by
  rw [readColumns_load, runColumns_spec, readColumns_load, columns_permute _ _ (by omega),
    columns_permute _ _ (by omega)]

end Rind.Argon2.Avx2

namespace Rind.Argon2.Avx2
open rind.argon2 rind.argon2.low.generic.argon2

/-- The paired rows and columns use different orders in the eight YMM registers. -/
def inOrder (v : Registers) : Registers :=
  let (a, e, b, f, c, g, d, h) := v
  (a, b, c, d, e, f, g, h)

theorem rowOrder_inOrder (v : Registers) : rowOrder (inOrder v) = v := rfl

theorem inOrder_rowOrder (v : Registers) : inOrder (rowOrder v) = v := rfl

/-- The actual row instruction block returns exactly the two corresponding
permuted rows of the RFC block. The other registers and flags are arbitrary. -/
theorem row_block (s : Rind.X86_64.State) (b : Argon2Block) (i : Fin 4)
    (h24 : s.vg.ymm .xmm10 = mask24) (h16 : s.vg.ymm .xmm11 = mask16)
    (h : readRegs s.vg = inOrder (readRows (load b) i)) :
    ∃ t, VG.Exec Rind.X86_64.isa
      (.block (Rind.X86_64.Argon2Avx2.rows.map Rind.X86_64.Argon2Avx2.v)) s [] t ∧
      readRegs t.vg = inOrder (readRows (load ((List.range 8).foldl rowStep b)) i) := by
  refine ⟨_, .block (run_exec _ _), ?_⟩
  have he := rows_spec s.vg h24 h16
  rw [h, rowOrder_inOrder, allRows] at he
  exact congrArg inOrder he

/-- The column instruction block runs the interleaved column permutation. -/
theorem column_block (s : Rind.X86_64.State) (b : Argon2Block) (i : Fin 4)
    (h24 : s.vg.ymm .xmm10 = mask24) (h16 : s.vg.ymm .xmm11 = mask16)
    (h : readRegs s.vg = readColumns (load b) i) :
    ∃ t, VG.Exec Rind.X86_64.isa
      (.block (Rind.X86_64.Argon2Avx2.columns.map Rind.X86_64.Argon2Avx2.v)) s [] t ∧
      readRegs t.vg = readColumns (load ((List.range 8).foldl columnStep b)) i := by
  refine ⟨_, .block (run_exec _ _), ?_⟩
  have he := columns_spec s.vg h24 h16
  rw [h, allColumns] at he
  exact he

/-- Both output modes fold the feed-forward word into the permuted block. -/
theorem final_xor (x y : Argon2Block) (out : Option Argon2Block) (i : Fin 32) :
    load (permuteBlock (low.argon2Xor x y)) i ^^^
      (match out with
       | none => load (low.argon2Xor x y) i
       | some old => load (low.argon2Xor x y) i ^^^ load old i) =
      load (match out with
       | none => blockG x y
       | some old => low.argon2Xor old (blockG x y)) i := by
  cases out <;> simp only [blockG, load_xor]; ac_rfl

end Rind.Argon2.Avx2
