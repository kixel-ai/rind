module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Avx512.Permutation
public import Rind.Argon2.Lines
@[expose] public section
open Aeneas Aeneas.Std

namespace Rind.Argon2.Avx512
open rind.argon2 rind.argon2.low.generic.argon2

def store (v : Vectors) : Argon2Block :=
  Std.Array.make 128#usize (List.ofFn fun i : Fin 128 =>
    ⟨word (v ⟨i.val / 8, by omega⟩) (i.val % 8)⟩) (by rw [List.length_ofFn]; rfl)

/-- The row pass holds eight successive vectors: four whole rows. -/
def readRows (v : Vectors) (i : Fin 2) : Registers :=
  let atRow (j : Fin 8) := v ⟨8 * i.val + j.val, by omega⟩
  (atRow 0, atRow 1, atRow 2, atRow 3, atRow 4, atRow 5, atRow 6, atRow 7)

/-- The column pass holds the same half of each of the eight rows. -/
def readColumns (v : Vectors) (i : Fin 2) : Registers :=
  let atColumn (j : Fin 8) := v ⟨i.val + 2 * j.val, by omega⟩
  (atColumn 0, atColumn 1, atColumn 2, atColumn 3, atColumn 4, atColumn 5, atColumn 6, atColumn 7)

theorem unpack (b : Argon2Block) (i : Fin 16) (j : Nat) (hj : j < 8) :
    word (load b i) j = b.val[8 * i.val + j]!.bv := by
  simp only [load, word_pack _ _ _ _ _ _ _ _ hj]
  interval_cases j <;> rfl

theorem store_load (b : Argon2Block) : store (load b) = b := by
  apply Std.Array.ext
  rw [store, Array.make_val]
  apply List.ext_getElem (by simp)
  intro i hi hi'
  rw [List.getElem_ofFn, unpack _ _ _ (by omega), ← getElem!_pos b.val i hi']
  simp only [show 8 * (i / 8) + i % 8 = i by omega]

theorem load_xor (x y : Argon2Block) (i : Fin 16) :
    load (low.argon2Xor x y) i = load x i ^^^ load y i := by
  apply words_ext
  intro j hj
  have h (a b : BitVec 512) : word (a ^^^ b) j = word a j ^^^ word b j := by
    simp only [word, BitVec.extractLsb'_xor]
  rw [h, unpack _ _ _ hj, unpack _ _ _ hj, unpack _ _ _ hj, low.argon2Xor, Array.make_val,
    getElem!_pos _ _ (by simp; omega), List.getElem_zipWith, ← getElem!_pos x.val,
    ← getElem!_pos y.val]
  rfl

private theorem readRows_load (b : Argon2Block) (i : Fin 2) :
    readRows (load b) i = rows (row b (4 * i.val)) (row b (4 * i.val + 1))
      (row b (4 * i.val + 2)) (row b (4 * i.val + 3)) := by
  simp (disch := decide) only [readRows, rows, load, row_word]
  fin_cases i <;> rfl

private theorem readColumns_load (b : Argon2Block) (i : Fin 2) :
    readColumns (load b) i = columns (column b (4 * i.val)) (column b (4 * i.val + 1))
      (column b (4 * i.val + 2)) (column b (4 * i.val + 3)) := by
  simp (disch := decide) only [readColumns, columns, load, column_word]
  fin_cases i <;> rfl

theorem allRows (b : Argon2Block) (i : Fin 2) :
    runRows (readRows (load b) i) =
      readRows (load ((List.range 8).foldl rowStep b)) i := by
  rw [readRows_load, runRows_spec, readRows_load, rows_permute _ _ (by omega),
    rows_permute _ _ (by omega), rows_permute _ _ (by omega), rows_permute _ _ (by omega)]

theorem allColumns (b : Argon2Block) (i : Fin 2) :
    runColumns (readColumns (load b) i) =
      readColumns (load ((List.range 8).foldl columnStep b)) i := by
  rw [readColumns_load, runColumns_spec, readColumns_load, columns_permute _ _ (by omega),
    columns_permute _ _ (by omega), columns_permute _ _ (by omega), columns_permute _ _ (by omega)]

/-- The actual row instruction block returns exactly the four corresponding
permuted rows of the RFC block. The other registers and flags are arbitrary. -/
theorem row_block (s : Rind.X86_64.State) (b : Argon2Block) (i : Fin 2)
    (h : readRegs s.vg = readRows (load b) i) :
    ∃ t, VG.Exec Rind.X86_64.isa
      (.block (Rind.X86_64.Argon2Avx512.rows.map Rind.X86_64.Argon2Avx512.z)) s [] t ∧
      readRegs t.vg = readRows (load ((List.range 8).foldl rowStep b)) i := by
  refine ⟨_, .block (run_exec _ _), ?_⟩
  have he := rows_spec s.vg
  rw [h, allRows] at he
  exact he

/-- The column instruction block runs the interleaved column permutation. -/
theorem column_block (s : Rind.X86_64.State) (b : Argon2Block) (i : Fin 2)
    (h : readRegs s.vg = readColumns (load b) i) :
    ∃ t, VG.Exec Rind.X86_64.isa
      (.block (Rind.X86_64.Argon2Avx512.columns.map Rind.X86_64.Argon2Avx512.z)) s [] t ∧
      readRegs t.vg = readColumns (load ((List.range 8).foldl columnStep b)) i := by
  refine ⟨_, .block (run_exec _ _), ?_⟩
  have he := columns_spec s.vg
  rw [h, allColumns] at he
  exact he

/-- Both output modes fold the feed-forward word into the permuted block. -/
theorem final_xor (x y : Argon2Block) (out : Option Argon2Block) (i : Fin 16) :
    load (permuteBlock (low.argon2Xor x y)) i ^^^
      (match out with
       | none => load (low.argon2Xor x y) i
       | some old => load (low.argon2Xor x y) i ^^^ load old i) =
      load (match out with
       | none => blockG x y
       | some old => low.argon2Xor old (blockG x y)) i := by
  cases out <;> simp only [blockG, load_xor]; ac_rfl

end Rind.Argon2.Avx512
