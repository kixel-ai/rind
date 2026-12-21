module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Ssse3.Round
public import Rind.Argon2.Lines
@[expose] public section
open Aeneas Aeneas.Std Result
namespace Rind.Argon2.Ssse3
open rind.argon2 rind.argon2.low.generic.argon2

def store (v : Vectors) : Argon2Block :=
  Array.make 128#usize (List.ofFn fun i : Fin 128 =>
    ⟨VG.X86_64.qword (v ⟨i.val / 2, by omega⟩) (i.val % 2)⟩) (by rw [List.length_ofFn]; rfl)

theorem store_load (b : Argon2Block) : store (load b) = b := by
  apply Std.Array.ext
  rw [store, Array.make_val]
  apply List.ext_getElem (by simp)
  intro i hi hi'
  rw [List.getElem_ofFn, ← getElem!_pos b.val i hi']
  have pair (x y : U64) : VG.X86_64.qword (pack x y) 0 = x.bv ∧
      VG.X86_64.qword (pack x y) 1 = y.bv := by unfold pack VG.X86_64.qword; bv_decide
  by_cases h : i % 2 = 0
  · simp only [load, h, pair, show 2 * (i / 2) = i by omega]
  · simp only [load, show i % 2 = 1 by omega, pair, show 2 * (i / 2) + 1 = i by omega]

theorem load_xor (x y : Argon2Block) (i : Fin 64) :
    load (low.argon2Xor x y) i = load x i ^^^ load y i := by
  have word (j : Nat) (hj : j < 128) :
      (low.argon2Xor x y).val[j]! = x.val[j]! ^^^ y.val[j]! := by
    rw [low.argon2Xor, Array.make_val, getElem!_pos _ _ (by simp; omega),
      List.getElem_zipWith, ← getElem!_pos x.val, ← getElem!_pos y.val]
  have px (a b c d : U64) : pack (a ^^^ c) (b ^^^ d) = pack a b ^^^ pack c d := by
    change (b.bv ^^^ d.bv) ++ (a.bv ^^^ c.bv) = pack a b ^^^ pack c d
    unfold pack
    bv_decide
  simp (disch := omega) only [load, word, px]

end Rind.Argon2.Ssse3
