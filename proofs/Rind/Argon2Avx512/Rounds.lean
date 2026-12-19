module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Rind.Argon2Avx512.Shuffles
@[expose] public section
open Aeneas Aeneas.Std Result
open rind.argon2avx512.low.x86_64.argon2_avx512_impl

namespace Rind.Argon2.Avx512
local notation "V" => BitVec 512

abbrev Vectors := Std.Array V 16#usize
abbrev Registers := V × V × V × V × V × V × V × V

def rows (x y z w : State) : Registers :=
  let half := fun (s : State) (j : Nat) =>
    pack s.val[j]! s.val[j + 1]! s.val[j + 2]! s.val[j + 3]!
      s.val[j + 4]! s.val[j + 5]! s.val[j + 6]! s.val[j + 7]!
  (half x 0, half x 8, half y 0, half y 8, half z 0, half z 8, half w 0, half w 8)

def columns (x y z w : State) : Registers :=
  let pairs := fun (j : Nat) =>
    pack x.val[j]! x.val[j + 1]! y.val[j]! y.val[j + 1]!
      z.val[j]! z.val[j + 1]! w.val[j]! w.val[j + 1]!
  (pairs 0, pairs 2, pairs 4, pairs 6, pairs 8, pairs 10, pairs 12, pairs 14)

def consecutive (x y : Registers) : Vectors :=
  let (a, b, c, d, e, f, g, h) := x
  let (i, j, k, l, m, n, o, p) := y
  Std.Array.make 16#usize [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p]

def alternating (x y : Registers) : Vectors :=
  let (a, b, c, d, e, f, g, h) := x
  let (i, j, k, l, m, n, o, p) := y
  Std.Array.make 16#usize [a, i, b, j, c, k, d, l, e, m, f, n, g, o, h, p]

private def runRows (v : Registers) : Result Registers := do
  let (a, c, b, d, e, g, f, h) := v
  let (a, b) ← swap_halves a b
  let (c, d) ← swap_halves c d
  let (e, f) ← swap_halves e f
  let (g, h) ← swap_halves g h
  let (a, b, c, d, e, f, g, h) ← blake2_round a b c d e f g h
  let (a, b) ← swap_halves a b
  let (c, d) ← swap_halves c d
  let (e, f) ← swap_halves e f
  let (g, h) ← swap_halves g h
  ok (a, c, b, d, e, g, f, h)

private def runColumns (v : Registers) : Result Registers := do
  let (a, e, b, f, c, g, d, h) := v
  let (a, e) ← swap_quarters a e
  let (b, f) ← swap_quarters b f
  let (c, g) ← swap_quarters c g
  let (d, h) ← swap_quarters d h
  let (a, b, c, d, e, f, g, h) ← blake2_round a b c d e f g h
  let (a, e) ← unswap_quarters a e
  let (b, f) ← unswap_quarters b f
  let (c, g) ← unswap_quarters c g
  let (d, h) ← unswap_quarters d h
  ok (a, e, b, f, c, g, d, h)

private theorem rows_spec (x y z w : State) :
    runRows (rows x y z w) = ok (rows (permute x) (permute y) (permute z) (permute w)) := by
  have h := round_spec x y z w
  simp only [group, Nat.reduceAdd] at h
  simp only [runRows, rows, halves, Nat.reduceAdd, bind_ok, Aeneas.Std.uncurry, h]

private theorem columns_spec (x y z w : State) :
    runColumns (columns x y z w) = ok (columns (permute x) (permute y) (permute z) (permute w)) := by
  have h := round_spec x y z w
  simp only [group, Nat.reduceAdd] at h
  simp only [runColumns, columns, quarters, Nat.reduceAdd, bind_ok, Aeneas.Std.uncurry, h]

private theorem checked {m : Result Usize} {n : Nat} (hn : n ≤ UScalar.cMax .Usize)
    (h : m ⦃ r => r.val = n ⦄) : m = ok (UScalar.ofNat n hn) := by
  cases m with
  | ret x => exact congrArg ok (UScalar.eq_of_val_eq ((WP.spec_ok x).mp h))
  | vis e k => simp [WP.spec_vis] at h
  | div => simp [WP.spec_div] at h

private theorem plus (i j : Usize) (h : i.val + j.val ≤ UScalar.cMax .Usize) :
    i + j = ok (UScalar.ofNat (i.val + j.val) h) :=
  checked h (UScalar.add_spec (by rw [UScalar.max]; have := UScalar.bound_suffices _ _ h; omega))

private theorem times (i j : Usize) (h : i.val * j.val ≤ UScalar.cMax .Usize) :
    i * j = ok (UScalar.ofNat (i.val * j.val) h) :=
  checked h (UScalar.mul_spec (by rw [UScalar.max]; have := UScalar.bound_suffices _ _ h; omega))

private theorem read (v : Vectors) (i : Usize) (hi : i.val < 16) :
    v.index_usize i = ok v.val[i.val]! := by
  have h : i.val < v.val.length := by simpa using hi
  rw [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem h,
    ← getElem!_pos v.val]

private theorem write (v : Vectors) (i : Usize) (x : V) (hi : i.val < 16) :
    v.update i x = ok (v.set i x) := by
  have h : i.val < v.val.length := by simpa using hi
  rw [Array.update, Array.getElem?_Usize_eq, List.getElem?_eq_getElem h]
  rfl

private theorem uncurry_proj {α β γ : Type} (f : α → β → γ) :
    Aeneas.Std.uncurry f = fun p => f p.1 p.2 := by
  funext p
  cases p
  rfl

private theorem index_val (n : Nat) (h : n ≤ UScalar.cMax .Usize) :
    (UScalar.ofNat n h : Usize).val = n := rfl

-- Check arithmetic and bounds before reducing the reads and writes.
private theorem accessRows (x y : Registers) :
    round1 (consecutive x y) 0#usize = (do let v ← runRows x; ok (consecutive v y)) ∧
    round1 (consecutive x y) 1#usize = (do let v ← runRows y; ok (consecutive x v)) := by
  constructor
  all_goals
    simp (disch := decide) only [round1, times, plus, read, write, bind_ok, runRows,
      Aeneas.Std.bind_assoc, uncurry_proj, consecutive, Array.make_val]
    repeat' (apply congrArg (Aeneas.Std.bind _); funext u)
    apply congrArg ok
    apply Std.Array.ext
    simp only [Array.set_val_eq, Array.make_val, index_val, Nat.reduceMul, Nat.reduceAdd,
      List.set_cons_succ, List.set_cons_zero]

private theorem accessColumns (x y : Registers) :
    round2 (alternating x y) 0#usize = (do let v ← runColumns x; ok (alternating v y)) ∧
    round2 (alternating x y) 1#usize = (do let v ← runColumns y; ok (alternating x v)) := by
  constructor
  all_goals
    simp (disch := decide) only [round2, plus, read, write, bind_ok, runColumns,
      Aeneas.Std.bind_assoc, uncurry_proj, alternating, Array.make_val]
    repeat' (apply congrArg (Aeneas.Std.bind _); funext u)
    apply congrArg ok
    apply Std.Array.ext
    simp only [Array.set_val_eq, Array.make_val, index_val, Nat.reduceAdd,
      List.set_cons_succ, List.set_cons_zero]

theorem row_rounds (a b c d e f g h : State) :
    (do
      let v ← round1 (consecutive (rows a b c d) (rows e f g h)) 0#usize
      round1 v 1#usize) =
      ok (consecutive (rows (permute a) (permute b) (permute c) (permute d))
        (rows (permute e) (permute f) (permute g) (permute h))) := by
  simp only [accessRows, rows_spec, bind_ok]

theorem column_rounds (a b c d e f g h : State) :
    (do
      let v ← round2 (alternating (columns a b c d) (columns e f g h)) 0#usize
      round2 v 1#usize) =
      ok (alternating (columns (permute a) (permute b) (permute c) (permute d))
        (columns (permute e) (permute f) (permute g) (permute h))) := by
  simp only [accessColumns, columns_spec, bind_ok]

end Rind.Argon2.Avx512
