module
-- SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result

namespace Rind.Argon2.Neon

theorem read {α : Type} [Inhabited α] {n : Usize} (v : Std.Array α n) (i : Usize)
    (hi : i.val < n.val) : v.index_usize i = ok v.val[i.val]! := by
  rw [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem (by simpa using hi),
    ← getElem!_pos v.val]

theorem write {α : Type} {n : Usize} (v : Std.Array α n) (i : Usize) (x : α)
    (hi : i.val < n.val) :
    v.update i x = ok (v.set i x) := by
  rw [Array.update, Array.getElem?_Usize_eq, List.getElem?_eq_getElem (by simpa using hi)]
  rfl

theorem index_val (n : Nat) (h : n ≤ UScalar.cMax .Usize) :
    (UScalar.ofNat n h : Usize).val = n := rfl

end Rind.Argon2.Neon
