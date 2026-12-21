module
public import Rind.Lanes
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# A constant-time row select's result

rind's point selects copy one row of a table of `N`-word rows, counting
from 1, or zeros: x86_64's (`Rind.X86_64.PointSelect`) with s2n-bignum's or
the AVX2 row copy and aarch64's (`Rind.Aarch64.PointSelect`) with
s2n-bignum's or a NEON routine. `tableRow` states what each returns. The
two lemmas after it are vector and list facts other proofs share.
-/

namespace rind.select

open rind.simd

/-- Row `index` of a table of `N`-word rows, counting from 1, or `N` zero
words where there is none. -/
def tableRow (N : Nat) (table : List U64) (index : Nat) : List U64 :=
  if 1 ≤ index ∧ index ≤ table.length / N then (table.drop (N * (index - 1))).take N
  else List.replicate N 0#u64

theorem lane32_ofLanes32 (f : Nat → BitVec 32) {i : Nat} (hi : i < 4) :
    lane32 (ofLanes32 f) i = f i := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;>
    simp only [lane32, ofLanes32] <;>
    (repeat (rw [BitVec.extractLsb'_append_eq_of_le (by omega)])) <;>
    first | exact BitVec.extractLsb'_append_eq_right | exact BitVec.extractLsb'_eq_self

theorem mapM_ok {α β : Type} (f : α → β) : ∀ (l : List α), l.mapM (fun a => ok (f a)) = ok (l.map f)
  | [] => rfl
  | a :: l => by simp only [List.mapM_cons, mapM_ok f l, bind_tc_ok, pure_tc_eq, List.map_cons]

end rind.select
