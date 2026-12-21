module
public import Rind.X86_64.RsazSqrSym
public import Rind.X86_64.RsazSqrBlocks
@[expose] public section

/-!
# The square's columns, pass by pass

What the generated pass lemmas (`admin/gen-rsaz-sqr`) share: a pass's
contribution as a polynomial in the limbs, which `ring` matches against
the columns the machine adds, and the tactics that discharge each lane's
`E` side conditions.
-/

open rind.x86_64.rsaz Finset

namespace rind.x86_64.rsaz_sqr

variable (w : Nat → BitVec 64) (hw : ∀ k < 36, (w (8 * k)).toNat ≤ 671088640)
include hw

/-- Pass `i`'s contribution, each broadcast's products grouped by the block they read. -/
theorem pass_digits (i : Nat) (hi : i < 4) : ∀ n ≤ 9, pass w i n =
    ∑ m ∈ range n, ((∑ b ∈ range m, 2 * digit w b i * block w m) + digit w m i * block w m)
  | 0, _ => by simp [pass]
  | n + 1, hn => by
    have h1 : ∑ b ∈ range n, row w i b n true = ∑ b ∈ range n, 2 * digit w b i * block w n :=
      sum_congr rfl fun b hb => by
        rw [row_nat w hw i b n true hi (by have := mem_range.mp hb; omega) (by omega)]
        simp
    rw [pass, pass_digits i hi n (by omega), sum_range_succ, h1,
      row_nat w hw i n n false hi (by omega) (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    ring

omit hw in
theorem dw_nat (aw dw : Nat → BitVec 64) (c : Nat) (h : dw c = aw (32 + c) + aw (32 + c))
    (b : (aw (32 + c)).toNat ≤ 536870975) : (dw c).toNat = 2 * (aw (32 + c)).toNat := by
  rw [h, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  ring

set_option hygiene false in
/-- A lane's leaves within their bounds: limbs, the pass's limbs, doubled limbs and earlier lanes. -/
macro "sq_ok" : tactic =>
  `(tactic| ((simp only [E.ok]) <;> (repeat' apply And.intro) <;>
    first | assumption | (apply bA <;> decide) | (apply bp <;> decide) | (apply bd <;> decide) | decide))

end rind.x86_64.rsaz_sqr
