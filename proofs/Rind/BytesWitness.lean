module
public import Rind.Bytes
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! # Bytes that encode a number, for hypothesis witnesses -/

namespace rind

theorem leNat_leBytesOf : ∀ k n : Nat, leNat (leBytesOf k n) = n % 256 ^ k
  | 0, n => by simp [leBytesOf, leNat, Nat.mod_one]
  | k + 1, n => by
    rw [leBytesOf_succ]
    simp only [leNat, List.map_cons, Nat.ofDigits_cons]
    rw [show Nat.ofDigits 256 ((leBytesOf k (n / 256)).map (·.val)) = leNat (leBytesOf k (n / 256)) from rfl,
      leNat_leBytesOf k, pow_succ', Nat.mod_mul]
    simp [UScalar.val]

/-- Every number below 2²⁵⁶ is some 32 bytes'. -/
theorem exists_bytes {n : Nat} (h : n < 2 ^ 256) : ∃ b : Std.Array U8 32#usize, leNat b.val = n :=
  ⟨Array.from (leBytesOf 32 n) (length_leBytesOf ..), by
    rw [Array.from_val, leNat_leBytesOf, Nat.mod_eq_of_lt (lt_of_lt_of_le h (by decide))]⟩

end rind
