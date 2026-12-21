module
public import Rind.Nist
import Rind.RsaLemmas
@[expose] public section

/-! Mixed addition for equal and opposite points. The unequal-point
theorem takes arbitrary reduced coordinates, even off the curve. Change
the affine y so the points are unequal but their x coordinates still agree.
The specified sum is then infinity. A machine proof that the output z does
not depend on this y transfers the result back to the original inputs. -/

open Aeneas Aeneas.Std
namespace rind.spec.nist

theorem different_y {m : Usize} {p inv n : Nat} (hm : m.val = 2*n) (hn : 0 < n)
    (hi : 0 < inv) (hlt : inv < p) (a : Std.Array U64 m) {P Q : Point}
    (hQ : some (inv * wordsNat (a.val.take n) % p, inv * wordsNat ((a.val.drop n).take n) % p) = Q)
    (he : P = Q ∨ P = neg p Q) :
    ∃ (b : Std.Array U64 m) (R : Point), b.val.take n = a.val.take n ∧
      wordsNat ((b.val.drop n).take n) < p ∧
      some (inv * wordsNat (b.val.take n) % p, inv * wordsNat ((b.val.drop n).take n) % p) = R ∧
      P ≠ R ∧ add p P R = none := by
  subst Q
  obtain ⟨y, rfl⟩ : ∃ y, P = some (inv * wordsNat (a.val.take n) % p, y) := by
    rcases he with rfl | rfl <;> exact ⟨_, rfl⟩
  let w : U64 := if y = 0 then 1#u64 else 0#u64
  have hw : w.val < p ∧ y ≠ inv * w.val % p := by
    by_cases hy : y = 0
    · simp [w, hy, Nat.mod_eq_of_lt hlt]; omega
    · simp [w, hy]; omega
  let ys := w :: List.replicate (n-1) 0#u64
  have hy : ys.length = n := by simp [ys]; omega
  have hx : (a.val.take n).length = n := by rw [List.length_take, a.property, hm]; omega
  let b : Std.Array U64 m := .from (a.val.take n ++ ys) (by rw [List.length_append, hx, hy, hm]; omega)
  have bx : b.val.take n = a.val.take n := by
    simp only [b, Array.from_val, List.take_append_of_le_length (le_of_eq hx.symm), List.take_take, min_self]
  have by' : wordsNat ((b.val.drop n).take n) = w.val := by
    simp only [b, Array.from_val, List.drop_append_of_le_length (le_of_eq hx.symm), List.drop_take,
      Nat.sub_self, List.take_zero, List.nil_append, List.take_of_length_le (le_of_eq hy)]
    simp [ys, rsa.wordsNat_cons, rsa.wordsNat_replicate_zero]
  refine ⟨b, _, bx, by rw [by']; exact hw.1, rfl, ?_, ?_⟩
  · simp [bx, by', hw.2]
  · simp [bx, by', add, hw.2]

theorem infinity_z {p radix inv x y z : Nat} (hr : radix * inv % p = 1) (hz : z < p)
    (h : ofJacobian p x y (inv * z % p) = none) : z = 0 := by
  have h0 : inv * z % p = 0 := by
    unfold ofJacobian at h
    split at h <;> first | assumption | contradiction
  calc
    z = (radix * inv % p) * z % p := by rw [hr, one_mul, Nat.mod_eq_of_lt hz]
    _ = radix * (inv * z % p) % p := by rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod_mod]
    _ = 0 := by rw [h0, mul_zero, Nat.zero_mod]

end rind.spec.nist
