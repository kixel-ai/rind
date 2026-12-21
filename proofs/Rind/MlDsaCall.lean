module
public import Rind.Abi
public import Rind.S2nMlDsa
@[expose] public section

namespace rind.spec.s2n.mldsa

/-- Only reads inside the two borrowed row arrays contribute to the sum.
The machine's total memory need not agree with Lean's out-of-bounds default. -/
theorem accSum_congr {n i : Nat} {a b x y : Nat → Int} (hi : i < 256)
    (ha : ∀ k < 256 * n, x k = a k) (hb : ∀ k < 256 * n, y k = b k) :
    accSum x y i n = accSum a b i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [accSum, accSum, ih (fun k hk => ha k (by omega)) (fun k hk => hb k (by omega)),
      ha _ (by omega), hb _ (by omega)]

end rind.spec.s2n.mldsa
