module
@[expose] public section

namespace rind.mont

/-- `∑ m < M, g m · 2^(64 m)`. -/
def gsum (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | M + 1 => gsum g M + g M * 2 ^ (64 * M)

/-- The number the words `f 0, …, f (n - 1)` make, least significant first. -/
abbrev val (f : Nat → BitVec 64) (n : Nat) : Nat := gsum (fun i => (f i).toNat) n

end rind.mont
