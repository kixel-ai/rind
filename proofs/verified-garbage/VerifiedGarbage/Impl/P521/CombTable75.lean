module

public import VerifiedGarbage.Impl.P521.CombTable7

/-!
# P-521: the comb's constant tables for a scalar of 521 bits

The first 75 tables of `p521Comb7`, whose windows of 7 bits cover the 521 bits
of `n`, and `p521Comb75Start`, `[64 Σ_{j < 75} 2^(7j)]G`, the comb's starting
point (entry 74 of the partial sums that check `p521Comb7`: `Proof/P521/Comb7.lean`).
-/

@[expose] public section

namespace VG.Impl.P521

/-- `[m 2^(7j)]G` for `m = 1 … 64` (entry `m - 1` of table `j < 75`), affine. -/
def p521Comb75 : List (List (Nat × Nat)) := p521Comb7.take 75

/-- `[64 Σ_{j < 75} 2^(7j)]G`, affine. -/
def p521Comb75Start : Nat × Nat :=
  (6019611903621126549656776726738091840388981098582801717343139084805769788684894753913309328217382380060292492121133140603587195809197254237237978743748997847, 2792291447387330698364032566790730961431150921576162892165016431859868359356528621847636885926150101636318118990146871679046313976146459207324954882298634074)

end VG.Impl.P521
