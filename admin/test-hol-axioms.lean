import Rind.X86_64.S2nBignum
open Aeneas Aeneas.Std rind.spec

/-! `admin/prove lean` checks this file: a hand-written statement that says
more than its generated axiom does not follow from it. Without its bound on
the inputs' product, `bignum_montmul_p256_spec` would claim a Montgomery
product s2n-bignum's theorem does not give, and the proof the theorem uses
fails. -/

namespace rind.x86_64

example (z x y : Std.Array U64 4#usize) : True := by
  fail_if_success
    have : low.x86_64.bignum_montmul_p256.bignum_montmul_p256 z x y ⦃ r =>
        wordsNat r.val = p256RInv * wordsNat x.val * wordsNat y.val % p256 ⦄ := by
      simpa only [Nat.mul_assoc] using bignum_montmul_p256_spec_generated z x y
  trivial

end rind.x86_64
