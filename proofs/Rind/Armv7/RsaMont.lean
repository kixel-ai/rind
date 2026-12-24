module
public import Rind.Armv7.Bignum
public import Rind.Armv7.Curve25519
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.spec.rsa rind.armv7.rsa

/-! The contract the public exponentiation uses, proved by
`Rind.Armv7.Mont` at every width a key can have. -/

namespace rind.armv7

/-- What a Montgomery product of `x` and `y` modulo `m` returns: a value
below `m`, as wide, that times `2^(64k)` is `x·y` modulo `m`. -/
def MontResult (x y m r : List U64) : Prop :=
  r.length = m.length ∧ wordsNat r < wordsNat m ∧
    wordsNat r * 2 ^ (64 * m.length) % wordsNat m = wordsNat x * wordsNat y % wordsNat m

/-- What a Montgomery product takes: `x` and `y` below the odd `m`, all as
wide, of at least two words and fewer than `2^32`, which RSA's key sizes
keep, and `n0`, which is `-m⁻¹ mod 2^64`. -/
def MontArgs (x y m : List U64) (n0 : U64) : Prop :=
  x.length = m.length ∧ y.length = m.length ∧ 2 ≤ m.length ∧ m.length < 2 ^ 32 ∧
    wordsNat m % 2 = 1 ∧ (wordsNat m * n0.val + 1) % 2 ^ 64 = 0 ∧
    wordsNat x < wordsNat m ∧ wordsNat y < wordsNat m

/-- rind's Montgomery multiplication and squaring at width `k` return their
results. -/
def MontProducts (k : Nat) : Prop :=
  (∀ z x y m : Slice U64, ∀ n0 : U64, m.length = k → z.length = k → MontArgs x.val y.val m.val n0 →
    low.arm.mont.mont_mul z x y m n0 ⦃ r => MontResult x.val y.val m.val r.val ⦄) ∧
  (∀ z x m : Slice U64, ∀ n0 : U64, m.length = k → z.length = k → MontArgs x.val x.val m.val n0 →
    low.arm.mont.mont_sqr z x m n0 ⦃ r => MontResult x.val x.val m.val r.val ⦄)

/-- `Precompute::check` never gives a token here: pyca/verified-garbage's
routine needs x86_64 or aarch64. -/
theorem precompute_check_spec (_ : Runs) (bits : Usize) :
    low.generic.rsa_vg.Precompute.check bits ⦃ _ => True ⦄ := by
  simp [low.generic.rsa_vg.Precompute.check]

end rind.armv7
