module
public import Rind.Aarch64.S2nBignum
public import Rind.Aarch64.Rsa.Funs
public import Rind.Aarch64.Generated.S2nRsa
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.aarch64.rsa

/-!
# s2n-bignum's RSA contracts on aarch64

The routine reads its input at the length its Rust wrapper asserts, so the
theorem assumes it, and its `&mut` result keeps its length, as Rust's do.
-/

namespace rind.aarch64

/-- `BIGNUM_NEGMODINV_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/bignum_negmodinv.ml#L103 -/
@[step]
theorem bignum_negmodinv_unchecked_spec (z x : Slice U64) (hx : x.length = z.length) :
    low.aarch64.bignum_negmodinv.bignum_negmodinv_unchecked z x ⦃ r =>
      r.length = z.length ∧
        (wordsNat x.val % 2 = 1 →
          (wordsNat x.val * wordsNat r.val + 1) % 2 ^ (64 * z.length) = 0) ⦄ :=
  bignum_negmodinv_unchecked_spec_generated z x hx

/-- `bignum_negmodinv_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_negmodinv_spec (z x : Slice U64) (hx : x.length = z.length) :
    low.aarch64.bignum_negmodinv.bignum_negmodinv z x ⦃ r =>
      r.length = z.length ∧
        (wordsNat x.val % 2 = 1 →
          (wordsNat x.val * wordsNat r.val + 1) % 2 ^ (64 * z.length) = 0) ⦄ := by
  unfold low.aarch64.bignum_negmodinv.bignum_negmodinv
  step*

end rind.aarch64
