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

/-- s2n-bignum's constant-time table gather, with its checked slice contracts. -/
@[step]
theorem bignum_copy_row_from_table_unchecked_spec (z table : Slice U64) (height width index : U64)
    (hz : z.length = width.val) (ht : table.length = height.val * width.val)
    (hidx : index.val < height.val) :
    low.aarch64.bignum_copy_row_from_table.bignum_copy_row_from_table_unchecked z table height width index ⦃ r =>
      r.length = z.length ∧
        wordsNat r.val = wordsNat ((table.val.drop ((8 * (index.val * width.val)) / 8)).take width.val) ⦄ := by
  exact bignum_copy_row_from_table_unchecked_spec_generated z table height width index ht hz hidx

@[step]
theorem bignum_copy_row_from_table_8n_unchecked_spec (z table : Slice U64) (height width index : U64)
    (hz : z.length = width.val) (ht : table.length = height.val * width.val)
    (hw : width.val % 8 = 0) (hidx : index.val < height.val) :
    low.aarch64.bignum_copy_row_from_table_8n.bignum_copy_row_from_table_8n_unchecked z table height width index ⦃ r =>
      r.length = z.length ∧
        wordsNat r.val = wordsNat ((table.val.drop ((8 * (index.val * width.val)) / 8)).take width.val) ⦄ := by
  exact bignum_copy_row_from_table_8n_unchecked_spec_generated z table height width index ht hz hw hidx

@[step]
theorem bignum_copy_row_from_table_16_unchecked_spec (z table : Slice U64) (height index : U64)
    (hz : z.length = 16) (ht : table.length = height.val * 16)
    (hidx : index.val < height.val) :
    low.aarch64.bignum_copy_row_from_table_16.bignum_copy_row_from_table_16_unchecked z table height index ⦃ r =>
      r.length = z.length ∧
        wordsNat r.val = wordsNat ((table.val.drop ((8 * (index.val * 16)) / 8)).take 16) ⦄ := by
  exact bignum_copy_row_from_table_16_unchecked_spec_generated z table height index ht hz hidx

@[step]
theorem bignum_copy_row_from_table_32_unchecked_spec (z table : Slice U64) (height index : U64)
    (hz : z.length = 32) (ht : table.length = height.val * 32)
    (hidx : index.val < height.val) :
    low.aarch64.bignum_copy_row_from_table_32.bignum_copy_row_from_table_32_unchecked z table height index ⦃ r =>
      r.length = z.length ∧
        wordsNat r.val = wordsNat ((table.val.drop ((8 * (index.val * 32)) / 8)).take 32) ⦄ := by
  exact bignum_copy_row_from_table_32_unchecked_spec_generated z table height index ht hz hidx

end rind.aarch64
