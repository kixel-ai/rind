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

/-- `BIGNUM_OPTSUB_CORRECT`, whose borrow the wrapper drops. -/
@[step]
theorem bignum_optsub_unchecked_spec (z x y : Slice U64) (p : U64) (hx : x.length = z.length)
    (hy : y.length = z.length) :
    low.aarch64.bignum_optsub.bignum_optsub_unchecked z x y p ⦃ r =>
      r.length = z.length ∧
        wordsNat r.val =
          if p.val = 0 then wordsNat x.val
          else if wordsNat y.val ≤ wordsNat x.val then wordsNat x.val - wordsNat y.val
          else 2 ^ (64 * z.length) + wordsNat x.val - wordsNat y.val ⦄ := by
  apply WP.spec_mono (bignum_optsub_unchecked_spec_generated z x y p hx hy)
  intro r hr
  simpa only [Nat.zero_mod] using hr

/-- `bignum_optsub_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_optsub_spec (z x y : Slice U64) (p : U64) (hx : x.length = z.length)
    (hy : y.length = z.length) :
    low.aarch64.bignum_optsub.bignum_optsub z x y p ⦃ r =>
      r.length = z.length ∧
        wordsNat r.val =
          if p.val = 0 then wordsNat x.val
          else if wordsNat y.val ≤ wordsNat x.val then wordsNat x.val - wordsNat y.val
          else 2 ^ (64 * z.length) + wordsNat x.val - wordsNat y.val ⦄ := by
  unfold low.aarch64.bignum_optsub.bignum_optsub
  step*

/-- `WORD_RECIP_CORRECT`, whose `&2 pow 64 + &(val(C_RETURN s)) < &2 pow 128 / &(val a)`
and `&2 pow 128 / &(val a) <= &2 pow 64 + &(val(C_RETURN s)) + &1` are over the reals, so are these
products, for `a`'s top bit set, from `word_recip_spec_generated`, which `admin/hol-axioms`
generates from its statement. -/
@[step]
theorem word_recip_spec (a : U64) (ha : 2 ^ 63 ≤ a.val) :
    low.aarch64.word_recip.word_recip a ⦃ r =>
      (2 ^ 64 + r.val) * a.val < 2 ^ 128 ∧ 2 ^ 128 ≤ (2 ^ 64 + r.val + 1) * a.val ⦄ :=
  WP.spec_mono (word_recip_spec_generated a) fun r h => by
    have hbit : Nat.testBit a.val 63 = true := by
      have hlt := a.bv.isLt
      have : a.val = a.bv.toNat := rfl
      simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
      omega
    obtain ⟨h1, h2⟩ := h hbit
    have hpos : (0 : ℝ) < ((a.val : ℕ) : ℝ) := by exact_mod_cast (show 0 < a.val by omega)
    rw [lt_div_iff₀ hpos] at h1
    rw [div_le_iff₀ hpos] at h2
    constructor
    · have : (((2 ^ 64 + r.val) * a.val : ℕ) : ℝ) < ((2 ^ 128 : ℕ) : ℝ) := by push_cast at h1 ⊢; linarith
      exact_mod_cast this
    · have : ((2 ^ 128 : ℕ) : ℝ) ≤ (((2 ^ 64 + r.val + 1) * a.val : ℕ) : ℝ) := by push_cast at h2 ⊢; linarith
      exact_mod_cast this

/-- `BIGNUM_MONTIFIER_CORRECT`, for `z`'s length as `k`, with the
temporary buffer `t` of at least `k` words, which the wrapper asserts. -/
@[step]
theorem bignum_montifier_unchecked_spec (z m t : Slice U64) (hm : m.length = z.length) (ht : z.length ≤ t.length) :
    low.aarch64.bignum_montifier.bignum_montifier_unchecked z m t ⦃ r =>
      r.1.length = z.length ∧
        (wordsNat m.val % 2 = 1 → wordsNat r.1.val = 2 ^ (128 * z.length) % wordsNat m.val) ⦄ := by
  have ht' : m.length ≤ t.length := hm.trans_le ht
  apply WP.spec_mono (bignum_montifier_unchecked_spec_generated z m t hm.symm ht')
  intro r hr
  rw [hm] at hr
  exact ⟨hr.1, hr.2.2⟩

/-- `bignum_montifier_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_montifier_spec (z m t : Slice U64) (hm : m.length = z.length) (ht : z.length ≤ t.length) :
    low.aarch64.bignum_montifier.bignum_montifier z m t ⦃ r =>
      r.1.length = z.length ∧
        (wordsNat m.val % 2 = 1 → wordsNat r.1.val = 2 ^ (128 * z.length) % wordsNat m.val) ⦄ := by
  unfold low.aarch64.bignum_montifier.bignum_montifier
  step*

/-- `BIGNUM_MONTREDC_CORRECT`, for `z`'s length as `k` and `x`'s as
`r`, whose `inverse_mod n (2^(64p))` is any `i` with `2^(64p)·i ≡ 1 (mod n)`,
and whose bound on `r` holds for any slice of `u64`, of under `2^60`
elements, which the theorem's caller establishes. -/
@[step]
theorem bignum_montredc_unchecked_spec (z x m : Slice U64) (p : U64) (hm : m.length = z.length)
    (hp : p.val < 2 ^ 61) (hr : x.length < 2 ^ 61) :
    low.aarch64.bignum_montredc.bignum_montredc_unchecked z x m p ⦃ r =>
      r.length = z.length ∧
        (wordsNat m.val % 2 = 1 →
          wordsNat x.val % 2 ^ (64 * (z.length + p.val)) ≤ 2 ^ (64 * p.val) * wordsNat m.val →
          ∀ i, 2 ^ (64 * p.val) * i % wordsNat m.val = 1 % wordsNat m.val →
            wordsNat r.val = i * (wordsNat x.val % 2 ^ (64 * (z.length + p.val))) % wordsNat m.val) ⦄ := by
  refine WP.spec_mono (bignum_montredc_unchecked_spec_generated z x m p hm hp hr) ?_
  intro r h
  refine ⟨h.1, fun ho hs i hi => ?_⟩
  have hc : Nat.Coprime (2 ^ (64 * p.val)) (wordsNat m.val) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ho))
  rw [h.2 ⟨ho, hs⟩, holInverseMod_mul_mod (by omega) hc hi]

/-- `bignum_montredc_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_montredc_spec (z x m : Slice U64) (p : U64) (hm : m.length = z.length)
    (hp : p.val < 2 ^ 61) (hr : x.length < 2 ^ 61) :
    low.aarch64.bignum_montredc.bignum_montredc z x m p ⦃ r =>
      r.length = z.length ∧
        (wordsNat m.val % 2 = 1 →
          wordsNat x.val % 2 ^ (64 * (z.length + p.val)) ≤ 2 ^ (64 * p.val) * wordsNat m.val →
          ∀ i, 2 ^ (64 * p.val) * i % wordsNat m.val = 1 % wordsNat m.val →
            wordsNat r.val = i * (wordsNat x.val % 2 ^ (64 * (z.length + p.val))) % wordsNat m.val) ⦄ := by
  unfold low.aarch64.bignum_montredc.bignum_montredc
  step*

/-- `BIGNUM_MUL_CORRECT`, for the slices' lengths as `p`, `m`, and
`n`. -/
@[step]
theorem bignum_mul_unchecked_spec (z x y : Slice U64) (_hz : x.length + y.length ≤ z.length) :
    low.aarch64.bignum_mul.bignum_mul_unchecked z x y ⦃ r =>
      r.length = z.length ∧ wordsNat r.val = wordsNat x.val * wordsNat y.val % 2 ^ (64 * z.length) ⦄ :=
  bignum_mul_unchecked_spec_generated z x y

/-- `bignum_mul_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_mul_spec (z x y : Slice U64) (hz : x.length + y.length ≤ z.length) :
    low.aarch64.bignum_mul.bignum_mul z x y ⦃ r =>
      r.length = z.length ∧ wordsNat r.val = wordsNat x.val * wordsNat y.val % 2 ^ (64 * z.length) ⦄ := by
  unfold low.aarch64.bignum_mul.bignum_mul
  step*

/-- The bit length of the integer represented by the input words. -/
@[step]
theorem bignum_bitsize_spec (x : Slice U64) :
    low.aarch64.bignum_bitsize.bignum_bitsize x ⦃ r => r.val = (wordsNat x.val).size % 2 ^ 64 ⦄ :=
  bignum_bitsize_spec_generated x

/-- s2n-bignum's digit-size routine returns the number of significant words. -/
@[step]
theorem bignum_digitsize_spec (x : Slice U64) :
    low.aarch64.bignum_digitsize.bignum_digitsize x ⦃ r =>
      r.val = ((wordsNat x.val).size + 63) / 64 % 2 ^ 64 ⦄ :=
  bignum_digitsize_spec_generated x

/-- s2n-bignum's addition routine returns its carry and truncated sum. -/
@[step]
theorem bignum_add_spec (z x y : Slice U64) :
    low.aarch64.bignum_add.bignum_add z x y ⦃ r =>
      r.2.length = z.length ∧
        wordsNat r.2.val = (wordsNat x.val + wordsNat y.val) % 2 ^ (64 * z.length) ∧
        2 ^ (64 * z.length) * r.1.val + wordsNat r.2.val =
          wordsNat x.val % 2 ^ (64 * z.length) + wordsNat y.val % 2 ^ (64 * z.length) ⦄ :=
  bignum_add_spec_generated z x y

end rind.aarch64
