module
public import Rind.X86_64.S2nBignum
public import Rind.X86_64.Rsa.Funs
public import Rind.X86_64.Generated.S2nRsa
public import Mathlib.Data.Nat.Size
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.rsa

/-!
# s2n-bignum's RSA contracts on x86_64
-/

namespace rind.x86_64

/-! ### RSA

Each routine reads its inputs at the lengths its Rust wrapper asserts, so a
theorem assumes them, and its `&mut` result keeps its length, as Rust's do. -/

/-- `BIGNUM_KMUL_16_32_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/bignum_kmul_16_32.ml#L1805 -/
@[step]
theorem bignum_kmul_16_32_unchecked_spec (z x y : Slice U64) (t : Std.Array U64 32#usize)
    (hz : z.length = 32) (hx : x.length = 16) (hy : y.length = 16) :
    low.x86_64.bignum_kmul_16_32.bignum_kmul_16_32_unchecked z x y t ⦃ r =>
      r.1.length = 32 ∧ wordsNat r.1.val = wordsNat x.val * wordsNat y.val ⦄ :=
  WP.spec_mono (bignum_kmul_16_32_unchecked_spec_generated z x y t hx hy hz) fun _ ⟨hl, h⟩ => ⟨hl.trans hz, h⟩

/-- `bignum_kmul_16_32_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_kmul_16_32_spec (z x y : Slice U64) (t : Std.Array U64 32#usize)
    (hz : z.length = 32) (hx : x.length = 16) (hy : y.length = 16) :
    low.x86_64.bignum_kmul_16_32.bignum_kmul_16_32 z x y t ⦃ r =>
      r.1.length = 32 ∧ wordsNat r.1.val = wordsNat x.val * wordsNat y.val ⦄ := by
  unfold low.x86_64.bignum_kmul_16_32.bignum_kmul_16_32
  step*

/-- `BIGNUM_KMUL_32_64_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/bignum_kmul_32_64.ml#L3145 -/
@[step]
theorem bignum_kmul_32_64_unchecked_spec (z x y : Slice U64) (t : Std.Array U64 96#usize)
    (hz : z.length = 64) (hx : x.length = 32) (hy : y.length = 32) :
    low.x86_64.bignum_kmul_32_64.bignum_kmul_32_64_unchecked z x y t ⦃ r =>
      r.1.length = 64 ∧ wordsNat r.1.val = wordsNat x.val * wordsNat y.val ⦄ :=
  WP.spec_mono (bignum_kmul_32_64_unchecked_spec_generated z x y t hx hy hz) fun _ ⟨hl, h⟩ => ⟨hl.trans hz, h⟩

/-- `bignum_kmul_32_64_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_kmul_32_64_spec (z x y : Slice U64) (t : Std.Array U64 96#usize)
    (hz : z.length = 64) (hx : x.length = 32) (hy : y.length = 32) :
    low.x86_64.bignum_kmul_32_64.bignum_kmul_32_64 z x y t ⦃ r =>
      r.1.length = 64 ∧ wordsNat r.1.val = wordsNat x.val * wordsNat y.val ⦄ := by
  unfold low.x86_64.bignum_kmul_32_64.bignum_kmul_32_64
  step*

/-- `BIGNUM_KSQR_16_32_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/bignum_ksqr_16_32.ml#L1203 -/
@[step]
theorem bignum_ksqr_16_32_unchecked_spec (z x : Slice U64) (t : Std.Array U64 24#usize)
    (hz : z.length = 32) (hx : x.length = 16) :
    low.x86_64.bignum_ksqr_16_32.bignum_ksqr_16_32_unchecked z x t ⦃ r =>
      r.1.length = 32 ∧ wordsNat r.1.val = wordsNat x.val ^ 2 ⦄ :=
  WP.spec_mono (bignum_ksqr_16_32_unchecked_spec_generated z x t hx hz) fun _ ⟨hl, h⟩ => ⟨hl.trans hz, h⟩

/-- `bignum_ksqr_16_32_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_ksqr_16_32_spec (z x : Slice U64) (t : Std.Array U64 24#usize)
    (hz : z.length = 32) (hx : x.length = 16) :
    low.x86_64.bignum_ksqr_16_32.bignum_ksqr_16_32 z x t ⦃ r =>
      r.1.length = 32 ∧ wordsNat r.1.val = wordsNat x.val ^ 2 ⦄ := by
  unfold low.x86_64.bignum_ksqr_16_32.bignum_ksqr_16_32
  step*

/-- `BIGNUM_KSQR_32_64_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/bignum_ksqr_32_64.ml#L2065 -/
@[step]
theorem bignum_ksqr_32_64_unchecked_spec (z x : Slice U64) (t : Std.Array U64 72#usize)
    (hz : z.length = 64) (hx : x.length = 32) :
    low.x86_64.bignum_ksqr_32_64.bignum_ksqr_32_64_unchecked z x t ⦃ r =>
      r.1.length = 64 ∧ wordsNat r.1.val = wordsNat x.val ^ 2 ⦄ :=
  WP.spec_mono (bignum_ksqr_32_64_unchecked_spec_generated z x t hx hz) fun _ ⟨hl, h⟩ => ⟨hl.trans hz, h⟩

/-- `bignum_ksqr_32_64_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_ksqr_32_64_spec (z x : Slice U64) (t : Std.Array U64 72#usize)
    (hz : z.length = 64) (hx : x.length = 32) :
    low.x86_64.bignum_ksqr_32_64.bignum_ksqr_32_64 z x t ⦃ r =>
      r.1.length = 64 ∧ wordsNat r.1.val = wordsNat x.val ^ 2 ⦄ := by
  unfold low.x86_64.bignum_ksqr_32_64.bignum_ksqr_32_64
  step*

/-- `BIGNUM_EMONTREDC_8N_SUBROUTINE_CORRECT`, for `m`'s length as `k`, which
returns the carry and leaves the quotient in `z`'s low half and the reduced
value in its high half,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/bignum_emontredc_8n.ml#L1937 -/
@[step]
theorem bignum_emontredc_8n_unchecked_spec (z m : Slice U64) (w : U64) (hz : z.length = 2 * m.length)
    (h8 : m.length % 8 = 0) :
    low.x86_64.bignum_emontredc_8n.bignum_emontredc_8n_unchecked z m w ⦃ r =>
      r.2.length = z.length ∧
        ((wordsNat m.val * w.val + 1) % 2 ^ 64 = 0 →
          wordsNat m.val * wordsNat (r.2.val.take m.length) + wordsNat z.val =
            2 ^ (64 * m.length) *
              (2 ^ (64 * m.length) * r.1.val + wordsNat (r.2.val.drop m.length))) ⦄ := by
  refine WP.spec_mono (bignum_emontredc_8n_unchecked_spec_generated z m w hz (by change m.length + m.length ≤ z.length; omega)
    (Nat.dvd_of_mod_eq_zero h8)) ?_
  intro r hr
  refine ⟨hr.1, fun hn => ?_⟩
  have ht : (r.2.val.drop m.val.length).length ≤ m.val.length := by
    rw [List.length_drop, hr.1, show z.val.length = 2 * m.val.length from hz]
    omega
  have he := hr.2 hn
  rw [List.take_of_length_le ht] at he
  exact he

/-- `bignum_emontredc_8n_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_emontredc_8n_spec (z m : Slice U64) (w : U64) (hz : z.length = 2 * m.length)
    (h8 : m.length % 8 = 0) :
    low.x86_64.bignum_emontredc_8n.bignum_emontredc_8n z m w ⦃ r =>
      r.2.length = z.length ∧
        ((wordsNat m.val * w.val + 1) % 2 ^ 64 = 0 →
          wordsNat m.val * wordsNat (r.2.val.take m.length) + wordsNat z.val =
            2 ^ (64 * m.length) *
              (2 ^ (64 * m.length) * r.1.val + wordsNat (r.2.val.drop m.length))) ⦄ := by
  unfold low.x86_64.bignum_emontredc_8n.bignum_emontredc_8n
  step*

/-- `BIGNUM_OPTSUB_SUBROUTINE_CORRECT`, whose borrow the wrapper drops,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/bignum_optsub.ml#L209 -/
@[step]
theorem bignum_optsub_unchecked_spec (z x y : Slice U64) (p : U64) (hx : x.length = z.length)
    (hy : y.length = z.length) :
    low.x86_64.bignum_optsub.bignum_optsub_unchecked z x y p ⦃ r =>
      r.length = z.length ∧
        wordsNat r.val =
          if p.val = 0 then wordsNat x.val
          else if wordsNat y.val ≤ wordsNat x.val then wordsNat x.val - wordsNat y.val
          else 2 ^ (64 * z.length) + wordsNat x.val - wordsNat y.val ⦄ := by
  apply WP.spec_mono (bignum_optsub_unchecked_spec_generated z x y p hx hy)
  intro r hr
  have hp : (p.bv = BitVec.ofNat 64 0) ↔ p.val = 0 := by
    rw [← UScalar.bv_toNat, BitVec.toNat_eq]
    simp
  simpa only [hp] using hr

/-- `bignum_optsub_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_optsub_spec (z x y : Slice U64) (p : U64) (hx : x.length = z.length)
    (hy : y.length = z.length) :
    low.x86_64.bignum_optsub.bignum_optsub z x y p ⦃ r =>
      r.length = z.length ∧
        wordsNat r.val =
          if p.val = 0 then wordsNat x.val
          else if wordsNat y.val ≤ wordsNat x.val then wordsNat x.val - wordsNat y.val
          else 2 ^ (64 * z.length) + wordsNat x.val - wordsNat y.val ⦄ := by
  unfold low.x86_64.bignum_optsub.bignum_optsub
  step*

/-- `BIGNUM_BITSIZE_SUBROUTINE_CORRECT`, for the slice's length as `k`, from `bignum_bitsize_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_bitsize_spec (x : Slice U64) :
    low.x86_64.bignum_bitsize.bignum_bitsize x ⦃ r => r.val = (wordsNat x.val).size % 2 ^ 64 ⦄ :=
  bignum_bitsize_spec_generated x

/-- `WORD_RECIP_SUBROUTINE_CORRECT`, whose `&2 pow 64 + &(val(C_RETURN s)) < &2 pow 128 / &(val a)`
and `&2 pow 128 / &(val a) <= &2 pow 64 + &(val(C_RETURN s)) + &1` are over the reals, so are these
products, for `a`'s top bit set, from `word_recip_spec_generated`, which `admin/hol-axioms`
generates from its statement. -/
@[step]
theorem word_recip_spec (a : U64) (ha : 2 ^ 63 ≤ a.val) :
    low.x86_64.word_recip.word_recip a ⦃ r =>
      (2 ^ 64 + r.val) * a.val < 2 ^ 128 ∧ 2 ^ 128 ≤ (2 ^ 64 + r.val + 1) * a.val ⦄ :=
  WP.spec_mono (word_recip_spec_generated a) fun r h => by
    have hlt := a.bv.isLt
    have hbit : a.bv.getLsbD 63 = true := by
      have : a.val = a.bv.toNat := rfl
      simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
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

/-- `BIGNUM_NEGMODINV_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/bignum_negmodinv.ml#L673 -/
@[step]
theorem bignum_negmodinv_unchecked_spec (z x : Slice U64) (hx : x.length = z.length) :
    low.x86_64.bignum_negmodinv.bignum_negmodinv_unchecked z x ⦃ r =>
      r.length = z.length ∧
        (wordsNat x.val % 2 = 1 →
          (wordsNat x.val * wordsNat r.val + 1) % 2 ^ (64 * z.length) = 0) ⦄ :=
  bignum_negmodinv_unchecked_spec_generated z x hx

/-- `bignum_negmodinv_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_negmodinv_spec (z x : Slice U64) (hx : x.length = z.length) :
    low.x86_64.bignum_negmodinv.bignum_negmodinv z x ⦃ r =>
      r.length = z.length ∧
        (wordsNat x.val % 2 = 1 →
          (wordsNat x.val * wordsNat r.val + 1) % 2 ^ (64 * z.length) = 0) ⦄ := by
  unfold low.x86_64.bignum_negmodinv.bignum_negmodinv
  step*

/-- `BIGNUM_MONTIFIER_SUBROUTINE_CORRECT`, for `z`'s length as `k`, with the
temporary buffer `t` of at least `k` words, which the wrapper asserts,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/bignum_montifier.ml#L3115 -/
@[step]
theorem bignum_montifier_unchecked_spec (z m t : Slice U64) (hm : m.length = z.length) (ht : z.length ≤ t.length) :
    low.x86_64.bignum_montifier.bignum_montifier_unchecked z m t ⦃ r =>
      r.1.length = z.length ∧
        (wordsNat m.val % 2 = 1 → wordsNat r.1.val = 2 ^ (128 * z.length) % wordsNat m.val) ⦄ := by
  have ht' : m.length ≤ t.length := hm.trans_le ht
  apply WP.spec_mono (bignum_montifier_unchecked_spec_generated z m t hm.symm ht')
  intro r hr
  rw [show m.val.length = z.length from hm] at hr
  exact ⟨hr.1, hr.2.2⟩

/-- `bignum_montifier_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_montifier_spec (z m t : Slice U64) (hm : m.length = z.length) (ht : z.length ≤ t.length) :
    low.x86_64.bignum_montifier.bignum_montifier z m t ⦃ r =>
      r.1.length = z.length ∧
        (wordsNat m.val % 2 = 1 → wordsNat r.1.val = 2 ^ (128 * z.length) % wordsNat m.val) ⦄ := by
  unfold low.x86_64.bignum_montifier.bignum_montifier
  step*

/-- `BIGNUM_MONTREDC_SUBROUTINE_CORRECT`, for `z`'s length as `k` and `x`'s as
`r`, whose `inverse_mod n (2^(64p))` is any `i` with `2^(64p)·i ≡ 1 (mod n)`,
and whose bound on `r` holds for any slice of `u64`, of under `2^60`
elements, which the theorem's caller establishes,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/bignum_montredc.ml#L1092 -/
@[step]
theorem bignum_montredc_unchecked_spec (z x m : Slice U64) (p : U64) (hm : m.length = z.length)
    (hp : p.val < 2 ^ 61) (hr : x.length < 2 ^ 61) :
    low.x86_64.bignum_montredc.bignum_montredc_unchecked z x m p ⦃ r =>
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
    low.x86_64.bignum_montredc.bignum_montredc z x m p ⦃ r =>
      r.length = z.length ∧
        (wordsNat m.val % 2 = 1 →
          wordsNat x.val % 2 ^ (64 * (z.length + p.val)) ≤ 2 ^ (64 * p.val) * wordsNat m.val →
          ∀ i, 2 ^ (64 * p.val) * i % wordsNat m.val = 1 % wordsNat m.val →
            wordsNat r.val = i * (wordsNat x.val % 2 ^ (64 * (z.length + p.val))) % wordsNat m.val) ⦄ := by
  unfold low.x86_64.bignum_montredc.bignum_montredc
  step*

/-- `BIGNUM_MUL_SUBROUTINE_CORRECT`, for the slices' lengths as `p`, `m`, and
`n`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/bignum_mul.ml#L477 -/
@[step]
theorem bignum_mul_unchecked_spec (z x y : Slice U64) (_hz : x.length + y.length ≤ z.length) :
    low.x86_64.bignum_mul.bignum_mul_unchecked z x y ⦃ r =>
      r.length = z.length ∧ wordsNat r.val = wordsNat x.val * wordsNat y.val % 2 ^ (64 * z.length) ⦄ :=
  bignum_mul_unchecked_spec_generated z x y

/-- `bignum_mul_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_mul_spec (z x y : Slice U64) (hz : x.length + y.length ≤ z.length) :
    low.x86_64.bignum_mul.bignum_mul z x y ⦃ r =>
      r.length = z.length ∧ wordsNat r.val = wordsNat x.val * wordsNat y.val % 2 ^ (64 * z.length) ⦄ := by
  unfold low.x86_64.bignum_mul.bignum_mul
  step*

/-- `BIGNUM_ADD_SUBROUTINE_CORRECT`, for the slices' lengths as `p`, `m`, and
`n`, which returns the carry, from `bignum_add_spec_generated`, which
`admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_add_spec (z x y : Slice U64) :
    low.x86_64.bignum_add.bignum_add z x y ⦃ r =>
      r.2.length = z.length ∧
        wordsNat r.2.val = (wordsNat x.val + wordsNat y.val) % 2 ^ (64 * z.length) ∧
        2 ^ (64 * z.length) * r.1.val + wordsNat r.2.val =
          wordsNat x.val % 2 ^ (64 * z.length) + wordsNat y.val % 2 ^ (64 * z.length) ⦄ :=
  bignum_add_spec_generated z x y

/-- `BIGNUM_DIGITSIZE_SUBROUTINE_CORRECT`, for the slice's length as `k`, from `bignum_digitsize_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_digitsize_spec (x : Slice U64) :
    low.x86_64.bignum_digitsize.bignum_digitsize x ⦃ r =>
      r.val = ((wordsNat x.val).size + 63) / 64 % 2 ^ 64 ⦄ :=
  bignum_digitsize_spec_generated x

/-- `BIGNUM_COPY_ROW_FROM_TABLE_SUBROUTINE_CORRECT`, whose bound on `width`
holds for `z`, a slice of `u64` as long, which the theorem's caller
establishes,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/bignum_copy_row_from_table.ml#L692 -/
@[step]
theorem bignum_copy_row_from_table_unchecked_spec (z table : Slice U64) (height width idx : U64)
    (hz : z.length = width.val) (ht : table.length = height.val * width.val)
    (hw : 8 * width.val < 2 ^ 64) (hidx : idx.val < height.val) :
    low.x86_64.bignum_copy_row_from_table.bignum_copy_row_from_table_unchecked z table height width idx ⦃ r =>
      r.length = z.length ∧
        wordsNat r.val = wordsNat ((table.val.drop (idx.val * width.val)).take width.val) ⦄ := by
  have hrow : idx.val * width.val + width.val ≤ table.length := by
    rw [ht, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hidx
  exact bignum_copy_row_from_table_unchecked_spec_generated z table height width idx ht hz hrow hw hidx

/-- `bignum_copy_row_from_table_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_copy_row_from_table_spec (z table : Slice U64) (height width idx : U64)
    (hz : z.length = width.val) (ht : table.length = height.val * width.val)
    (hw : 8 * width.val < 2 ^ 64) (hidx : idx.val < height.val) :
    low.x86_64.bignum_copy_row_from_table.bignum_copy_row_from_table z table height width idx ⦃ r =>
      r.length = z.length ∧
        wordsNat r.val = wordsNat ((table.val.drop (idx.val * width.val)).take width.val) ⦄ := by
  unfold low.x86_64.bignum_copy_row_from_table.bignum_copy_row_from_table
  step*
  have hb : (Slice.len table).val < 2 ^ 64 := by
    have := (Slice.len table).hBounds
    rcases System.Platform.numBits_eq with h | h <;> simp only [UScalarTy.numBits, h] at this <;> omega
  have hi3 : i3.val = table.length := by
    rw [i3_post, UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt hb, Slice.len_val]
  rw [Slice.len_val] at hb
  have ho : o = some i3 := by
    rcases o with _ | o <;> simp only at o_post
    · have := U64.max_eq
      omega
    · obtain ⟨-, ho, -⟩ := o_post
      congr 1
      apply UScalar.eq_of_val_eq
      omega
  subst ho
  simp only [core.option.Option.Insts.CoreCmpPartialEqOption.eq, liftFun2, bind_ok, massert]
  simp only [core.cmp.impls.PartialEqU64.eq, beq_self_eq_true, decide_true, ↓reduceIte, bind_ok]
  exact bignum_copy_row_from_table_unchecked_spec z table height width idx hz ht hw hidx

end rind.x86_64
