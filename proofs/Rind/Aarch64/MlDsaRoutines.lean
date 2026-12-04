import Rind.Aarch64.Funs
import Rind.MlDsaRounding

/-!
# NEON ML-DSA decomposition, hint use, and multiply-accumulate

The rounding assembly takes canonical inputs. Each output has an exclusive mutable
reference, so it cannot overlap the code or either input. The two immutable
inputs to hint use may overlap. The wrapper passes a copy of the input
polynomial beside the destination. Aeneas gives both the same initial value.
`admin/prove bytes` checks each rounding block against its HOL Light object.
-/

open Aeneas Aeneas.Std Result VG.Spec.MlDsa rind.spec.mldsa

namespace rind.aarch64.MlDsaRoutines

/-- The array passed by reference to the assembly. -/
abbrev Coeffs := Std.Array I32 256#usize

/-- HOL Light's unsigned reading of the coefficient at index `i`. -/
def unsigned (x : Coeffs) (i : Fin 256) : Nat := (x.val[i.val]!).bv.toNat

/-- Every coefficient has its representative in `[0, q)`. -/
def Canonical (x : Coeffs) : Prop := ∀ i, unsigned x i < q

/-- The polynomial as read by FIPS 204, for a canonical input. -/
def coeff (x : Coeffs) (hx : Canonical x) (i : Fin 256) : Zq := ⟨unsigned x i, hx i⟩

/-- HOL Light reads the high array unsigned and the low array signed. -/
def parts (out : Coeffs × Coeffs) (i : Fin 256) : Nat × Int :=
  (unsigned out.1 i, (out.2.val[i.val]!).val)

/-- `MLDSA_DECOMPOSE_32_SUBROUTINE_CORRECT`.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/mldsa_decompose_32.ml#L525 -/
axiom decompose32_axiom (dst a : Coeffs) (ha : Canonical a) :
  low.aarch64.mldsa_decompose_32.mldsa_decompose_32 dst a
    ⦃ out => ∀ i, parts out i = holDecompose 523776 (unsigned a i) ⦄

/-- `MLDSA_DECOMPOSE_88_SUBROUTINE_CORRECT`.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/mldsa_decompose_88.ml#L525 -/
axiom decompose88_axiom (dst a : Coeffs) (ha : Canonical a) :
  low.aarch64.mldsa_decompose_88.mldsa_decompose_88 dst a
    ⦃ out => ∀ i, parts out i = holDecompose 190464 (unsigned a i) ⦄

/-- `MLDSA_USE_HINT_32_SUBROUTINE_CORRECT`.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/mldsa_poly_use_hint_32.ml#L850 -/
axiom useHint32_axiom (dst a h : Coeffs) (ha : Canonical a) (hh : ∀ i, unsigned h i ≤ 1) :
  low.aarch64.mldsa_poly_use_hint_32.mldsa_poly_use_hint_32 dst a h
    ⦃ out => ∀ i, (out.val[i.val]!).bv =
      BitVec.ofNat 32 (holUseHint32 (unsigned h i) (unsigned a i)) ⦄

/-- `MLDSA_USE_HINT_88_SUBROUTINE_CORRECT`.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/arm/proofs/mldsa_poly_use_hint_88.ml#L899 -/
axiom useHint88_axiom (dst a h : Coeffs) (ha : Canonical a) (hh : ∀ i, unsigned h i ≤ 1) :
  low.aarch64.mldsa_poly_use_hint_88.mldsa_poly_use_hint_88 dst a h
    ⦃ out => ∀ i, (out.val[i.val]!).bv =
      BitVec.ofNat 32 (holUseHint88 (unsigned h i) (unsigned a i)) ⦄

/-- Both mutable outputs of the ML-DSA-65/87 wrapper are Algorithm 36's parts. -/
theorem decompose32_spec (dst a : Coeffs) (ha : Canonical a) :
    low.aarch64.mldsa.mldsa_decompose_32 dst a ⦃ out => ∀ i,
      (((parts out i).1 : Int), (parts out i).2) = decompose 261888 (coeff a ha i) ⦄ := by
  apply WP.spec_mono (decompose32_axiom dst a ha)
  intro out hout i
  rw [hout i]
  exact decompose_eq (coeff a ha i) 261888

/-- Both mutable outputs of the ML-DSA-44 wrapper are Algorithm 36's parts. -/
theorem decompose88_spec (dst a : Coeffs) (ha : Canonical a) :
    low.aarch64.mldsa.mldsa_decompose_88 dst a ⦃ out => ∀ i,
      (((parts out i).1 : Int), (parts out i).2) = decompose 95232 (coeff a ha i) ⦄ := by
  apply WP.spec_mono (decompose88_axiom dst a ha)
  intro out hout i
  rw [hout i]
  exact decompose_eq (coeff a ha i) 95232

/-- The in-place ML-DSA-65/87 wrapper applies Algorithm 40 to each coefficient. -/
theorem useHint32_spec (a h : Coeffs) (ha : Canonical a) (b : Fin 256 → Bool)
    (hh : ∀ i, unsigned h i = (b i).toNat) :
    low.aarch64.mldsa.mldsa_poly_use_hint_32 a h ⦃ out => ∀ i : Fin 256,
      (out.val[i.val]!).bv = BitVec.ofInt 32 (useHint 261888 (b i) (coeff a ha i)) ⦄ := by
  apply WP.spec_mono (useHint32_axiom a a h ha (fun i => by rw [hh]; cases b i <;> decide))
  intro out hout i
  rw [hout i, hh i, ← useHint32_eq]
  rfl

/-- The in-place ML-DSA-44 wrapper applies Algorithm 40 to each coefficient. -/
theorem useHint88_spec (a h : Coeffs) (ha : Canonical a) (b : Fin 256 → Bool)
    (hh : ∀ i, unsigned h i = (b i).toNat) :
    low.aarch64.mldsa.mldsa_poly_use_hint_88 a h ⦃ out => ∀ i : Fin 256,
      (out.val[i.val]!).bv = BitVec.ofInt 32 (useHint 95232 (b i) (coeff a ha i)) ⦄ := by
  apply WP.spec_mono (useHint88_axiom a a h ha (fun i => by rw [hh]; cases b i <;> decide))
  intro out hout i
  rw [hout i, hh i, ← useHint88_eq]
  rfl

/-! ## Multiply-accumulate

Each wrapper borrows `L` polynomials for each input, which `MldsaPoly`'s
32-byte alignment lays out back to back without padding, so the assembly reads
the coefficients of row `k` as its words `256 * k` to `256 * k + 255`. The
`&mut` output cannot overlap either input or the code. The two inputs may
overlap each other, as two shared borrows may: s2n-bignum's theorems exclude
that, so the axioms restate rind's own, which drop that hypothesis and are
about the blocks as rind's build emits them. -/

open low.generic.mldsa_poly

/-- `L` polynomials, as the multiply-accumulate wrappers borrow them. -/
abbrev Rows (L : Usize) := Std.Array MldsaPoly L

/-- The `n`th 32-bit word of the rows, as HOL Light's `x n` and `y n` read it. -/
def word {L : Usize} (p : Rows L) (n : ℕ) : ℤ := ((p.val[n / 256]!).val[n % 256]!).val

/-- Every word of the rows lies in `[-bound, bound]`. -/
def Bounded {L : Usize} (p : Rows L) (bound : ℤ) : Prop := ∀ n < 256 * L.val, |word p n| ≤ bound

/-- `inverse_mod 8380417 4294967296`, the inverse of Montgomery's factor `2 ^ 32` mod `q`. -/
def montInv : ℤ := 8265825

/-- HOL Light's `mldsa_pointwise_acc_l4`, whose `rem` is the remainder in `[0, q)`,
as Lean's `%` on integers is.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/common/mlkem_mldsa.ml#L892 -/
def holAccL4 (f g : ℕ → ℤ) (i : ℕ) : ℤ :=
  ((f i * g i + f (i + 256) * g (i + 256) + f (i + 512) * g (i + 512) +
    f (i + 768) * g (i + 768)) * montInv) % 8380417

/-- HOL Light's `mldsa_pointwise_acc_l5`.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/common/mlkem_mldsa.ml#L900 -/
def holAccL5 (f g : ℕ → ℤ) (i : ℕ) : ℤ :=
  ((f i * g i + f (i + 256) * g (i + 256) + f (i + 512) * g (i + 512) +
    f (i + 768) * g (i + 768) + f (i + 1024) * g (i + 1024)) * montInv) % 8380417

/-- HOL Light's `mldsa_pointwise_acc_l7`.
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/common/mlkem_mldsa.ml#L909 -/
def holAccL7 (f g : ℕ → ℤ) (i : ℕ) : ℤ :=
  ((f i * g i + f (i + 256) * g (i + 256) + f (i + 512) * g (i + 512) +
    f (i + 768) * g (i + 768) + f (i + 1024) * g (i + 1024) +
    f (i + 1280) * g (i + 1280) + f (i + 1536) * g (i + 1536)) * montInv) % 8380417

/-- `MLDSA_POINTWISE_ACC_L4_CORRECT`, rind's own proof of the wrapper's `asm!`
block, as rind's build emits it, which ends where the block does, in
`proofs/hol-light/aarch64/mldsa_pointwise_acc_l4.ml` at rind's commit. -/
axiom pointwiseAccL4_axiom (c : Coeffs) (a b : Rows 4#usize)
    (ha : Bounded a 8380416) (hb : Bounded b 75423752) :
    low.aarch64.mldsa_pointwise_acc_l4.mldsa_pointwise_acc_l4 c a b ⦃ out => ∀ i < 256,
      (out.val[i]!).val ≡ holAccL4 (word a) (word b) i [ZMOD 8380417] ∧
        |(out.val[i]!).val| ≤ 8380416 ⦄

/-- `MLDSA_POINTWISE_ACC_L5_CORRECT`, rind's own proof of the wrapper's `asm!`
block, as rind's build emits it, which ends where the block does, in
`proofs/hol-light/aarch64/mldsa_pointwise_acc_l5.ml` at rind's commit. -/
axiom pointwiseAccL5_axiom (c : Coeffs) (a b : Rows 5#usize)
    (ha : Bounded a 8380416) (hb : Bounded b 75423752) :
    low.aarch64.mldsa_pointwise_acc_l5.mldsa_pointwise_acc_l5 c a b ⦃ out => ∀ i < 256,
      (out.val[i]!).val ≡ holAccL5 (word a) (word b) i [ZMOD 8380417] ∧
        |(out.val[i]!).val| ≤ 8380416 ⦄

/-- `MLDSA_POINTWISE_ACC_L7_CORRECT`, rind's own proof of the wrapper's `asm!`
block, as rind's build emits it, which ends where the block does, in
`proofs/hol-light/aarch64/mldsa_pointwise_acc_l7.ml` at rind's commit. -/
axiom pointwiseAccL7_axiom (c : Coeffs) (a b : Rows 7#usize)
    (ha : Bounded a 8380416) (hb : Bounded b 75423752) :
    low.aarch64.mldsa_pointwise_acc_l7.mldsa_pointwise_acc_l7 c a b ⦃ out => ∀ i < 256,
      (out.val[i]!).val ≡ holAccL7 (word a) (word b) i [ZMOD 8380417] ∧
        |(out.val[i]!).val| ≤ 8380416 ⦄

/-- `rows` of a slice of `L` polynomials returns them. -/
theorem rows_spec (L : Usize) (s : Slice MldsaPoly) (h : s.length = L.val) :
    rows L s ⦃ r => r.val = s.val ⦄ := by
  have hs : s.len = L := UScalar.eq_of_val_eq (by rw [Slice.len_val, h])
  unfold rows core.array.TryFromSharedArraySlice.try_from
  simp [hs, core.result.Result.expect, Std.Array.from_val]

/-- The rows of a slice hold its coefficients' bounds. -/
theorem bounded_of {L : Usize} (p : Rows L) (s : Slice MldsaPoly) (hp : p.val = s.val)
    (hL : s.length = L.val) (bound : ℤ)
    (h : ∀ k < s.length, ∀ j < 256, |((s.val[k]!).val[j]!).val| ≤ bound) :
    Bounded p bound := by
  intro n hn
  unfold word
  rw [hp]
  exact h (n / 256) (by omega) (n % 256) (by omega)

/-- Word `i + 256 * k` of the rows is row `k`'s coefficient `i`. -/
theorem word_row {L : Usize} (p : Rows L) (k i : ℕ) (hi : i < 256) :
    word p (i + 256 * k) = ((p.val[k]!).val[i]!).val := by
  unfold word
  rw [show (i + 256 * k) / 256 = k by omega, show (i + 256 * k) % 256 = i by omega]

/-- Multiplying by Montgomery's factor cancels `montInv`. -/
theorem acc_modEq (out S : ℤ) (h : out ≡ S * montInv % 8380417 [ZMOD 8380417]) :
    out * 2 ^ 32 ≡ S [ZMOD 8380417] := by
  have h1 : out ≡ S * montInv [ZMOD 8380417] := h.trans (Int.mod_modEq _ _)
  have h2 : montInv * 2 ^ 32 ≡ 1 [ZMOD 8380417] := by decide
  calc out * 2 ^ 32 ≡ S * montInv * 2 ^ 32 [ZMOD 8380417] := h1.mul_right _
    _ = S * (montInv * 2 ^ 32) := by ring
    _ ≡ S * 1 [ZMOD 8380417] := h2.mul_left _
    _ = S := by ring

theorem holAccL4_eq (f g : ℕ → ℤ) (i : ℕ) : holAccL4 f g i =
    (∑ k ∈ Finset.range 4, f (i + 256 * k) * g (i + 256 * k)) * montInv % 8380417 := by
  simp [holAccL4, Finset.sum_range_succ]

theorem holAccL5_eq (f g : ℕ → ℤ) (i : ℕ) : holAccL5 f g i =
    (∑ k ∈ Finset.range 5, f (i + 256 * k) * g (i + 256 * k)) * montInv % 8380417 := by
  simp [holAccL5, Finset.sum_range_succ]

theorem holAccL7_eq (f g : ℕ → ℤ) (i : ℕ) : holAccL7 f g i =
    (∑ k ∈ Finset.range 7, f (i + 256 * k) * g (i + 256 * k)) * montInv % 8380417 := by
  simp [holAccL7, Finset.sum_range_succ]

/-- The rows' words at coefficient `i` are the slices' coefficients. -/
theorem sum_words {L : Usize} (ra rb : Rows L) (a b : Slice MldsaPoly) (hra : ra.val = a.val)
    (hrb : rb.val = b.val) (i : ℕ) (hi : i < 256) (n : ℕ) :
    ∑ k ∈ Finset.range n, word ra (i + 256 * k) * word rb (i + 256 * k) =
      ∑ k ∈ Finset.range n, ((a.val[k]!).val[i]!).val * ((b.val[k]!).val[i]!).val := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [word_row ra k i hi, word_row rb k i hi, hra, hrb]

/-- For the 4, 5, or 7 rows of ML-DSA-44, ML-DSA-65, or ML-DSA-87, the
dispatch writes each coefficient of the rows' pointwise products, summed,
times `2 ^ -32` mod `q`, in `[-q + 1, q - 1]`. -/
theorem pointwiseAcc_spec (c : Coeffs) (a b : Slice MldsaPoly) (hab : a.length = b.length)
    (hL : a.length = 4 ∨ a.length = 5 ∨ a.length = 7)
    (ha : ∀ k < a.length, ∀ j < 256, |((a.val[k]!).val[j]!).val| ≤ 8380416)
    (hb : ∀ k < b.length, ∀ j < 256, |((b.val[k]!).val[j]!).val| ≤ 75423752) :
    low.aarch64.mldsa.mldsa_pointwise_acc c a b ⦃ out => ∀ i < 256,
      (out.val[i]!).val * 2 ^ 32 ≡ ∑ k ∈ Finset.range a.length,
        ((a.val[k]!).val[i]!).val * ((b.val[k]!).val[i]!).val [ZMOD 8380417] ∧
      |(out.val[i]!).val| ≤ 8380416 ⦄ := by
  unfold low.aarch64.mldsa.mldsa_pointwise_acc
  have hlen : Slice.len a = Slice.len b := UScalar.eq_of_val_eq (by simp [hab])
  simp only [massert, hlen, ite_true, bind_ok, Slice.len_val]
  rcases hL with h | h | h <;> rw [← hab, h] <;>
    step with rows_spec as ⟨ra, hra⟩ <;> step with rows_spec as ⟨rb, hrb⟩
  · apply WP.spec_mono (pointwiseAccL4_axiom c ra rb (bounded_of ra a hra (by simp [h]) _ ha)
      (bounded_of rb b hrb (by simp [← hab, h]) _ hb))
    intro out hout i hi
    obtain ⟨hcong, hbound⟩ := hout i hi
    refine ⟨acc_modEq _ _ ?_, hbound⟩
    rwa [holAccL4_eq, sum_words ra rb a b hra hrb i hi] at hcong
  · apply WP.spec_mono (pointwiseAccL5_axiom c ra rb (bounded_of ra a hra (by simp [h]) _ ha)
      (bounded_of rb b hrb (by simp [← hab, h]) _ hb))
    intro out hout i hi
    obtain ⟨hcong, hbound⟩ := hout i hi
    refine ⟨acc_modEq _ _ ?_, hbound⟩
    rwa [holAccL5_eq, sum_words ra rb a b hra hrb i hi] at hcong
  · apply WP.spec_mono (pointwiseAccL7_axiom c ra rb (bounded_of ra a hra (by simp [h]) _ ha)
      (bounded_of rb b hrb (by simp [← hab, h]) _ hb))
    intro out hout i hi
    obtain ⟨hcong, hbound⟩ := hout i hi
    refine ⟨acc_modEq _ _ ?_, hbound⟩
    rwa [holAccL7_eq, sum_words ra rb a b hra hrb i hi] at hcong

end rind.aarch64.MlDsaRoutines
