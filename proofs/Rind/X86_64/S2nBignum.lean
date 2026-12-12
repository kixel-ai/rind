module
public import Rind.X86_64.Nist.Funs
public import Rind.X86_64.Funs
import Rind.X86_64.Generated.S2nBignum
public import Rind.Spec
import Rind.HolInverseMod
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.nist

/-!
# Shared s2n-bignum contracts on x86_64

Entry-guard and CPU-feature assumptions (`Runs`), plus the generic slice-level
s2n-bignum routines shared across families. Family-specific contracts live in
`S2nCurve25519`, `S2nNist`, `S2nRsa`, and `S2nSha3`.

The contracts follow from the axioms in `Rind.X86_64.Generated`.
`admin/hol-axioms` reads the statements of s2n-bignum's HOL Light theorems
at the pinned revision and the checked statements of rind's own proofs.
It binds the arguments of the opaque Rust wrappers to the assembly operands.
A mutable result cannot overlap an input or the routine's code. The routine's
stack lies below the caller's frame. Total correctness (`ensures`) gives
the `ok`. Remaining hypotheses are discharged at each call site.

A leaf that needs a CPU feature (the ADX and BMI2 `bignum_mul_p25519`) has no
check of its own, so its axiom holds only where its mux selected it: each such
leaf's mux theorem takes that as its `Runs` hypothesis, and nothing else calls
the leaf.

`admin/prove bytes` checks the object code and regenerates the axioms.
-/

namespace rind.x86_64

/-- `BIGNUM_EQ_SUBROUTINE_CORRECT`, whose 1 or 0 the wrapper returns as
`true` or `false`, from `bignum_eq_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_eq_spec (x y : Slice U64) :
    low.x86_64.bignum_eq.bignum_eq x y ⦃ b => b = decide (wordsNat x.val = wordsNat y.val) ⦄ :=
  WP.spec_mono (bignum_eq_spec_generated x y) fun r h => by
    by_cases e : wordsNat x.val = wordsNat y.val <;> simp_all

/-- `BIGNUM_LT_SUBROUTINE_CORRECT`, for the slices' lengths as `m` and `n`, from
`bignum_cmp_lt_spec_generated`, which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_cmp_lt_spec (x y : Slice U64) :
    low.x86_64.bignum_cmp_lt.bignum_cmp_lt x y ⦃ r =>
      r.val = if wordsNat x.val < wordsNat y.val then 1 else 0 ⦄ :=
  bignum_cmp_lt_spec_generated x y

/-- `BIGNUM_MUX_SUBROUTINE_CORRECT`, from `bignum_mux_unchecked_spec_generated`,
which `admin/hol-axioms` generates from its statement. -/
@[step]
theorem bignum_mux_unchecked_spec (p : U64) (z x y : Slice U64) (hx : x.length = z.length)
    (hy : y.length = z.length) :
    low.x86_64.bignum_mux.bignum_mux_unchecked p z x y ⦃ r =>
      r.length = z.length ∧ wordsNat r.val = if p.val ≠ 0 then wordsNat x.val else wordsNat y.val ⦄ :=
  WP.spec_mono (bignum_mux_unchecked_spec_generated p z x y hx hy) fun r ⟨hl, hr⟩ => by
    refine ⟨hl, hr.trans ?_⟩
    have : (p.bv = BitVec.ofNat 64 0) ↔ p.val = 0 := by
      rw [← UScalar.bv_toNat, BitVec.toNat_eq]
      simp
    simp only [this]

/-- `bignum_mux_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_mux_spec (p : U64) (z x y : Slice U64) (hx : x.length = z.length)
    (hy : y.length = z.length) :
    low.x86_64.bignum_mux.bignum_mux p z x y ⦃ r =>
      r.length = z.length ∧ wordsNat r.val = if p.val ≠ 0 then wordsNat x.val else wordsNat y.val ⦄ := by
  unfold low.x86_64.bignum_mux.bignum_mux
  step*

/-! ### Generic modular arithmetic

ECDSA's scalar arithmetic mod n. Each routine reads its inputs at the
result's length `k`, so a theorem assumes the inputs have it, and its `&mut`
result keeps it, as Rust's do. `inverse_mod m (2^(64k))` is stated as what it
is, for odd `m`: any `i` with 2^(64k)·i ≡ 1 (mod m), which are all congruent. -/

/-- `BIGNUM_MODADD_SUBROUTINE_CORRECT`, whose precondition that each input is
below `m` the theorem's callers establish,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/bignum_modadd.ml#L350 -/
@[step]
theorem bignum_modadd_unchecked_spec (z x y m : Slice U64) (hx : x.length = z.length)
    (hy : y.length = z.length) (hm : m.length = z.length)
    (ha : wordsNat x.val < wordsNat m.val) (hb : wordsNat y.val < wordsNat m.val) :
    low.x86_64.bignum_modadd.bignum_modadd_unchecked z x y m ⦃ r =>
      r.length = z.length ∧ wordsNat r.val = (wordsNat x.val + wordsNat y.val) % wordsNat m.val ⦄ :=
  bignum_modadd_unchecked_spec_generated z x y m (hx.trans hm.symm) (hy.trans hm.symm) hm.symm ha hb

/-- `bignum_modadd_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_modadd_spec (z x y m : Slice U64) (hx : x.length = z.length)
    (hy : y.length = z.length) (hm : m.length = z.length)
    (ha : wordsNat x.val < wordsNat m.val) (hb : wordsNat y.val < wordsNat m.val) :
    low.x86_64.bignum_modadd.bignum_modadd z x y m ⦃ r =>
      r.length = z.length ∧ wordsNat r.val = (wordsNat x.val + wordsNat y.val) % wordsNat m.val ⦄ := by
  unfold low.x86_64.bignum_modadd.bignum_modadd
  step*

/-- The control for `bignum_modadd_spec`: the translation keeps the wrapper's
first assertion, so an `x` shorter than `z` fails before the routine runs,
where the axiom's length hypothesis would not hold. -/
theorem bignum_modadd_short (z x y m : Slice U64) (hx : x.length < z.length) :
    low.x86_64.bignum_modadd.bignum_modadd z x y m = fail .assertionFailure := by
  have h : Slice.len z ≠ Slice.len x := fun h => by
    have := congrArg UScalar.val h
    simp only [Slice.len_val] at this
    omega
  unfold low.x86_64.bignum_modadd.bignum_modadd
  simp [massert, h]

/-- `BIGNUM_MONTMUL_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/bignum_montmul.ml#L974 -/
@[step]
theorem bignum_montmul_unchecked_spec (z x y m : Slice U64) (hx : x.length = z.length)
    (hy : y.length = z.length) (hm : m.length = z.length) :
    low.x86_64.bignum_montmul.bignum_montmul_unchecked z x y m ⦃ r =>
      r.length = z.length ∧
        (wordsNat m.val % 2 = 1 → wordsNat x.val * wordsNat y.val ≤ 2 ^ (64 * z.length) * wordsNat m.val →
          ∀ i, 2 ^ (64 * z.length) * i % wordsNat m.val = 1 % wordsNat m.val →
            wordsNat r.val = i * wordsNat x.val * wordsNat y.val % wordsNat m.val) ⦄ := by
  refine WP.spec_mono
    (bignum_montmul_unchecked_spec_generated z x y m (hx.trans hm.symm) (hy.trans hm.symm) hm.symm) ?_
  intro r hr
  refine ⟨hr.1, fun ho hs i hi => ?_⟩
  rw [show m.val.length = z.length from hm] at hr
  have hc : Nat.Coprime (2 ^ (64 * z.length)) (wordsNat m.val) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ho))
  rw [hr.2 ⟨ho, hs⟩, holInverseMod_mul_mod (by omega) hc hi, Nat.mul_assoc]

/-- `bignum_montmul_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_montmul_spec (z x y m : Slice U64) (hx : x.length = z.length)
    (hy : y.length = z.length) (hm : m.length = z.length) :
    low.x86_64.bignum_montmul.bignum_montmul z x y m ⦃ r =>
      r.length = z.length ∧
        (wordsNat m.val % 2 = 1 → wordsNat x.val * wordsNat y.val ≤ 2 ^ (64 * z.length) * wordsNat m.val →
          ∀ i, 2 ^ (64 * z.length) * i % wordsNat m.val = 1 % wordsNat m.val →
            wordsNat r.val = i * wordsNat x.val * wordsNat y.val % wordsNat m.val) ⦄ := by
  unfold low.x86_64.bignum_montmul.bignum_montmul
  step*

/-- `BIGNUM_DEMONT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/bignum_demont.ml#L762 -/
@[step]
theorem bignum_demont_unchecked_spec (z x m : Slice U64) (hx : x.length = z.length)
    (hm : m.length = z.length) :
    low.x86_64.bignum_demont.bignum_demont_unchecked z x m ⦃ r =>
      r.length = z.length ∧
        (wordsNat m.val % 2 = 1 →
          ∀ i, 2 ^ (64 * z.length) * i % wordsNat m.val = 1 % wordsNat m.val →
            wordsNat r.val = i * wordsNat x.val % wordsNat m.val) ⦄ := by
  refine WP.spec_mono (bignum_demont_unchecked_spec_generated z x m (hx.trans hm.symm) hm.symm) ?_
  intro r hr
  refine ⟨hr.1, fun ho i hi => ?_⟩
  rw [show m.val.length = z.length from hm] at hr
  have hc : Nat.Coprime (2 ^ (64 * z.length)) (wordsNat m.val) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ho))
  rw [hr.2 ho, holInverseMod_mul_mod (by omega) hc hi]

/-- `bignum_demont_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_demont_spec (z x m : Slice U64) (hx : x.length = z.length)
    (hm : m.length = z.length) :
    low.x86_64.bignum_demont.bignum_demont z x m ⦃ r =>
      r.length = z.length ∧
        (wordsNat m.val % 2 = 1 →
          ∀ i, 2 ^ (64 * z.length) * i % wordsNat m.val = 1 % wordsNat m.val →
            wordsNat r.val = i * wordsNat x.val % wordsNat m.val) ⦄ := by
  unfold low.x86_64.bignum_demont.bignum_demont
  step*

/-- `BIGNUM_MODINV_SUBROUTINE_CORRECT`, with its temporary buffer `w` of at
least 3k words,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/bignum_modinv.ml#L4793 -/
@[step]
theorem bignum_modinv_unchecked_spec (z a b w : Slice U64) (ha : a.length = z.length)
    (hb : b.length = z.length) (hw : 3 * z.length ≤ w.length)
    (hk : z.length < 2 ^ 57) :
    low.x86_64.bignum_modinv.bignum_modinv_unchecked z a b w ⦃ r =>
      r.1.length = z.length ∧
        (Nat.Coprime (wordsNat a.val) (wordsNat b.val) → wordsNat b.val % 2 = 1 → wordsNat b.val ≠ 1 →
          wordsNat r.1.val < wordsNat b.val ∧ wordsNat a.val * wordsNat r.1.val % wordsNat b.val = 1) ⦄ := by
  have hab : a.length = b.length := ha.trans hb.symm
  have hwt : 3 * b.length ≤ w.length := hb ▸ hw
  have hkb : b.length < 2 ^ 57 := hb ▸ hk
  refine WP.spec_mono (bignum_modinv_unchecked_spec_generated z a b w hab hb.symm hwt hkb) ?_
  intro _ h
  refine ⟨h.1, fun hc ho hn => ?_⟩
  obtain ⟨hr, hmod⟩ := h.2.2 ⟨hc, ho, hn⟩
  change _ % _ = 1 % _ at hmod
  exact ⟨hr, hmod.trans (Nat.mod_eq_of_lt (by omega))⟩

/-- `bignum_modinv_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_modinv_spec (z a b w : Slice U64) (ha : a.length = z.length)
    (hb : b.length = z.length) (hw : 3 * z.length ≤ w.length)
    (hk : z.length < 2 ^ 57) :
    low.x86_64.bignum_modinv.bignum_modinv z a b w ⦃ r =>
      r.1.length = z.length ∧
        (Nat.Coprime (wordsNat a.val) (wordsNat b.val) → wordsNat b.val % 2 = 1 → wordsNat b.val ≠ 1 →
          wordsNat r.1.val < wordsNat b.val ∧ wordsNat a.val * wordsNat r.1.val % wordsNat b.val = 1) ⦄ := by
  unfold low.x86_64.bignum_modinv.bignum_modinv
  step*

/-- `BIGNUM_MODSUB_SUBROUTINE_CORRECT`, whose `rem` is Euclidean, as Lean's
`Int` `%` is,
https://github.com/awslabs/s2n-bignum/blob/ff331f43baabebaf6512620b2834db6b4739826a/x86/proofs/bignum_modsub.ml#L292 -/
@[step]
theorem bignum_modsub_unchecked_spec (z x y m : Slice U64) (hx : x.length = z.length)
    (hy : y.length = z.length) (hm : m.length = z.length)
    (ha : wordsNat x.val < wordsNat m.val) (hb : wordsNat y.val < wordsNat m.val) :
    low.x86_64.bignum_modsub.bignum_modsub_unchecked z x y m ⦃ r =>
      r.length = z.length ∧
        (wordsNat r.val : Int) = ((wordsNat x.val : Int) - wordsNat y.val) % wordsNat m.val ⦄ :=
  bignum_modsub_unchecked_spec_generated z x y m hx hy hm ha hb

/-- `bignum_modsub_unchecked_spec` through the wrapper, whose assertions its hypotheses pass. -/
@[step]
theorem bignum_modsub_spec (z x y m : Slice U64) (hx : x.length = z.length)
    (hy : y.length = z.length) (hm : m.length = z.length)
    (ha : wordsNat x.val < wordsNat m.val) (hb : wordsNat y.val < wordsNat m.val) :
    low.x86_64.bignum_modsub.bignum_modsub z x y m ⦃ r =>
      r.length = z.length ∧
        (wordsNat r.val : Int) = ((wordsNat x.val : Int) - wordsNat y.val) % wordsNat m.val ⦄ := by
  unfold low.x86_64.bignum_modsub.bignum_modsub
  step*

/-- rind runs on this CPU: its entry guards' CPU-feature checks pass, and its
BMI2/ADX and AVX2 dispatches read the CPU. None reads an input. -/
def Runs : Prop :=
  (∃ e, low.entry.Entry.new_secret = ok e) ∧ (∃ e, low.entry.Entry.new_public = ok e) ∧
    (∃ t, low.x86_64.cpu.HaveBmi2Adx.check = ok t) ∧ ∃ t, low.x86_64.cpu.HaveAvx2.check = ok t

@[step]
theorem new_secret_spec (h : Runs) : low.entry.Entry.new_secret ⦃ _ => True ⦄ := by
  obtain ⟨⟨e, he⟩, -⟩ := h
  simp [he]

@[step]
theorem new_public_spec (h : Runs) : low.entry.Entry.new_public ⦃ _ => True ⦄ := by
  obtain ⟨-, ⟨e, he⟩, -⟩ := h
  simp [he]

end rind.x86_64
