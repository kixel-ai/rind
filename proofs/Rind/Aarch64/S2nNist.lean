module
public import Rind.Aarch64.S2nBignum
import Rind.Aarch64.Generated.S2nNist
import Rind.Aarch64.Generated.MixAddP256
import Rind.Aarch64.Generated.MixAddP384
import Rind.NistMixAdd
public import Rind.Nist
public import Rind.P256Table
import Rind.P384Group
import Rind.P521Group
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-!
# s2n-bignum's NIST curve (P-256, P-384, P-521) contracts on aarch64
-/

namespace rind.aarch64

/-- `BIGNUM_ADD_P521_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/bignum_add_p521.ml#L157 -/
@[step]
theorem bignum_add_p521_spec (z x y : Std.Array U64 9#usize) :
    low.aarch64.bignum_add_p521.bignum_add_p521 z x y ⦃ r =>
      wordsNat x.val < p521 → wordsNat y.val < p521 →
      wordsNat r.val = (wordsNat x.val + wordsNat y.val) % p521 ⦄ :=
  WP.spec_mono (bignum_add_p521_spec_generated z x y) fun _ h hx hy => h ⟨hx, hy⟩

/-- `BIGNUM_NEG_P521_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/bignum_neg_p521.ml#L114 -/
@[step]
theorem bignum_neg_p521_spec (z x : Std.Array U64 9#usize) :
    low.aarch64.bignum_neg_p521.bignum_neg_p521 z x ⦃ r =>
      wordsNat x.val ≤ p521 → wordsNat r.val = (p521 - wordsNat x.val) % p521 ⦄ :=
  bignum_neg_p521_spec_generated z x

/-- `BIGNUM_INV_P521_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/bignum_inv_p521.ml#L3530 -/
@[step]
theorem bignum_inv_p521_spec (z x : Std.Array U64 9#usize) :
    low.aarch64.bignum_inv_p521.bignum_inv_p521 z x ⦃ r =>
      wordsNat x.val < p521 → wordsNat r.val = nist.inv p521 (wordsNat x.val) ⦄ :=
  WP.spec_mono (bignum_inv_p521_spec_generated z x) fun _ h hx =>
    h.trans (primeInverseMod_eq_inv p521_prime hx)

/-- `BIGNUM_MUL_P521_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/bignum_mul_p521_alt.ml#L659 -/
@[step]
theorem bignum_mul_p521_spec (z x y : Std.Array U64 9#usize) :
    low.aarch64.bignum_mul_p521.bignum_mul_p521 z x y ⦃ r =>
      wordsNat x.val < p521 → wordsNat y.val < p521 →
      wordsNat r.val = wordsNat x.val * wordsNat y.val % p521 ⦄ :=
  WP.spec_mono (bignum_mul_p521_spec_generated z x y) fun _ h hx hy => h ⟨hx, hy⟩

/-- `BIGNUM_SQR_P521_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/bignum_sqr_p521_alt.ml#L485 -/
@[step]
theorem bignum_sqr_p521_spec (z x : Std.Array U64 9#usize) :
    low.aarch64.bignum_sqr_p521.bignum_sqr_p521 z x ⦃ r =>
      wordsNat x.val < p521 → wordsNat r.val = wordsNat x.val ^ 2 % p521 ⦄ :=
  bignum_sqr_p521_spec_generated z x

/-- `BIGNUM_MOD_N521_9_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/bignum_mod_n521_9.ml#L250 -/
@[step]
theorem bignum_mod_n521_spec (z x : Std.Array U64 9#usize) :
    low.aarch64.bignum_mod_n521.bignum_mod_n521 z x ⦃ r =>
      wordsNat r.val = wordsNat x.val % n521 ⦄ :=
  bignum_mod_n521_spec_generated z x

/-- `P521_JADD_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/p521_jadd_alt.ml#L6643 -/
@[step]
theorem p521_jadd_spec (z x y : Std.Array U64 27#usize) :
    low.aarch64.p521_jadd.p521_jadd z x y ⦃ r =>
      ∀ P Q, p521Represents P x.val → p521Represents Q y.val →
      (P = Q → Q = none) → p521Represents (nist.add p521 P Q) r.val ⦄ :=
  WP.spec_mono (p521_jadd_spec_generated z x y) fun _ h P Q hp hq he =>
    h P Q ⟨hp, hq, he⟩

/-- `P521_JDOUBLE_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/p521_jdouble_alt.ml#L4616 -/
@[step]
theorem p521_jdouble_spec (z x : Std.Array U64 27#usize) :
    low.aarch64.p521_jdouble.p521_jdouble z x ⦃ r =>
      ∀ P, p521Represents P x.val → p521Represents (nist.add p521 P P) r.val ⦄ :=
  p521_jdouble_spec_generated z x

/-- `P521_JSCALARMUL_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/p521_jscalarmul_alt.ml#L5704 -/
@[step]
theorem p521_jscalarmul_spec (res : Std.Array U64 27#usize) (scalar : Std.Array U64 9#usize)
    (point : Std.Array U64 27#usize) :
    low.aarch64.p521_jscalarmul.p521_jscalarmul res scalar point ⦃ r =>
      ∀ P, p521OnCurve P → p521Represents P point.val →
        p521Represents (p521Pow P (wordsNat scalar.val)) r.val ⦄ :=
  WP.spec_mono (p521_jscalarmul_spec_generated res scalar point) fun _ h P hp hx => h P ⟨hp, hx⟩

/-! ### P-256

rind's aarch64 P-256 runs the `_alt` scalar multiplications and Montgomery
multiplication and squaring under the plain names, and the plain sources of
the other routines, which have no `_alt`. -/

/-- `BIGNUM_TOMONT_P256_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/bignum_tomont_p256.ml#L415 -/
@[step]
theorem bignum_tomont_p256_spec (z x : Std.Array U64 4#usize) :
    low.aarch64.bignum_tomont_p256.bignum_tomont_p256 z x ⦃ r =>
      wordsNat r.val = 2 ^ 256 * wordsNat x.val % p256 ⦄ :=
  bignum_tomont_p256_spec_generated z x

/-- `BIGNUM_DEMONT_P256_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/bignum_demont_p256.ml#L117 -/
@[step]
theorem bignum_demont_p256_spec (z x : Std.Array U64 4#usize) :
    low.aarch64.bignum_demont_p256.bignum_demont_p256 z x ⦃ r =>
      wordsNat x.val < p256 → wordsNat r.val = p256RInv * wordsNat x.val % p256 ⦄ :=
  bignum_demont_p256_spec_generated z x

/-- `BIGNUM_ADD_P256_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/bignum_add_p256.ml#L107 -/
@[step]
theorem bignum_add_p256_spec (z x y : Std.Array U64 4#usize) :
    low.aarch64.bignum_add_p256.bignum_add_p256 z x y ⦃ r =>
      wordsNat x.val < p256 → wordsNat y.val < p256 →
        wordsNat r.val = (wordsNat x.val + wordsNat y.val) % p256 ⦄ :=
  WP.spec_mono (bignum_add_p256_spec_generated z x y) fun _ h hx hy => h ⟨hx, hy⟩

/-- `BIGNUM_MONTMUL_P256_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/bignum_montmul_p256_alt.ml#L239 -/
@[step]
theorem bignum_montmul_p256_spec (z x y : Std.Array U64 4#usize) :
    low.aarch64.bignum_montmul_p256.bignum_montmul_p256 z x y ⦃ r =>
      wordsNat x.val * wordsNat y.val ≤ 2 ^ 256 * p256 →
        wordsNat r.val = p256RInv * wordsNat x.val * wordsNat y.val % p256 ⦄ := by
  simpa only [Nat.mul_assoc] using bignum_montmul_p256_spec_generated z x y

/-- `BIGNUM_MONTSQR_P256_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/bignum_montsqr_p256_alt.ml#L213 -/
@[step]
theorem bignum_montsqr_p256_spec (z x : Std.Array U64 4#usize) :
    low.aarch64.bignum_montsqr_p256.bignum_montsqr_p256 z x ⦃ r =>
      wordsNat x.val ^ 2 ≤ 2 ^ 256 * p256 →
        wordsNat r.val = p256RInv * wordsNat x.val ^ 2 % p256 ⦄ :=
  bignum_montsqr_p256_spec_generated z x

/-- `BIGNUM_MOD_N256_4_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/bignum_mod_n256_4.ml#L110 -/
@[step]
theorem bignum_mod_n256_spec (z x : Std.Array U64 4#usize) :
    low.aarch64.bignum_mod_n256.bignum_mod_n256 z x ⦃ r =>
      wordsNat r.val = wordsNat x.val % n256 ⦄ :=
  bignum_mod_n256_spec_generated z x

/-- `BIGNUM_INV_P256_SUBROUTINE_CORRECT`, with `inverse_mod p_256 n` stated
as what it is: the number below p that n times is 1 mod p,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/bignum_inv_p256.ml#L3120 -/
@[step]
theorem bignum_inv_p256_spec (z x : Std.Array U64 4#usize) :
    low.aarch64.bignum_inv_p256.bignum_inv_p256 z x ⦃ r =>
      wordsNat r.val < p256 ∧
        (wordsNat x.val % p256 = 0 → wordsNat r.val = 0) ∧
        (wordsNat x.val % p256 ≠ 0 → wordsNat x.val * wordsNat r.val % p256 = 1) ⦄ :=
  WP.spec_mono (bignum_inv_p256_spec_generated z x) fun _ h => by
    rw [h]
    exact primeInverseMod_spec p256_prime

/-- `BIGNUM_NEG_P256_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/bignum_neg_p256.ml#L92 -/
@[step]
theorem bignum_neg_p256_spec (z x : Std.Array U64 4#usize) :
    low.aarch64.bignum_neg_p256.bignum_neg_p256 z x ⦃ r =>
      wordsNat x.val ≤ p256 → wordsNat r.val = (p256 - wordsNat x.val) % p256 ⦄ :=
  bignum_neg_p256_spec_generated z x

/-- `P256_MONTJADD_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/p256_montjadd_alt.ml#L2677 -/
@[step]
theorem p256_montjadd_spec (p3 p1 p2 : Std.Array U64 12#usize) :
    low.aarch64.p256_montjadd.p256_montjadd p3 p1 p2 ⦃ r =>
      ∀ P1 P2, p256Represents P1 (tripleNat p1.val) → p256Represents P2 (tripleNat p2.val) →
        (P1 = P2 → P2 = none) → p256Represents (p256Add P1 P2) (tripleNat r.val) ⦄ :=
  WP.spec_mono (p256_montjadd_spec_generated p3 p1 p2) fun _ h P Q hp hq he =>
    h P Q ⟨hp, hq, he⟩

/-- `P256_MONTJDOUBLE_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/p256_montjdouble_alt.ml#L2349 -/
@[step]
theorem p256_montjdouble_spec (p3 p1 : Std.Array U64 12#usize) :
    low.aarch64.p256_montjdouble.p256_montjdouble p3 p1 ⦃ r =>
      ∀ P, p256Represents P (tripleNat p1.val) → p256Represents (p256Add P P) (tripleNat r.val) ⦄ :=
  p256_montjdouble_spec_generated p3 p1

private theorem same_words {x y : List U64} (h : x.map (·.bv) = y.map (·.bv)) :
    wordsNat x = wordsNat y := by
  have e := congrArg (List.map (@BitVec.toNat 64)) h
  simp only [List.map_map, Function.comp_def, U64.bv_toNat] at e
  unfold wordsNat
  rw [e]

/-- `P256_MONTJMIXADD_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/p256_montjmixadd_alt.ml#L2108,
for unequal points. The inline block's z does not depend on affine y, so
changing y proves z is zero even for equal or opposite inputs. -/
@[step]
theorem p256_montjmixadd_spec (p3 p1 : Std.Array U64 12#usize) (p2 : Std.Array U64 8#usize) :
    low.aarch64.p256_montjmixadd.p256_montjmixadd p3 p1 p2 ⦃ r =>
      ∀ P1 P2, p256Represents P1 (tripleNat p1.val) → p256Represents2 P2 (pairNat p2.val) →
        (P1 ≠ P2 → p256Represents (p256Add P1 P2) (tripleNat r.val)) ∧
        (P1 = P2 ∨ P1 = p256Neg P2 → (tripleNat r.val).2.2 = 0) ⦄ := by
  have run (q) := WP.spec_and (p256_montjmixadd_unequal_spec_generated p3 p1 q)
    (p256_montjmixadd_same_x_spec_generated p3 p1 q)
  refine WP.spec_mono (run p2) fun r h P Q hp hq =>
    ⟨fun hne => h.1 P Q ⟨hp, hq, hne⟩, fun he => ?_⟩
  obtain ⟨q, R, hx, hy, hR, ne, sum⟩ := nist.different_y (n := 4) rfl (by decide)
    (by unfold p256RInv; decide) p256RInv_spec.1 p2 hq.2.2 he
  obtain ⟨u, hu, seen⟩ := WP.spec_exists (run q)
  have hr := hu P R ⟨hp, ⟨by change wordsNat (q.val.take 4) < p256; rw [hx]; exact hq.1, hy, hR⟩, ne⟩
  change q.val.take ((8#usize).val / 2) = p2.val.take _ at hx
  rw [hx] at seen
  have z : (tripleNat r.val).2.2 = (tripleNat u.val).2.2 := same_words (h.2.unique seen)
  rw [z]
  have hu' := hr.2.2.2
  rw [show p256Add P R = none from sum] at hu'
  exact nist.infinity_z p256RInv_spec.2 hr.2.2.1 hu'

/-! ### P-384 -/

/-- `BIGNUM_TOMONT_P384_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/bignum_tomont_p384.ml#L501 -/
@[step]
theorem bignum_tomont_p384_spec (z x : Std.Array U64 6#usize) :
    low.aarch64.bignum_tomont_p384.bignum_tomont_p384 z x ⦃ r =>
      wordsNat r.val = 2 ^ 384 * wordsNat x.val % p384 ⦄ :=
  bignum_tomont_p384_spec_generated z x

/-- `BIGNUM_DEMONT_P384_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/bignum_demont_p384.ml#L424 -/
@[step]
theorem bignum_demont_p384_spec (z x : Std.Array U64 6#usize) :
    low.aarch64.bignum_demont_p384.bignum_demont_p384 z x ⦃ r =>
      wordsNat x.val < p384 → wordsNat r.val = p384RInv * wordsNat x.val % p384 ⦄ :=
  bignum_demont_p384_spec_generated z x

/-- `BIGNUM_ADD_P384_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/bignum_add_p384.ml#L171 -/
@[step]
theorem bignum_add_p384_spec (z x y : Std.Array U64 6#usize) :
    low.aarch64.bignum_add_p384.bignum_add_p384 z x y ⦃ r =>
      wordsNat x.val < p384 → wordsNat y.val < p384 →
        wordsNat r.val = (wordsNat x.val + wordsNat y.val) % p384 ⦄ :=
  WP.spec_mono (bignum_add_p384_spec_generated z x y) fun _ h hx hy => h ⟨hx, hy⟩

/-- `BIGNUM_MONTMUL_P384_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/bignum_montmul_p384_alt.ml#L447 -/
@[step]
theorem bignum_montmul_p384_spec (z x y : Std.Array U64 6#usize) :
    low.aarch64.bignum_montmul_p384.bignum_montmul_p384 z x y ⦃ r =>
      wordsNat x.val * wordsNat y.val ≤ 2 ^ 384 * p384 →
        wordsNat r.val = p384RInv * wordsNat x.val * wordsNat y.val % p384 ⦄ := by
  simpa only [Nat.mul_assoc] using bignum_montmul_p384_spec_generated z x y

/-- `BIGNUM_MONTSQR_P384_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/bignum_montsqr_p384_alt.ml#L386 -/
@[step]
theorem bignum_montsqr_p384_spec (z x : Std.Array U64 6#usize) :
    low.aarch64.bignum_montsqr_p384.bignum_montsqr_p384 z x ⦃ r =>
      wordsNat x.val ^ 2 ≤ 2 ^ 384 * p384 →
        wordsNat r.val = p384RInv * wordsNat x.val ^ 2 % p384 ⦄ :=
  bignum_montsqr_p384_spec_generated z x

/-- `BIGNUM_INV_P384_SUBROUTINE_CORRECT`, with `inverse_mod p_384 n` stated
as what it is: the number below p that n times is 1 mod p,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/bignum_inv_p384.ml#L3433 -/
@[step]
theorem bignum_inv_p384_spec (z x : Std.Array U64 6#usize) :
    low.aarch64.bignum_inv_p384.bignum_inv_p384 z x ⦃ r =>
      wordsNat r.val < p384 ∧
        (wordsNat x.val % p384 = 0 → wordsNat r.val = 0) ∧
        (wordsNat x.val % p384 ≠ 0 → wordsNat x.val * wordsNat r.val % p384 = 1) ⦄ :=
  WP.spec_mono (bignum_inv_p384_spec_generated z x) fun _ h => by
    rw [h]
    exact primeInverseMod_spec p384_prime

/-- `P384_MONTJSCALARMUL_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/p384_montjscalarmul_alt.ml#L8917 -/
@[step]
theorem p384_montjscalarmul_spec (res : Std.Array U64 18#usize) (scalar : Std.Array U64 6#usize)
    (point : Std.Array U64 18#usize) :
    low.aarch64.p384_montjscalarmul.p384_montjscalarmul res scalar point ⦃ r =>
      ∀ P, p384OnCurve P → p384Represents P (tripleNat6 point.val) →
        p384Represents (p384Pow P (wordsNat scalar.val)) (tripleNat6 r.val) ⦄ :=
  WP.spec_mono (p384_montjscalarmul_spec_generated res scalar point) fun _ h P hP hr => h P ⟨hP, hr⟩

/-- `P384_MONTJADD_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/p384_montjadd_alt.ml#L5225 -/
@[step]
theorem p384_montjadd_spec (p3 p1 p2 : Std.Array U64 18#usize) :
    low.aarch64.p384_montjadd.p384_montjadd p3 p1 p2 ⦃ r =>
      ∀ P1 P2, p384Represents P1 (tripleNat6 p1.val) → p384Represents P2 (tripleNat6 p2.val) →
        (P1 = P2 → P2 = none) → p384Represents (p384Add P1 P2) (tripleNat6 r.val) ⦄ :=
  WP.spec_mono (p384_montjadd_spec_generated p3 p1 p2) fun _ h P Q hp hq he =>
    h P Q ⟨hp, hq, he⟩

/-- `P384_MONTJDOUBLE_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/p384_montjdouble_alt.ml#L3633 -/
@[step]
theorem p384_montjdouble_spec (p3 p1 : Std.Array U64 18#usize) :
    low.aarch64.p384_montjdouble.p384_montjdouble p3 p1 ⦃ r =>
      ∀ P, p384Represents P (tripleNat6 p1.val) → p384Represents (p384Add P P) (tripleNat6 r.val) ⦄ :=
  p384_montjdouble_spec_generated p3 p1

/-- `P384_MONTJMIXADD_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/p384_montjmixadd_alt.ml#L3895,
for unequal points. The inline block's z does not depend on affine y, so
changing y proves z is zero even for equal or opposite inputs. -/
@[step]
theorem p384_montjmixadd_spec (p3 p1 : Std.Array U64 18#usize) (p2 : Std.Array U64 12#usize) :
    low.aarch64.p384_montjmixadd.p384_montjmixadd p3 p1 p2 ⦃ r =>
      ∀ P1 P2, p384Represents P1 (tripleNat6 p1.val) → p384Represents2 P2 (pairNat6 p2.val) →
        (P1 ≠ P2 → p384Represents (p384Add P1 P2) (tripleNat6 r.val)) ∧
        (P1 = P2 ∨ P1 = p384Neg P2 → (tripleNat6 r.val).2.2 = 0) ⦄ := by
  have run (q) := WP.spec_and (p384_montjmixadd_unequal_spec_generated p3 p1 q)
    (p384_montjmixadd_same_x_spec_generated p3 p1 q)
  refine WP.spec_mono (run p2) fun r h P Q hp hq =>
    ⟨fun hne => h.1 P Q ⟨hp, hq, hne⟩, fun he => ?_⟩
  obtain ⟨q, R, hx, hy, hR, ne, sum⟩ := nist.different_y (n := 6) rfl (by decide)
    (by unfold p384RInv; decide) p384RInv_spec.1 p2 hq.2.2 he
  obtain ⟨u, hu, seen⟩ := WP.spec_exists (run q)
  have hr := hu P R ⟨hp, ⟨by change wordsNat (q.val.take 6) < p384; rw [hx]; exact hq.1, hy, hR⟩, ne⟩
  change q.val.take ((12#usize).val / 2) = p2.val.take _ at hx
  rw [hx] at seen
  have z : (tripleNat6 r.val).2.2 = (tripleNat6 u.val).2.2 := same_words (h.2.unique seen)
  rw [z]
  have hu' := hr.2.2.2
  rw [show p384Add P R = none from sum] at hu'
  exact nist.infinity_z p384RInv_spec.2 hr.2.2.1 hu'

/-- `BIGNUM_NEG_P384_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/bignum_neg_p384.ml#L99 -/
@[step]
theorem bignum_neg_p384_spec (z x : Std.Array U64 6#usize) :
    low.aarch64.bignum_neg_p384.bignum_neg_p384 z x ⦃ r =>
      wordsNat x.val ≤ p384 → wordsNat r.val = (p384 - wordsNat x.val) % p384 ⦄ :=
  bignum_neg_p384_spec_generated z x

/-- `BIGNUM_MOD_N384_6_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/bignum_mod_n384_6.ml#L120 -/
@[step]
theorem bignum_mod_n384_spec (z x : Std.Array U64 6#usize) :
    low.aarch64.bignum_mod_n384.bignum_mod_n384 z x ⦃ r => wordsNat r.val = wordsNat x.val % n384 ⦄ :=
  bignum_mod_n384_spec_generated z x

/-- `P256_SCALARMUL_ALT_SUBROUTINE_CORRECT`, whose stack frame is 1248 bytes,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/p256_scalarmul_alt.ml#L7459 -/
@[step]
theorem p256_scalarmul_spec (res : Std.Array U64 8#usize) (scalar : Std.Array U64 4#usize)
    (point : Std.Array U64 8#usize) :
    low.aarch64.p256_scalarmul.p256_scalarmul res scalar point ⦃ r =>
      ∀ P, p256OnCurve P → p256Affine (pairNat point.val) P →
        p256AffineZ (pairNat r.val) (p256Pow P (wordsNat scalar.val)) ⦄ :=
  WP.spec_mono (p256_scalarmul_spec_generated res scalar point) fun _ h P hP hr => h P ⟨hP, hr⟩

/-- `P256_SCALARMULBASE_ALT_SUBROUTINE_CORRECT`, with the block size 6 the
wrapper passes and a table it reads but cannot overlap,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/p256_scalarmulbase_alt.ml#L4059 -/
@[step]
theorem p256_scalarmulbase_spec (res : Std.Array U64 8#usize) (scalar : Std.Array U64 4#usize)
    (table : Std.Array (Std.Array U64 256#usize) 43#usize) :
    low.aarch64.p256_scalarmulbase.p256_scalarmulbase res scalar table ⦃ r =>
      ∀ P, p256OnCurve P → p256Tabulates P table →
        p256AffineZ (pairNat r.val) (p256Pow P (wordsNat scalar.val)) ⦄ :=
  WP.spec_mono (p256_scalarmulbase_spec_generated res scalar table) fun _ h P hp hx => h P ⟨hp, hx⟩

/-- `P521_JMIXADD_ALT_SUBROUTINE_CORRECT`,
https://github.com/awslabs/s2n-bignum/blob/aa59eba476b9f08fd1f09b6db5ede656f2f48eb0/arm/proofs/p521_jmixadd_alt.ml#L4838 -/
@[step]
theorem p521_jmixadd_spec (z : Std.Array U64 27#usize) (x : Std.Array U64 27#usize) (y : Std.Array U64 18#usize) :
    low.aarch64.p521_jmixadd.p521_jmixadd z x y ⦃ r =>
      ∀ P Q, p521Represents P x.val → p521Affine Q y.val → P ≠ Q →
        p521Represents (nist.add p521 P Q) r.val ⦄ :=
  WP.spec_mono (p521_jmixadd_spec_generated z x y) fun _ h P Q hp hq hne =>
    h P Q ⟨hp, hq, hne⟩

end rind.aarch64
