module
public import Rind.Armv7.P256Affine
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.armv7.nist

namespace rind.armv7.P256
open P256Base

/-- ARMv7 multiplies in Jacobian coordinates and converts to affine in Rust. -/
@[step]
theorem multiply_spec (h : Runs) (pt : mid.p256.AffineMontPoint) (k : mid.p256.Scalar) (P : P256Point)
    (hP : p256OnCurve P) (hrep : p256Represents2 P (pairNat pt.xy.val)) :
    mid.p256.AffineMontPoint.multiply pt k ⦃ q =>
      ∃ rx ry, p256AffineZ (rx, ry) (p256Pow P (wordsNat k.val)) ∧
        pairNat q.xy.val = (2 ^ 256 * rx % p256, 2 ^ 256 * ry % p256) ⦄ := by
  unfold mid.p256.AffineMontPoint.multiply mid.p256.JacobianMontPoint.multiply
    mid.p256.JacobianMontPoint.zero
  simp only [bind_ok]
  step with from_affine_val pt as ⟨q, hq⟩
  have hr : p256Represents P (tripleNat q.xyz.val) := by
    rw [hq, tripleNat_append _ _ pt.xy.property mid.p256.CURVE_ONE_MONT.property]
    change p256Represents P (_, _, feNat mid.p256.CURVE_ONE_MONT)
    rw [CURVE_ONE_MONT_val]
    exact rep_one _ _ hrep
  have hf : P ≠ none := by rw [← hrep.2.2]; simp
  step with p256_montjscalarmul_spec _ k q.xyz hP hf hr as ⟨r, hr'⟩
  apply as_affine_spec h _ _ hr'
  obtain ⟨X, rfl⟩ := exists_fromM P hP
  rw [p256Pow, rind.spec.nist.pow_fromM]
  exact rind.spec.nist.onCurve_fromM _

end rind.armv7.P256
