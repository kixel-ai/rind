import Rind.X86_64.S2nBignum
import Rind.RsaLemmas
open Aeneas Aeneas.Std Result rind.spec

/-! P-521's public MSM uses reduced field coordinates and s2n-bignum's
Jacobian point operations. -/

namespace rind.x86_64.P521

abbrev feNat (fe : mid.p521.FieldElement) := wordsNat fe.val

@[step]
theorem point_x_spec (pt : mid.p521.AffinePoint) :
    mid.p521.AffinePoint.x pt ⦃ fe => feNat fe = wordsNat (pt.xy.val.take 9) ⦄ := by
  unfold mid.p521.AffinePoint.x
  have hl : pt.xy.val.length = 18 := pt.xy.property
  step*
  · simp [mid.p521.AffinePoint.X]
  · simp [mid.p521.AffinePoint.X]
  · rcases r with a | _
    · exact ⟨a, rfl⟩
    · exact absurd (by simp [s_post1, mid.p521.AffinePoint.X]) r_post
  · subst r_post
    obtain ⟨ha, -⟩ := r_post
    simp [feNat, ha, s_post, mid.p521.AffinePoint.X, List.slice]

@[step]
theorem point_y_spec (pt : mid.p521.AffinePoint) :
    mid.p521.AffinePoint.y pt ⦃ fe => feNat fe = wordsNat ((pt.xy.val.drop 9).take 9) ⦄ := by
  unfold mid.p521.AffinePoint.y
  have hl : pt.xy.val.length = 18 := pt.xy.property
  step*
  · simp [mid.p521.AffinePoint.Y]
  · simp [mid.p521.AffinePoint.Y]
  · rcases r with a | _
    · exact ⟨a, rfl⟩
    · exact absurd (by simp [s_post1, mid.p521.AffinePoint.Y]) r_post
  · subst r_post
    obtain ⟨ha, -⟩ := r_post
    simp [feNat, ha, s_post, mid.p521.AffinePoint.Y, List.slice]

@[step]
theorem jac_x_spec (j : mid.p521.JacobianPoint) :
    mid.p521.JacobianPoint.x j ⦃ fe => feNat fe = wordsNat (j.xyz.val.take 9) ⦄ := by
  unfold mid.p521.JacobianPoint.x
  have hl : j.xyz.val.length = 27 := j.xyz.property
  step*
  · simp [mid.p521.JacobianPoint.X]
  · simp [mid.p521.JacobianPoint.X]
  · rcases r with a | _
    · exact ⟨a, rfl⟩
    · exact absurd (by simp [s_post1, mid.p521.JacobianPoint.X]) r_post
  · subst r_post
    obtain ⟨ha, -⟩ := r_post
    simp [feNat, ha, s_post, mid.p521.JacobianPoint.X, List.slice]

@[step]
theorem jac_y_spec (j : mid.p521.JacobianPoint) :
    mid.p521.JacobianPoint.y j ⦃ fe => feNat fe = wordsNat ((j.xyz.val.drop 9).take 9) ⦄ := by
  unfold mid.p521.JacobianPoint.y
  have hl : j.xyz.val.length = 27 := j.xyz.property
  step*
  · simp [mid.p521.JacobianPoint.Y]
  · simp [mid.p521.JacobianPoint.Y]
  · rcases r with a | _
    · exact ⟨a, rfl⟩
    · exact absurd (by simp [s_post1, mid.p521.JacobianPoint.Y]) r_post
  · subst r_post
    obtain ⟨ha, -⟩ := r_post
    simp [feNat, ha, s_post, mid.p521.JacobianPoint.Y, List.slice]

@[step]
theorem jac_z_spec (j : mid.p521.JacobianPoint) :
    mid.p521.JacobianPoint.z j ⦃ fe => feNat fe = wordsNat ((j.xyz.val.drop 18).take 9) ⦄ := by
  unfold mid.p521.JacobianPoint.z
  have hl : j.xyz.val.length = 27 := j.xyz.property
  step*
  · simp [mid.p521.JacobianPoint.Z]
  · simp [mid.p521.JacobianPoint.Z]
  · rcases r with a | _
    · exact ⟨a, rfl⟩
    · exact absurd (by simp [s_post1, mid.p521.JacobianPoint.Z]) r_post
  · subst r_post
    obtain ⟨ha, -⟩ := r_post
    simp [feNat, ha, s_post, mid.p521.JacobianPoint.Z, List.slice]

@[step]
theorem mul_spec (_hr : Runs) (a b : mid.p521.FieldElement) (ha : feNat a < p521) (hb : feNat b < p521) :
    mid.p521.FieldElement.mul a b ⦃ r => feNat r = (feNat a * feNat b) % p521 ⦄ := by
  unfold mid.p521.FieldElement.mul mid.p521.FieldElement.Insts.CoreDefaultDefault.default
  step*
  exact a_post ha hb

@[step]
theorem sqr_spec (_hr : Runs) (a : mid.p521.FieldElement) (ha : feNat a < p521) :
    mid.p521.FieldElement.sqr a ⦃ r => feNat r = (feNat a ^ 2) % p521 ⦄ := by
  unfold mid.p521.FieldElement.sqr mid.p521.FieldElement.Insts.CoreDefaultDefault.default
  step*
  exact a_post ha

@[step]
theorem negate_spec (_hr : Runs) (a : mid.p521.FieldElement) (ha : feNat a < p521) :
    mid.p521.FieldElement.negate a ⦃ r => feNat r = (p521 - feNat a) % p521 ⦄ := by
  unfold mid.p521.FieldElement.negate mid.p521.FieldElement.Insts.CoreDefaultDefault.default
  step*
  exact a_post ha

@[step]
theorem double_spec (_hr : Runs) (pt : mid.p521.JacobianPoint) (P : nist.Point)
    (h : p521Jacobian P pt.xyz.val) :
    mid.p521.JacobianPoint.double pt ⦃ r => p521Jacobian (nist.add p521 P P) r.xyz.val ⦄ := by
  unfold mid.p521.JacobianPoint.double mid.p521.JacobianPoint.infinity
  step*
  exact a_post P h

@[step]
theorem add_affine_ne_spec (_hr : Runs) (pt : mid.p521.JacobianPoint) (p : mid.p521.AffinePoint)
    (P Q : nist.Point) (hP : p521Jacobian P pt.xyz.val) (hQ : p521Affine Q p.xy.val) (hne : P ≠ Q) :
    mid.p521.JacobianPoint.add_affine pt p ⦃ r => p521Jacobian (nist.add p521 P Q) r.xyz.val ⦄ := by
  unfold mid.p521.JacobianPoint.add_affine mid.p521.JacobianPoint.infinity
  step*
  exact a_post P Q hP hQ hne

end rind.x86_64.P521
