module
public import Rind.Armv7.Nist.P521.Zero
public import Rind.Armv7.Nist.P521.Complete
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! Both public verification walks keep the sum in Solinas limbs.
An absent value is exactly infinity. A present value always has Z ≠ 0. -/

namespace rind.armv7.nist.P521
open low.generic.limb32
open rind.spec.nist (fromM fromM_add)
set_option exponentiation.threshold 768

def Accumulates (s : Option Triple) (X : p521Curve.Point) : Prop :=
  match s with
  | none => fromM X = none
  | some p => Represents p (fromM X) ∧ fromM X ≠ none

variable {s : Option Triple} {X Y : p521Curve.Point}

theorem infinity : Accumulates none 0 := rfl

theorem Accumulates.is_infinity (h : Accumulates s X) :
    p521.PublicSum.public_is_infinity s ⦃ b => b = true ↔ fromM X = none ⦄ := by
  cases s <;> simp [Accumulates, p521.PublicSum.public_is_infinity, core.option.Option.is_none,
    WP.spec_ok] at h ⊢ <;> tauto

theorem Accumulates.double (h : Accumulates s X) :
    p521.PublicSum.double s ⦃ r => Accumulates r (X + X) ⦄ := by
  cases s with
  | none =>
    have h0 := rind.spec.nist.eq_zero_of_fromM (show fromM X = none from h)
    subst X
    rw [zero_add]
    exact (WP.spec_ok _).mpr infinity
  | some p =>
    obtain ⟨hp, hne⟩ := h
    unfold p521.PublicSum.double
    step with Represents.double hp as ⟨r, hr⟩
    exact ⟨by rwa [← fromM_add], double_finite X hne⟩

/-- Both tests use the same differences as the mixed addition formula.
A nonzero X difference witnesses a nonzero output denominator. -/
theorem Accumulates.add_limbs (h : Accumulates s X) {u v : F} {x y : Fe521}
    (hx : Encoded x u) (hy : Encoded y v) (he : some (u.val, v.val) = fromM Y) :
    p521.PublicSum.add_limbs s x y ⦃ r => Accumulates r (X + Y) ⦄ := by
  cases s with
  | none =>
    have h0 := rind.spec.nist.eq_zero_of_fromM (show fromM X = none from h)
    rw [h0, zero_add]
    unfold p521.PublicSum.add_limbs
    step with fe_bounded p521.ONE (by unfold p521.ONE; decide) as ⟨one, ho⟩
    rw [show wordsNat p521.ONE.val = 1 by unfold p521.ONE; rfl, Nat.cast_one] at ho
    refine ⟨⟨⟨u,v,1⟩, ⟨hx,hy,ho⟩, ?_⟩, by rw [← he]; simp⟩
    simpa [rind.spec.nist.Jacobian.point] using he
  | some p =>
    obtain ⟨⟨a, ha, ea⟩, hne⟩ := h
    have hz : a.z ≠ 0 := by
      rw [← ea] at hne
      simpa [rind.spec.nist.Jacobian.point] using hne
    unfold p521.PublicSum.add_limbs
    step with start_spec ha hx hy as ⟨st, hst⟩
    step with public_zero_spec hst.xd as ⟨b, hb⟩
    split
    · rename_i hn
      have hd : a.z ^ 2 * u - a.x = 0 := by exact hb.mp hn
      step with public_zero_spec hst.yd as ⟨c, hc⟩
      split
      · rename_i hsame
        have hey := (same_affine a u v hz).mpr ⟨hd, hc.mp hsame⟩
        have heq : fromM X = fromM Y := ea.symm.trans (hey.trans he)
        apply WP.spec_mono (Accumulates.double (s := some p) (X := X) ⟨⟨a, ha, ea⟩, hne⟩)
        intro r hr
        cases r <;> simp only [Accumulates, ← fromM_add, ← heq] at hr ⊢ <;> exact hr
      · rename_i hopp
        have hyd : a.z ^ 2 * (a.z * v) - a.y ≠ 0 := mt hc.mpr hopp
        have heq := opposite_affine a u v hz hd hyd
        rw [ea, he, p521Add, fromM_add] at heq
        exact (WP.spec_ok _).mpr heq
    · rename_i hn
      have hd : a.z ^ 2 * u - a.x ≠ 0 := by exact mt hb.mpr hn
      have hdiff := (same_affine _ u v hz).not.mpr (fun h => hd h.1)
      step with finish_spec ha hst as ⟨q, hq⟩
      have heq := XYZ.mix_point _ _ _ hdiff
      rw [rind.spec.nist.Jacobian.mix, ite_eq_right hz, ea, he, p521Add, fromM_add] at heq
      refine ⟨⟨_, hq, heq⟩, ?_⟩
      rw [← heq]
      simp [rind.spec.nist.Jacobian.point, sum, hd, hz]

theorem Accumulates.add (h : Accumulates s X) (p : AffineWords) (hp : p521Affine (fromM Y) p.val) :
    p521.PublicSum.add s p ⦃ r => Accumulates r (X + Y) ⦄ := by
  unfold p521.PublicSum.add
  step with affine_spec p hp as ⟨q, u, v, hu, hv, he⟩
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  rw [← getElem!_pos] at hx hy
  rw [← hx] at hu
  rw [← hy] at hv
  exact h.add_limbs hu hv he

theorem Accumulates.into_words (h : Accumulates s X) :
    p521.PublicSum.into_words s ⦃ r => p521Represents (fromM X) r.val ⦄ := by
  cases s with
  | none =>
    rw [show fromM X = none from h]
    unfold p521.PublicSum.into_words
    rw [WP.spec_ok]
    exact ⟨by decide, by decide, by decide, rfl⟩
  | some p =>
    obtain ⟨⟨a, ha, ea⟩, -⟩ := h
    rw [← ea]
    exact point_spec ha

end rind.armv7.nist.P521
