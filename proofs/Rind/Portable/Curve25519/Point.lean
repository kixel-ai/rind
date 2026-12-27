module
public import Rind.Portable.Curve25519.Field
public import Rind.Ed25519Points
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.edwards

/-!
# `low::portable::curve25519`'s points

Each point type holds a point of edwards25519 in its own coordinates, and each
formula gives the coordinates of the group's sum.
-/

namespace rind.portable
open low.portable.curve25519

/-- `p` holds `P` in extended coordinates. -/
structure IsExt (p : Extended) (P : Point dF) : Prop where
  x : Tight p.x
  y : Tight p.y
  z : Tight p.z
  t : Tight p.t
  coords : IsExtended P (fe p.x) (fe p.y) (fe p.z) (fe p.t)

/-- `p` holds `P` in projective coordinates, extended ones without `T`. -/
structure IsProj (p : Projective) (P : Point dF) : Prop where
  x : Tight p.x
  y : Tight p.y
  z : Tight p.z
  coords : ∃ T, IsExtended P (fe p.x) (fe p.y) (fe p.z) T

/-- `p` holds `P` in completed coordinates, whose products are extended ones. -/
structure IsComp (p : Completed) (P : Point dF) : Prop where
  x : Loose p.x
  y : Loose p.y
  z : Loose p.z
  t : Loose p.t
  coords : IsExtended P (fe p.x * fe p.t) (fe p.y * fe p.z) (fe p.z * fe p.t) (fe p.x * fe p.y)

/-- `p` holds `P` as `(y + x, y - x, 2dxy)`. -/
structure IsAff (p : Affine) (P : Point dF) : Prop where
  yplusx : Tight p.yplusx
  yminusx : Tight p.yminusx
  xy2d : Tight p.xy2d
  coords : IsCached P (fe p.yminusx) (fe p.yplusx) 2 (fe p.xy2d)

@[step]
theorem identity_spec : IDENTITY ⦃ p => IsExt p 0 ⦄ := by
  unfold IDENTITY
  step as ⟨o, ho, e⟩
  exact ⟨zero_tight, ho, ho, zero_tight, by rw [fe_zero, e]; exact isExtended_zero⟩

@[step]
theorem extended_projective_spec (p : Extended) (P : Point dF) (hp : IsExt p P) :
    Extended.projective p ⦃ r => IsProj r P ⦄ := by
  simp only [Extended.projective, WP.spec_ok]
  exact ⟨hp.x, hp.y, hp.z, _, hp.coords⟩

@[step]
theorem completed_projective_spec (p : Completed) (P : Point dF) (hp : IsComp p P) :
    Completed.projective p ⦃ r => IsProj r P ⦄ := by
  obtain ⟨hx, hy, hz, ht, h⟩ := hp
  unfold Completed.projective
  step as ⟨x, tx, ex⟩
  step as ⟨y, ty, ey⟩
  step as ⟨z, tz, ez⟩
  exact ⟨tx, ty, tz, _, by simpa only [ex, ey, ez] using h⟩

@[step]
theorem completed_extended_spec (p : Completed) (P : Point dF) (hp : IsComp p P) :
    Completed.extended p ⦃ r => IsExt r P ⦄ := by
  obtain ⟨hx, hy, hz, ht, h⟩ := hp
  unfold Completed.extended
  step as ⟨x, tx, ex⟩
  step as ⟨y, ty, ey⟩
  step as ⟨z, tz, ez⟩
  step as ⟨t, tt, et⟩
  exact ⟨tx, ty, tz, tt, by simpa only [ex, ey, ez, et] using h⟩

@[step]
theorem add_affine_spec (p : Extended) (q : Affine) (P Q : Point dF) (hp : IsExt p P) (hq : IsAff q Q) :
    Extended.add_affine p q ⦃ r => IsComp r (P + Q) ⦄ := by
  obtain ⟨hx, hy, hz, ht, h⟩ := hp
  obtain ⟨hyp, hym, hxy, hc⟩ := hq
  have hyp' := hyp.loose
  have hym' := hym.loose
  unfold Extended.add_affine
  step as ⟨s, _, es⟩
  step as ⟨pp, _, epp⟩
  step as ⟨d, _, ed⟩
  step as ⟨mm, _, emm⟩
  step as ⟨t, _, et⟩
  step as ⟨zz, _, ezz⟩
  step as ⟨z2, _, ez2⟩
  step as ⟨x', tx, ex⟩
  step as ⟨y', ty, ey⟩
  step as ⟨z', tz, ez⟩
  step as ⟨t', tt, et'⟩
  refine ⟨tx, ty, tz, tt, ?_⟩
  convert h.add hc using 1 <;>
    simp only [ex, ey, ez, et', ez2, ezz, et, emm, ed, epp, es] <;> ring

/-- Extended coordinates are projective. -/
theorem _root_.rind.spec.IsExtended.scale {P : Point dF} {X Y Z T u : Fp} (hu : u ≠ 0) (h : IsExtended P X Y Z T) :
    IsExtended P (u * X) (u * Y) (u * Z) (u * T) := by
  obtain ⟨hZ, rfl, rfl, rfl⟩ := h
  exact ⟨mul_ne_zero hu hZ, by ring, by ring, by ring⟩

@[step]
theorem double_spec (p : Projective) (P : Point dF) (hp : IsProj p P) :
    low.portable.curve25519.double p ⦃ r => IsComp r (P + P) ⦄ := by
  obtain ⟨hx, hy, hz, T, h⟩ := hp
  unfold low.portable.curve25519.double
  step as ⟨xx, _, exx⟩
  step as ⟨yy, _, eyy⟩
  step as ⟨zz, _, ezz⟩
  step as ⟨zz', _, ezz'⟩
  step as ⟨zz2, _, ezz2⟩
  step as ⟨s', _, es'⟩
  step as ⟨s, _, es⟩
  step as ⟨y', ty, ey⟩
  step as ⟨z', tz, ez⟩
  step as ⟨yc, _, eyc⟩
  step as ⟨x', tx, ex⟩
  step as ⟨zc, _, ezc⟩
  step as ⟨t', tt, et⟩
  refine ⟨tx, ty, tz, tt, ?_⟩
  convert h.double.scale (neg_ne_zero.mpr one_ne_zero) using 1 <;>
    simp only [ex, ey, ez, et, ezc, eyc, es, es', ezz2, ezz', ezz, eyy, exx] <;> ring

end rind.portable
