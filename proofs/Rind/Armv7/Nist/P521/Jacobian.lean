module
public import Rind.Armv7.Nist.P521.Field
public import Rind.NistJacobian
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! The formulas on the internal, three-coordinate representation.
Addition computes a zero Z for equal finite affine X coordinates, including
the equal-point case handled separately by public addition. -/

namespace rind.armv7.nist.P521
open low.generic.limb32

abbrev F := ZMod p521
abbrev Triple := Std.Array Fe521 3#usize
abbrev Pair := Std.Array Fe521 2#usize

abbrev XYZ := rind.spec.nist.Jacobian p521
export rind.spec.nist.Jacobian (sum)

structure Holds (p : Triple) (t : XYZ) : Prop where
  x : Encoded p.val[0]! t.x
  y : Encoded p.val[1]! t.y
  z : Encoded p.val[2]! t.z

theorem select_point_spec (f : U8) (x y : Triple) (hf : f.val ≤ 1) :
    p521.select_point f x y ⦃ r => r = if f.val = 0 then x else y ⦄ := by
  unfold p521.select_point
  step as ⟨x0, hx0⟩
  step as ⟨x1, hx1⟩
  step as ⟨x2, hx2⟩
  step as ⟨y0, hy0⟩
  step as ⟨y1, hy1⟩
  step as ⟨y2, hy2⟩
  step with select_spec f x0 y0 hf as ⟨r0, h0⟩
  step with select_spec f x1 y1 hf as ⟨r1, h1⟩
  step with select_spec f x2 y2 hf as ⟨r2, h2⟩
  have rebuild (p : Triple) : Array.make 3#usize [p.val[0]!, p.val[1]!, p.val[2]!] = p := by
    apply Std.Array.ext
    have h : p.val.length = 3 := p.property
    change [p.val[0]!, p.val[1]!, p.val[2]!] = p.val
    generalize p.val = l at h ⊢
    match l, h with | [_, _, _], _ => rfl
  rw [h0, h1, h2, hx0, hx1, hx2, hy0, hy1, hy2]
  split <;> simpa only [← getElem!_pos] using rebuild _

/-- The a = −3 doubling formula, including Z = 0 and Y = 0. -/
def XYZ.double (p : XYZ) : XYZ :=
  let s := 4 * p.x * p.y ^ 2
  let m := 3 * (p.x ^ 2 - p.z ^ 4)
  let x := m ^ 2 - 2 * s
  ⟨x, m * (s - x) - 8 * p.y ^ 4, 2 * p.y * p.z⟩

/-- The raw formula, before the caller selects around infinity. -/
def XYZ.add (p q : XYZ) : XYZ :=
  sum (q.z ^ 2 * p.x) (p.z ^ 2 * q.x) (q.z ^ 2 * (q.z * p.y)) (p.z ^ 2 * (p.z * q.y)) (p.z * q.z)

set_option maxHeartbeats 1000000 in
theorem jdouble_spec {p : Triple} {a : XYZ} (hp : Holds p a) :
    p521.jdouble p ⦃ r => Holds r a.double ⦄ := by
  unfold p521.jdouble
  step as ⟨x, hx⟩
  have ex := hp.x
  rw [← getElem!_pos] at hx
  rw [← hx] at ex
  step as ⟨y, hy⟩
  have ey := hp.y
  rw [← getElem!_pos] at hy
  rw [← hy] at ey
  step as ⟨z, hz⟩
  have ez := hp.z
  rw [← getElem!_pos] at hz
  rw [← hz] at ez
  step with fe_sqr ez as ⟨z2, ez2⟩
  step with fe_sqr ey as ⟨y2, ey2⟩
  step with fe_add ex ez2 as ⟨fpmdfe, efpmdfe⟩
  step with fe_sub ex ez2 as ⟨fpmdfe1, efpmdfe1⟩
  step with fe_mul efpmdfe efpmdfe1 as ⟨x2p, ex2p⟩
  step with fe_sqr ex2p as ⟨x4p, ex4p⟩
  step with fe_mul ex ey2 as ⟨xy2, exy2⟩
  step with fe_sqr ey2 as ⟨y4, ey4⟩
  step with fe_double exy2 as ⟨fpmdfe2, efpmdfe2⟩
  step with fe_double efpmdfe2 as ⟨xy2_4, exy2_4⟩
  step with fe_double ex4p as ⟨fpmdfe3, efpmdfe3⟩
  step with fe_double efpmdfe3 as ⟨fpmdfe4, efpmdfe4⟩
  step with fe_double efpmdfe4 as ⟨x4p_8, ex4p_8⟩
  step with fe_double exy2_4 as ⟨fpmdfe5, efpmdfe5⟩
  step with fe_add exy2_4 efpmdfe5 as ⟨fpmdfe6, efpmdfe6⟩
  step with fe_add ex4p_8 ex4p as ⟨fpmdfe7, efpmdfe7⟩
  step with fe_sub efpmdfe6 efpmdfe7 as ⟨d, ed⟩
  step with fe_add ey ez as ⟨fpmdfe8, efpmdfe8⟩
  step with fe_sqr efpmdfe8 as ⟨fpmdfe9, efpmdfe9⟩
  step with fe_sub efpmdfe9 ez2 as ⟨fpmdfe10, efpmdfe10⟩
  step with fe_sub efpmdfe10 ey2 as ⟨z3, ez3⟩
  step with fe_sub exy2_4 ed as ⟨x3, ex3⟩
  step with fe_mul ed ex2p as ⟨dx2, edx2⟩
  step with fe_double ey4 as ⟨fpmdfe11, efpmdfe11⟩
  step with fe_double efpmdfe11 as ⟨fpmdfe12, efpmdfe12⟩
  step with fe_double efpmdfe12 as ⟨y4_8, ey4_8⟩
  step with fe_double edx2 as ⟨fpmdfe13, efpmdfe13⟩
  step with fe_add efpmdfe13 edx2 as ⟨fpmdfe14, efpmdfe14⟩
  step with fe_sub efpmdfe14 ey4_8 as ⟨y3, ey3⟩
  refine ⟨?_, ?_, ?_⟩
  · convert ex3 using 1 <;> first | rfl | (simp only [XYZ.double]; ring)
  · convert ey3 using 1 <;> first | rfl | (simp only [XYZ.double]; ring)
  · convert ez3 using 1 <;> first | rfl | (simp only [XYZ.double]; ring)

/-- The public verification path tests these same differences before
choosing addition, doubling or infinity. -/
structure Started (s : p521.MixAddStart) (a : XYZ) (u v : F) : Prop where
  x2a : Encoded s.x2a (a.z ^ 2 * u)
  xd : Encoded s.xd (a.z ^ 2 * u - a.x)
  yd : Encoded s.yd (a.z ^ 2 * (a.z * v) - a.y)

variable {p : Triple} {a : XYZ} {x2 y2 : Fe521} {u v : F}

theorem start_spec (hp : Holds p a) (ex2 : Encoded x2 u) (ey2 : Encoded y2 v) :
    p521.jmixadd_start p x2 y2 ⦃ s => Started s a u v ⦄ := by
  unfold p521.jmixadd_start
  step as ⟨x1, hx1⟩
  have ex1 := hp.x
  rw [← getElem!_pos] at hx1
  rw [← hx1] at ex1
  step as ⟨y1, hy1⟩
  have ey1 := hp.y
  rw [← getElem!_pos] at hy1
  rw [← hy1] at ey1
  step as ⟨z1, hz1⟩
  have ez1 := hp.z
  rw [← getElem!_pos] at hz1
  rw [← hz1] at ez1
  step with fe_sqr ez1 as ⟨z1sq, ez1sq⟩
  step with fe_mul ez1 ey2 as ⟨fpmdfe, efpmdfe⟩
  step with fe_mul ez1sq efpmdfe as ⟨y2a, ey2a⟩
  step with fe_mul ez1sq ex2 as ⟨x2a, ex2a⟩
  step with fe_sub ex2a ex1 as ⟨xd, exd⟩
  step with fe_sub ey2a ey1 as ⟨yd, eyd⟩
  exact ⟨ex2a, exd, eyd⟩

theorem finish_spec {s : p521.MixAddStart} (hp : Holds p a) (hs : Started s a u v) :
    p521.jmixadd_finish p s ⦃ r =>
      Holds r (sum a.x (a.z ^ 2 * u) a.y (a.z ^ 2 * (a.z * v)) a.z) ⦄ := by
  unfold p521.jmixadd_finish
  have ex2a := hs.x2a
  have exd := hs.xd
  have eyd := hs.yd
  step as ⟨x1, hx1⟩
  have ex1 := hp.x
  rw [← getElem!_pos] at hx1
  rw [← hx1] at ex1
  step as ⟨y1, hy1⟩
  have ey1 := hp.y
  rw [← getElem!_pos] at hy1
  rw [← hy1] at ey1
  step as ⟨z1, hz1⟩
  have ez1 := hp.z
  rw [← getElem!_pos] at hz1
  rw [← hz1] at ez1
  step with fe_sqr exd as ⟨zz, ezz⟩
  step with fe_sqr eyd as ⟨ww, eww⟩
  step with fe_mul ezz ex1 as ⟨zzx1, ezzx1⟩
  step with fe_mul ezz ex2a as ⟨zzx2, ezzx2⟩
  step with fe_sub eww ezzx1 as ⟨fpmdfe1, efpmdfe1⟩
  step with fe_sub efpmdfe1 ezzx2 as ⟨x3, ex3⟩
  step with fe_sub ezzx2 ezzx1 as ⟨fpmdfe2, efpmdfe2⟩
  step with fe_mul efpmdfe2 ey1 as ⟨t1, et1⟩
  step with fe_sub ezzx1 ex3 as ⟨fpmdfe3, efpmdfe3⟩
  step with fe_mul eyd efpmdfe3 as ⟨fpmdfe4, efpmdfe4⟩
  step with fe_sub efpmdfe4 et1 as ⟨y3, ey3⟩
  step with fe_mul exd ez1 as ⟨z3, ez3⟩
  exact ⟨ex3, ey3, ez3⟩

theorem jmixadd_spec (hp : Holds p a) (ex2 : Encoded x2 u) (ey2 : Encoded y2 v)
    (hz : a.z ≠ 0) :
    p521.jmixadd p x2 y2 ⦃ r => Holds r (a.mix u v) ⦄ := by
  unfold p521.jmixadd
  step with start_spec hp ex2 ey2 as ⟨s, hs⟩
  rw [rind.spec.nist.Jacobian.mix, ite_eq_right hz]
  exact finish_spec hp hs

set_option maxHeartbeats 1000000 in
theorem jadd_spec {p q : Triple} {a b : XYZ} (hp : Holds p a) (hq : Holds q b) :
    p521.jadd p q ⦃ r => Holds r (a.add b) ⦄ := by
  unfold p521.jadd
  step as ⟨x1, hx1⟩
  have ex1 := hp.x
  rw [← getElem!_pos] at hx1
  rw [← hx1] at ex1
  step as ⟨y1, hy1⟩
  have ey1 := hp.y
  rw [← getElem!_pos] at hy1
  rw [← hy1] at ey1
  step as ⟨z1, hz1⟩
  have ez1 := hp.z
  rw [← getElem!_pos] at hz1
  rw [← hz1] at ez1
  step as ⟨x2, hx2⟩
  have ex2 := hq.x
  rw [← getElem!_pos] at hx2
  rw [← hx2] at ex2
  step as ⟨y2, hy2⟩
  have ey2 := hq.y
  rw [← getElem!_pos] at hy2
  rw [← hy2] at ey2
  step as ⟨z2, hz2⟩
  have ez2 := hq.z
  rw [← getElem!_pos] at hz2
  rw [← hz2] at ez2
  step with fe_sqr ez1 as ⟨z1sq, ez1sq⟩
  step with fe_sqr ez2 as ⟨z2sq, ez2sq⟩
  step with fe_mul ez2 ey1 as ⟨fpmdfe, efpmdfe⟩
  step with fe_mul ez2sq efpmdfe as ⟨y1a, ey1a⟩
  step with fe_mul ez1 ey2 as ⟨fpmdfe1, efpmdfe1⟩
  step with fe_mul ez1sq efpmdfe1 as ⟨y2a, ey2a⟩
  step with fe_mul ez2sq ex1 as ⟨x1a, ex1a⟩
  step with fe_mul ez1sq ex2 as ⟨x2a, ex2a⟩
  step with fe_sub ex2a ex1a as ⟨xd, exd⟩
  step with fe_sub ey2a ey1a as ⟨yd, eyd⟩
  step with fe_sqr exd as ⟨zz, ezz⟩
  step with fe_sqr eyd as ⟨ww, eww⟩
  step with fe_mul ezz ex1a as ⟨zzx1, ezzx1⟩
  step with fe_mul ezz ex2a as ⟨zzx2, ezzx2⟩
  step with fe_sub eww ezzx1 as ⟨fpmdfe2, efpmdfe2⟩
  step with fe_sub efpmdfe2 ezzx2 as ⟨x3, ex3⟩
  step with fe_sub ezzx2 ezzx1 as ⟨fpmdfe3, efpmdfe3⟩
  step with fe_mul efpmdfe3 ey1a as ⟨t1, et1⟩
  step with fe_sub ezzx1 ex3 as ⟨fpmdfe4, efpmdfe4⟩
  step with fe_mul eyd efpmdfe4 as ⟨fpmdfe5, efpmdfe5⟩
  step with fe_sub efpmdfe5 et1 as ⟨y3, ey3⟩
  step with fe_mul exd ez1 as ⟨fpmdfe6, efpmdfe6⟩
  step with fe_mul efpmdfe6 ez2 as ⟨z3, ez3⟩
  rw [mul_assoc _ a.z b.z] at ez3
  exact ⟨ex3, ey3, ez3⟩

end rind.armv7.nist.P521
