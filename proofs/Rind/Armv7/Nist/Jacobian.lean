module
public import Rind.Armv7.Nist.Encoded
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! The formulas on the internal, three-coordinate representation.
Addition computes a zero Z for equal finite affine X coordinates, including
the equal-point case handled separately by public addition. -/

namespace rind.armv7.nist
open low.generic.limb32

abbrev F := ZMod p256
abbrev Triple := Std.Array Limbs 3#usize
abbrev Pair := Std.Array Limbs 2#usize

structure XYZ where
  x : F
  y : F
  z : F

structure Holds (p : Triple) (t : XYZ) : Prop where
  x : Encoded p.val[0]! t.x
  y : Encoded p.val[1]! t.y
  z : Encoded p.val[2]! t.z

theorem Encoded.zero_iff {x : Limbs} {a : F} (h : Encoded x a) : eval256 x = 0 ↔ a = 0 := by
  rw [← ZMod.val_natCast_of_lt h.bound, h.val, ZMod.val_eq_zero, mul_eq_zero]
  have hn : (2 : F) ^ 256 ≠ 0 := by
    intro hz
    have hc := Encoded.cancel pInv
    rw [hz, mul_zero] at hc
    exact zero_ne_one hc
  simp [hn]

theorem fe_nonzero {x : Limbs} {a : F} (h : Encoded x a) :
    p256.nonzero x ⦃ r => r.val = if a = 0 then 0 else 1 ⦄ := by
  apply WP.spec_mono (nonzero_spec x h.bound)
  intro r hr
  simpa only [h.zero_iff] using hr

theorem select_spec (f : U8) (x y : Limbs) (hf : f.val ≤ 1) :
    p256.select f x y ⦃ r => r = if f.val = 0 then x else y ⦄ := by
  unfold p256.select
  step with select_words_spec f x y hf as ⟨r, hr⟩
  exact hr

theorem select_point_spec (f : U8) (x y : Triple) (hf : f.val ≤ 1) :
    p256.select_point f x y ⦃ r => r = if f.val = 0 then x else y ⦄ := by
  unfold p256.select_point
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

/-- The common addition formula in a shared projective scale. -/
def sum (u v s t z : F) : XYZ :=
  let d := v - u
  let h := t - s
  let x := h ^ 2 - d ^ 2 * u - d ^ 2 * v
  ⟨x, h * (d ^ 2 * u - x) - (d ^ 2 * v - d ^ 2 * u) * s, d * z⟩

def XYZ.mix (p : XYZ) (u v : F) : XYZ :=
  if p.z = 0 then ⟨u, v, 1⟩ else sum p.x (p.z ^ 2 * u) p.y (p.z ^ 2 * (p.z * v)) p.z

def XYZ.add (p q : XYZ) : XYZ :=
  let r := sum (q.z ^ 2 * p.x) (p.z ^ 2 * q.x) (q.z ^ 2 * (q.z * p.y)) (p.z ^ 2 * (p.z * q.y)) (p.z * q.z)
  if p.z = 0 then (if q.z = 0 then r else q) else (if q.z = 0 then p else r)

set_option maxHeartbeats 1000000 in
theorem jdouble_spec {p : Triple} {a : XYZ} (hp : Holds p a) :
    p256.jdouble p ⦃ r => Holds r a.double ⦄ := by
  unfold p256.jdouble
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

set_option maxHeartbeats 1000000 in
theorem jmixadd_spec {p : Triple} {q : Pair} {a : XYZ} {u v : F} (hp : Holds p a)
    (hu : Encoded q.val[0]! u) (hv : Encoded q.val[1]! v) :
    p256.jmixadd p q ⦃ r => Holds r (a.mix u v) ⦄ := by
  unfold p256.jmixadd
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
  have ex2 := hu
  rw [← getElem!_pos] at hx2
  rw [← hx2] at ex2
  step as ⟨y2, hy2⟩
  have ey2 := hv
  rw [← getElem!_pos] at hy2
  rw [← hy2] at ey2
  step with fe_sqr ez1 as ⟨z1sq, ez1sq⟩
  step with fe_mul ez1 ey2 as ⟨fpmdfe, efpmdfe⟩
  step with fe_mul ez1sq efpmdfe as ⟨y2a, ey2a⟩
  step with fe_mul ez1sq ex2 as ⟨x2a, ex2a⟩
  step with fe_sub ex2a ex1 as ⟨xd, exd⟩
  step with fe_sub ey2a ey1 as ⟨yd, eyd⟩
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
  step with fiat_p256_set_one_spec _ as ⟨one, hone⟩
  have h1 : Encoded one (1 : F) := by
    refine ⟨by rw [hone]; exact Nat.mod_lt _ p256_prime.pos, ?_⟩
    rw [hone, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat, mul_one]
  step with fe_nonzero ez1 as ⟨f, hf⟩
  have hb : f.val ≤ 1 := by rw [hf]; split <;> decide
  step with select_spec f x2 x3 hb as ⟨rx, hdx⟩
  step with select_spec f y2 y3 hb as ⟨ry, hdy⟩
  step with select_spec f one z3 hb as ⟨rz, hdz⟩
  rw [hdx, hdy, hdz, hf, XYZ.mix]
  split
  · exact ⟨ex2, ey2, h1⟩
  · exact ⟨ex3, ey3, ez3⟩

/-- Both equal and opposite affine inputs have the same X coordinate.
The return value's Z is then the canonical zero, as public addition tests. -/
theorem jmixadd_zero {p : Triple} {q : Pair} {a : XYZ} {u v : F} (hp : Holds p a)
    (hu : Encoded q.val[0]! u) (hv : Encoded q.val[1]! v)
    (hz : a.z ≠ 0) (hx : a.x = a.z ^ 2 * u) :
    p256.jmixadd p q ⦃ r => eval256 r.val[2]! = 0 ⦄ := by
  apply WP.spec_mono (jmixadd_spec hp hu hv)
  intro r hr
  rw [hr.z.zero_iff]
  simp [XYZ.mix, hz, sum, hx]

private theorem choose (f g : U8) (x y z : Limbs) (hf : f.val ≤ 1) (hg : g.val ≤ 1) :
    p256.jadd.closure.Insts.CoreOpsFunctionFnTupleShared4fiat_p256_montgomery_domain_field_elementShared5fiat_p256_montgomery_domain_field_elementShared6fiat_p256_montgomery_domain_field_elementfiat_p256_montgomery_domain_field_element.call
      (g, f) (x, y, z) ⦃ r => r =
        if f.val = 0 then (if g.val = 0 then z else y) else (if g.val = 0 then x else z) ⦄ := by
  unfold p256.jadd.closure.Insts.CoreOpsFunctionFnTupleShared4fiat_p256_montgomery_domain_field_elementShared5fiat_p256_montgomery_domain_field_elementShared6fiat_p256_montgomery_domain_field_elementfiat_p256_montgomery_domain_field_element.call
  step with select_spec g x z hg as ⟨a, ha⟩
  step with select_spec g z y hg as ⟨b, hb⟩
  rw [← ha, ← hb]
  exact select_spec f b a hf

set_option maxHeartbeats 1000000 in
theorem jadd_spec {p q : Triple} {a b : XYZ} (hp : Holds p a) (hq : Holds q b) :
    p256.jadd p q ⦃ r => Holds r (a.add b) ⦄ := by
  unfold p256.jadd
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
  step with fe_nonzero ez1 as ⟨f, hf⟩
  step with fe_nonzero ez2 as ⟨g, hg⟩
  have hf' : f.val ≤ 1 := by rw [hf]; split <;> decide
  have hg' : g.val ≤ 1 := by rw [hg]; split <;> decide
  step with choose f g x1 x2 x3 hf' hg' as ⟨rx, hdx⟩
  step with choose f g y1 y2 y3 hf' hg' as ⟨ry, hdy⟩
  step with choose f g z1 z2 z3 hf' hg' as ⟨rz, hdz⟩
  rw [hdx, hdy, hdz, hf, hg, XYZ.add]
  rw [mul_assoc _ a.z b.z] at ez3
  by_cases ha : a.z = 0 <;> by_cases hb : b.z = 0 <;> simp only [ha, hb, ↓reduceIte, one_ne_zero]
  · subst_vars
    simp only [ha, hb] at ex3 ey3 ez3
    exact ⟨ex3, ey3, ez3⟩
  · exact ⟨ex2, ey2, ez2⟩
  · exact ⟨ex1, ey1, ez1⟩
  · exact ⟨ex3, ey3, ez3⟩

end rind.armv7.nist
