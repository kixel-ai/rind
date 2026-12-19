module
public import Rind.Armv7.Nist.Group
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! Connect the three arrays of eight limbs to the contiguous 64-bit
coordinates used by the shared NIST model. -/

namespace rind.armv7.nist
open low.generic.limb32

abbrev PointWords := Std.Array U64 12#usize
abbrev AffineWords := Std.Array U64 8#usize

theorem fes_spec (m : Usize) {w : Usize} (x : Std.Array U64 w) (hw : w.val = 4 * m.val) :
    p256.fes m x ⦃ r => ∀ k < m.val,
      eval256 r.val[k]! = wordsNat ((x.val.drop (4 * k)).take 4) ⦄ := by
  unfold p256.fes
  step as ⟨i, hi⟩
  have he : w = i := UScalar.eq_of_val_eq (by omega)
  have heq : (w = i) = True := eq_true he
  simp only [heq, massert, ite_true, bind_ok]
  apply rind.from_fn_spec m m.val rfl _ x (fun k v => eval256 v = wordsNat ((x.val.drop (4 * k)).take 4))
  intro j hj
  simp only [p256.fes.closure.Insts.CoreOpsFunctionFnMutTupleUsizefiat_p256_montgomery_domain_field_element.call_mut,
    p256.fe]
  step as ⟨o, ho⟩
  step as ⟨a, ha⟩
  step as ⟨o1, ho1⟩
  step as ⟨b, hb⟩
  step as ⟨o2, ho2⟩
  step as ⟨c, hc⟩
  step as ⟨o3, ho3⟩
  step as ⟨d, hd⟩
  step as ⟨l, hl⟩
  rw [hl, ha, hb, hc, hd]
  congr 1
  apply List.ext_getElem (by simp [Array.make]; omega)
  intro k hk _
  have hlim : k < 4 := by simpa using hk
  interval_cases k <;> simp [Array.make, ho1, ho2, ho3, ho]

theorem point_spec (p : Triple) :
    p256.point p ⦃ r => tripleNat r.val =
      (eval256 p.val[0]!, eval256 p.val[1]!, eval256 p.val[2]!) ⦄ := by
  unfold p256.point
  step*
  rw [s6_post2, s3_post2, s_post2, s8_post, s7_post, s5_post, s4_post, s2_post, s1_post,
    Array.val_to_slice, Array.val_to_slice, Array.val_to_slice]
  rw [← getElem!_pos] at fpmdfe_post fpmdfe1_post fpmdfe2_post
  rw [← fpmdfe_post, ← fpmdfe1_post, ← fpmdfe2_post, ← a_post, ← a1_post, ← a2_post]
  have ha : a.val.length = 4 := a.property
  have hb : a1.val.length = 4 := a1.property
  have hc : a2.val.length = 4 := a2.property
  generalize a.val = x at ha ⊢
  generalize a1.val = y at hb ⊢
  generalize a2.val = z at hc ⊢
  match x, ha, y, hb, z, hc with
  | [_,_,_,_], _, [_,_,_,_], _, [_,_,_,_], _ => rfl

private theorem decode {x : Limbs} {n : Nat} (he : eval256 x = n) (hb : n < p256) :
    Encoded x ((p256RInv : F) * (n : F)) := by
  refine ⟨he ▸ hb, ?_⟩
  rw [he, ← mul_assoc, mul_comm _ (p256RInv : F), Encoded.cancel pInv, one_mul]

theorem coords_spec (p : PointWords) {P : P256Point} (hp : p256Represents P (tripleNat p.val)) :
    p256.coords p ⦃ r => ∃ a, Holds r a ∧ a.point = P ⦄ := by
  apply WP.spec_mono (fes_spec 3#usize p rfl)
  intro r h
  obtain ⟨hx, hy, hz, he⟩ := hp
  refine ⟨⟨_, _, _⟩, ⟨decode (h 0 (by decide)) hx, decode (h 1 (by decide)) hy,
    decode (h 2 (by decide)) hz⟩, ?_⟩
  rw [← XYZ.point_eq]
  simpa only [tripleNat, Nat.mul_zero, List.drop_zero, Nat.mul_one, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod, Nat.mul_mod_mod] using he

theorem affine_spec (p : AffineWords) {P : P256Point} (hp : p256Represents2 P (pairNat p.val)) :
    p256.fes 2#usize p ⦃ r => ∃ x y : F,
      Encoded r.val[0]! x ∧ Encoded r.val[1]! y ∧ some (x.val, y.val) = P ⦄ := by
  apply WP.spec_mono (fes_spec 2#usize p rfl)
  intro r h
  obtain ⟨hx, hy, he⟩ := hp
  refine ⟨_, _, decode (h 0 (by decide)) hx, decode (h 1 (by decide)) hy, ?_⟩
  simpa only [pairNat, Nat.mul_zero, List.drop_zero, Nat.mul_one, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod, Nat.mul_mod_mod] using he

theorem Holds.represents {p : Triple} {a : XYZ} (h : Holds p a) :
    p256Represents a.point (eval256 p.val[0]!, eval256 p.val[1]!, eval256 p.val[2]!) := by
  refine ⟨h.x.bound, h.y.bound, h.z.bound, ?_⟩
  simp only [h.x.decoded pInv, h.y.decoded pInv, h.z.decoded pInv, XYZ.point_eq]

theorem p256_montjdouble_spec (z x : PointWords) {P : P256Point} (hx : p256Represents P (tripleNat x.val)) :
    p256.p256_montjdouble z x ⦃ r => p256Represents (p256Add P P) (tripleNat r.val) ⦄ := by
  unfold p256.p256_montjdouble
  step with coords_spec x hx as ⟨p, a, ha, he⟩
  subst P
  step with jdouble_spec ha as ⟨q, hq⟩
  step with point_spec q as ⟨r, hr⟩
  rw [hr, ← XYZ.double_point]
  exact hq.represents

theorem p256_montjadd_spec (z x y : PointWords) {P Q : P256Point} (hx : p256Represents P (tripleNat x.val))
    (hy : p256Represents Q (tripleNat y.val)) :
    p256.p256_montjadd z x y ⦃ r => (P = Q → Q = none) → p256Represents (p256Add P Q) (tripleNat r.val) ⦄ := by
  unfold p256.p256_montjadd
  step with coords_spec x hx as ⟨p, a, ha, he⟩
  subst P
  step with coords_spec y hy as ⟨q, b, hb, he'⟩
  subst Q
  step with jadd_spec ha hb as ⟨s, hs⟩
  step with point_spec s as ⟨r, hr⟩
  rename_i h
  rw [hr, ← XYZ.add_point _ _ h]
  exact hs.represents

theorem p256_montjmixadd_spec (z x : PointWords) (y : AffineWords) {P Q : P256Point}
    (hx : p256Represents P (tripleNat x.val)) (hy : p256Represents2 Q (pairNat y.val)) :
    p256.p256_montjmixadd z x y ⦃ r =>
      (P ≠ Q → p256Represents (p256Add P Q) (tripleNat r.val)) ∧
      (P = Q ∨ P = p256Neg Q → (tripleNat r.val).2.2 = 0) ⦄ := by
  unfold p256.p256_montjmixadd
  step with coords_spec x hx as ⟨p, a, ha, he⟩
  subst P
  step with affine_spec y hy as ⟨q, u, v, hu, hv, he'⟩
  subst Q
  step with jmixadd_spec ha hu hv as ⟨s, hs⟩
  step with point_spec s as ⟨r, hr⟩
  constructor
  · intro h
    rw [hr, ← XYZ.mix_point _ _ _ h]
    exact hs.represents
  · intro h
    rw [hr]
    apply hs.z.zero_iff.mpr
    by_cases hz : a.z = 0
    · simp [rind.spec.nist.Jacobian.point, hz, p256Neg, rind.spec.nist.neg] at h
    have he : a.x / a.z ^ 2 = u := by
      simp only [rind.spec.nist.Jacobian.point, ite_eq_right hz, p256Neg, rind.spec.nist.neg, Option.some.injEq,
        Prod.mk.injEq, (ZMod.val_injective p256).eq_iff] at h
      exact h.elim And.left And.left
    simp [rind.spec.nist.Jacobian.mix, hz, sum, (div_eq_iff (pow_ne_zero 2 hz)).mp he, mul_comm u]

end rind.armv7.nist
