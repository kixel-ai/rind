module
public import Rind.Armv7.Nist.P521.Operations
public import Rind.Armv7.Nist.P521.Group
public import Rind.Armv7.Nist.P384.Row
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! Pack each coordinate as nine little-endian words. All three internal
coordinates have tight bounds, including the Z of a point at infinity. -/

namespace rind.armv7.nist.P521
open low.generic.limb32
set_option exponentiation.threshold 768

abbrev PointWords := Std.Array U64 27#usize
abbrev AffineWords := Std.Array U64 18#usize

/-- The affine comb rows have the same width as P-384's Jacobian rows. -/
theorem select_row (z : AffineWords) (t : Slice U64) (d : U8) (ht : t.length = 288) :
    p521.bignum_aff_point_select_p521 z t d ⦃ r =>
      r.val = if 1 ≤ d.val ∧ d.val ≤ 16 then (t.val.drop (18 * (d.val - 1))).take 18
        else List.replicate 18 0#u64 ⦄ :=
  P384.bignum_jac_point_select_p384_spec z t d ht

theorem fes_spec (m : Usize) {w : Usize} (x : Std.Array U64 w) (hw : w.val = 9 * m.val) :
    p521.fes m x ⦃ r => ∀ k < m.val,
      Encoded r.val[k]! ((wordsNat ((x.val.drop (9 * k)).take 9) % 2 ^ 521 : Nat) : F) ⦄ := by
  unfold p521.fes
  step as ⟨i, hi⟩
  have he : w = i := UScalar.eq_of_val_eq (by omega)
  have heq : (w = i) = True := eq_true he
  simp only [heq, massert, ite_true, bind_ok]
  apply rind.from_fn_spec m m.val rfl _ x
    (fun k v => Encoded v ((wordsNat ((x.val.drop (9 * k)).take 9) % 2 ^ 521 : Nat) : F))
  intro j hj
  simp only [p521.fes.closure.Insts.CoreOpsFunctionFnMutTupleUsizefiat_p521_tight_field_element.call_mut]
  step as ⟨o0, ho0⟩
  step as ⟨a0, ha0⟩
  step as ⟨o1, ho1⟩
  step as ⟨a1, ha1⟩
  step as ⟨o2, ho2⟩
  step as ⟨a2, ha2⟩
  step as ⟨o3, ho3⟩
  step as ⟨a3, ha3⟩
  step as ⟨o4, ho4⟩
  step as ⟨a4, ha4⟩
  step as ⟨o5, ho5⟩
  step as ⟨a5, ha5⟩
  step as ⟨o6, ho6⟩
  step as ⟨a6, ha6⟩
  step as ⟨o7, ho7⟩
  step as ⟨a7, ha7⟩
  step as ⟨o8, ho8⟩
  step as ⟨a8, ha8⟩
  step with fe_spec _ as ⟨v, hv⟩
  have hl : (Array.make 9#usize [a0,a1,a2,a3,a4,a5,a6,a7,a8]).val =
      (x.val.drop (9 * j.val)).take 9 := by
    rw [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8]
    apply List.ext_getElem (by simp [Array.make]; omega)
    intro k hk _
    have hlim : k < 9 := by simpa using hk
    interval_cases k <;> simp [Array.make, ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho0]
  rwa [hl] at hv

/-- The two decoders always produce tight coordinates. The public
representation only constrains their value when the input was reduced. -/
def coord (l : List U64) (i : Nat) : F :=
  (wordsNat ((l.drop (9 * i)).take 9) % 2 ^ 521 : Nat)

def decoded (p : PointWords) : XYZ := ⟨coord p.val 0, coord p.val 1, coord p.val 2⟩

theorem coords_spec (p : PointWords) :
    p521.coords p ⦃ r => Holds r (decoded p) ⦄ := by
  apply WP.spec_mono (fes_spec 3#usize p rfl)
  exact fun _ h => ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide)⟩

private theorem coord_val (n : Nat) (h : n < p521) :
    ((n % 2 ^ 521 : Nat) : F).val = n := by
  rw [Nat.mod_eq_of_lt (show n < 2 ^ 521 by unfold p521 at h; omega), ZMod.val_natCast_of_lt h]

theorem decoded_point {p : PointWords} {P : rind.spec.nist.Point} (hp : p521Represents P p.val) :
    (decoded p).point = P := by
  obtain ⟨hx, hy, hz, he⟩ := hp
  rw [← XYZ.point_eq]
  simpa only [decoded, coord, Nat.mul_zero, List.drop_zero, Nat.mul_one, show 9 * 2 = 18 by decide,
    coord_val _ hx, coord_val _ hy, coord_val _ hz] using he

theorem decoded_affine {p : AffineWords} {P : rind.spec.nist.Point} (hp : p521Affine P p.val) :
    some ((coord p.val 0).val, (coord p.val 1).val) = P := by
  obtain ⟨hx, hy, he⟩ := hp
  simpa only [coord, Nat.mul_zero, List.drop_zero, Nat.mul_one, coord_val _ hx, coord_val _ hy] using he

theorem affine_spec (p : AffineWords) {P : rind.spec.nist.Point} (hp : p521Affine P p.val) :
    p521.fes 2#usize p ⦃ r => ∃ x y : F,
      Encoded r.val[0]! x ∧ Encoded r.val[1]! y ∧ some (x.val, y.val) = P ⦄ := by
  apply WP.spec_mono (fes_spec 2#usize p rfl)
  exact fun _ h => ⟨_, _, h 0 (by decide), h 1 (by decide), decoded_affine hp⟩

theorem point_spec {p : Triple} {a : XYZ} (hp : Holds p a) :
    p521.point p ⦃ r => p521Represents a.point r.val ⦄ := by
  unfold p521.point
  have hx := hp.x
  have hy := hp.y
  have hz := hp.z
  step as ⟨s, _, _, _, hs''⟩
  step as ⟨x, ex⟩
  rw [← getElem!_pos] at ex
  rw [← ex] at hx
  step with words_spec hx as ⟨u, hu⟩
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  step as ⟨s3, _, _, _, hs3''⟩
  step as ⟨y, ey⟩
  rw [← getElem!_pos] at ey
  rw [← ey] at hy
  step with words_spec hy as ⟨v, hv⟩
  step as ⟨s4, hs4⟩
  step as ⟨s5, hs5⟩
  step as ⟨s6, _, _, _, hs6''⟩
  step as ⟨z, ez⟩
  rw [← getElem!_pos] at ez
  rw [← ez] at hz
  step with words_spec hz as ⟨w, hw⟩
  step as ⟨s7, hs7⟩
  step as ⟨s8, hs8⟩
  rw [hs6'', hs3'', hs'', hs8, hs7, hs5, hs4, hs2, hs1,
    Array.val_to_slice, Array.val_to_slice, Array.val_to_slice]
  have hu' : u.val.length = 9 := u.property
  have hv' : v.val.length = 9 := v.property
  have hw' : w.val.length = 9 := w.property
  simp only [p521Represents, List.setSlice!, List.length_take, List.length_drop, Array.repeat_val,
    List.take_replicate, List.drop_replicate, hu', hv', hw', List.length_append, List.length_replicate]
  simp [List.take_append, List.drop_append, hu', hv',
    List.take_of_length_le (show u.val.length ≤ 18 by simp),
    List.take_of_length_le (show u.val.length ≤ 9 by simp),
    List.take_of_length_le (show v.val.length ≤ 9 by simp),
    List.take_of_length_le (show w.val.length ≤ 9 by simp), hu, hv, hw, ZMod.val_lt, XYZ.point_eq]

@[step]
theorem double_spec (z x : PointWords) :
    p521.p521_jdouble z x ⦃ r => ∀ P, p521Represents P x.val → p521Represents (p521Add P P) r.val ⦄ := by
  unfold p521.p521_jdouble
  step with coords_spec x as ⟨p, ha⟩
  step with jdouble_spec ha as ⟨q, hq⟩
  apply WP.spec_mono (point_spec hq)
  intro r hr P hx
  rwa [XYZ.double_point, decoded_point hx] at hr

theorem add_spec_points (z x y : PointWords) {P Q : rind.spec.nist.Point}
    (hx : p521Represents P x.val) (hy : p521Represents Q y.val)
    (hp : P ≠ none) (hq : Q ≠ none) (hne : P ≠ Q) :
    p521.p521_jadd z x y ⦃ r => p521Represents (p521Add P Q) r.val ⦄ := by
  unfold p521.p521_jadd
  step with coords_spec x as ⟨p, ha⟩
  step with coords_spec y as ⟨q, hb⟩
  rw [← decoded_point hx] at hp hne ⊢
  rw [← decoded_point hy] at hq hne ⊢
  step with jadd_spec ha hb as ⟨s, hs⟩
  rw [← XYZ.add_point _ _ (by simpa [rind.spec.nist.Jacobian.point] using hp)
    (by simpa [rind.spec.nist.Jacobian.point] using hq) hne]
  exact point_spec hs

/-- The fixed-base code computes the mixed sum before testing the digit
and the accumulator. Even a zero row must run to completion. -/
@[step]
theorem mix_spec (z x : PointWords) (y : AffineWords) :
    p521.p521_jmixadd z x y ⦃ r => ∀ P Q, p521Represents P x.val → p521Affine Q y.val →
      P ≠ none → P ≠ Q → p521Represents (p521Add P Q) r.val ⦄ := by
  unfold p521.p521_jmixadd
  step with fes_spec 2#usize y rfl as ⟨q, hq⟩
  have hu := hq 0 (by decide)
  have hv := hq 1 (by decide)
  step as ⟨qx, hqx⟩
  step as ⟨qy, hqy⟩
  rw [← getElem!_pos] at hqx hqy
  rw [← hqx] at hu
  rw [← hqy] at hv
  step with coords_spec x as ⟨p, ha⟩
  unfold p521.jmixadd
  step with start_spec ha hu hv as ⟨s, hs⟩
  step with finish_spec ha hs as ⟨t, ht⟩
  apply WP.spec_mono (point_spec ht)
  intro r hr P Q hx hy hp hne
  rw [← decoded_point hx] at hp hne ⊢
  rw [← decoded_affine hy] at hne ⊢
  have hz : (decoded x).z ≠ 0 := by simpa [rind.spec.nist.Jacobian.point] using hp
  rw [← XYZ.mix_point _ _ _ hne, rind.spec.nist.Jacobian.mix, ite_eq_right hz]
  exact hr

end rind.armv7.nist.P521
