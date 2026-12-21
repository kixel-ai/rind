module
public import Rind.X86_64.P256Field
public import Rind.P256Multiples
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.nist

/-! Jacobian to affine conversion, including the all-zero encoding of
infinity. The x86 backend uses it after generator multiplication and ARMv7 after
variable-base multiplication. -/

namespace rind.x86_64.P256Base
open P256

/-! ## Points -/

/-- A number's value as a field element in Montgomery form: it times 2⁻²⁵⁶. -/
abbrev dec (x : Nat) : ZMod p256 := (p256RInv : ZMod p256) * x

theorem R_mul_RInv : ((2 ^ 256 : Nat) : ZMod p256) * (p256RInv : ZMod p256) = 1 := by
  have := congrArg (fun n : Nat => (n : ZMod p256)) p256RInv_spec.2
  simpa only [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_one] using this

theorem RInv_ne_zero : (p256RInv : ZMod p256) ≠ 0 := fun h => by
  have := R_mul_RInv; rw [h, mul_zero] at this; exact zero_ne_one this

theorem cast_mod_p (x : Nat) : ((x % p256 : Nat) : ZMod p256) = x := ZMod.natCast_mod _ _

/-- Numbers below p are equal when their values are. -/
theorem eq_of_dec (x y : Nat) (hx : x < p256) (hy : y < p256) : x = y ↔ dec x = dec y := by
  constructor
  · intro h; rw [h]
  · intro h
    have h' : (x : ZMod p256) = y := mul_left_cancel₀ RInv_ne_zero h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h'
    exact h'

theorem dec_mont_mul (a b : Nat) : dec (p256RInv * a * b % p256) = dec a * dec b := by
  simp only [dec, cast_mod_p, Nat.cast_mul]; ring

theorem dec_mont_sqr (a : Nat) : dec (p256RInv * a ^ 2 % p256) = dec a ^ 2 := by
  simp only [dec, cast_mod_p, Nat.cast_mul, Nat.cast_pow]; ring

theorem val_dec (x : Nat) : p256RInv * x % p256 = (dec x).val := by
  rw [dec, ← Nat.cast_mul, ZMod.val_natCast]

theorem ofJacobian_dec (x y z : Nat) :
    p256OfJacobian (p256RInv * x % p256) (p256RInv * y % p256) (p256RInv * z % p256) =
      if dec z = 0 then none
      else some ((dec x * (dec z ^ 2)⁻¹).val, (dec y * (dec z ^ 3)⁻¹).val) := by
  unfold p256OfJacobian
  simp only [val_dec, ZMod.natCast_val, ZMod.cast_id', id, ZMod.val_eq_zero]

theorem CURVE_ONE_MONT_val : feNat mid.p256.CURVE_ONE_MONT = 2 ^ 256 % p256 := by
  simp only [feNat, mid.p256.CURVE_ONE_MONT, Array.make, wordsNat, p256]; decide

theorem dec_one : dec (2 ^ 256 % p256) = 1 := by
  rw [dec, cast_mod_p, mul_comm]; exact R_mul_RInv

theorem tripleNat_append (a b : List U64) (ha : a.length = 8) (hb : b.length = 4) :
    tripleNat (a ++ b) = ((pairNat a).1, (pairNat a).2, wordsNat b) := by
  simp [tripleNat, pairNat, List.take_append, List.drop_append, ha, hb, List.take_of_length_le]

/-- A pair of coordinates represents the point their values name. -/
theorem rep2_dec (P : P256Point) (xy : Nat × Nat) (h : p256Represents2 P xy) :
    xy.1 < p256 ∧ xy.2 < p256 ∧ P = some ((dec xy.1).val, (dec xy.2).val) := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨h1, h2, by rw [← h3, val_dec, val_dec]⟩

/-- An affine point with a z of one in Montgomery form is the same point. -/
theorem rep_one (P : P256Point) (xy : Nat × Nat) (h : p256Represents2 P xy) :
    p256Represents P (xy.1, xy.2, 2 ^ 256 % p256) := by
  obtain ⟨h1, h2, rfl⟩ := rep2_dec P _ h
  refine ⟨h1, h2, Nat.mod_lt _ p256_pos, ?_⟩
  simp only
  rw [ofJacobian_dec, dec_one]
  simp

theorem rep_none_z (t : Nat × Nat × Nat) (h : p256Represents none t) : t.2.2 = 0 := by
  obtain ⟨-, -, hz, hP⟩ := h
  rw [ofJacobian_dec] at hP
  split_ifs at hP with h0
  · exact (eq_of_dec _ 0 hz p256_pos).mpr (by rw [h0]; simp)

theorem rep_some_z (P : P256Point) (t : Nat × Nat × Nat) (h : p256Represents P t) (hne : P ≠ none) :
    t.2.2 ≠ 0 := by
  obtain ⟨-, -, -, hP⟩ := h
  intro hz
  apply hne
  rw [← hP, hz]
  simp [p256OfJacobian]

theorem rep_zero : p256Represents none (0, 0, 0) := by
  refine ⟨p256_pos, p256_pos, p256_pos, ?_⟩
  simp [p256OfJacobian]

theorem rep2_neg (P : P256Point) (x y : Nat) (h : p256Represents2 P (x, y)) :
    p256Represents2 (p256Neg P) (x, (p256 - y) % p256) := by
  obtain ⟨hx, hy, rfl⟩ := h
  refine ⟨hx, Nat.mod_lt _ p256_pos, ?_⟩
  simp only [p256Neg, nist.neg, Option.some.injEq, Prod.mk.injEq, true_and]
  have h1 : (((p256 - y % p256) % p256 : Nat) : ZMod p256) = -(y : ZMod p256) := nist.natCast_neg_mod y
  have h2 : (((p256 - p256RInv * y % p256 % p256) % p256 : Nat) : ZMod p256) = -((p256RInv * y : Nat) : ZMod p256) :=
    by rw [Nat.mod_mod]; exact nist.natCast_neg_mod _
  simp only at hy h1
  rw [Nat.mod_eq_of_lt hy] at h1
  have L : p256RInv * ((p256 - y) % p256) % p256 = ((p256RInv * ((p256 - y) % p256) : Nat) : ZMod p256).val :=
    (ZMod.val_natCast _ _).symm
  have R : (p256 - p256RInv * y % p256 % p256) % p256 =
      (((p256 - p256RInv * y % p256 % p256) % p256 : Nat) : ZMod p256).val :=
    (ZMod.val_cast_of_lt (Nat.mod_lt _ p256_pos)).symm
  rw [L, R, h2, Nat.cast_mul, h1]
  push_cast; ring_nf

theorem jac_x_spec (pt : mid.p256.JacobianMontPoint) :
    mid.p256.JacobianMontPoint.x pt ⦃ fe => fe.val = (pt.xyz.val.drop 0).take 4 ⦄ := by
  unfold mid.p256.JacobianMontPoint.x
  have hl : (pt.xyz.val).length = 12 := pt.xyz.property
  step*
  · simp [mid.p256.JacobianMontPoint.X]
  · simp [mid.p256.JacobianMontPoint.X]
  · rcases r with a | _
    · exact ⟨a, rfl⟩
    · exact absurd (by simp [s_post1, mid.p256.JacobianMontPoint.X]) r_post
  · subst r_post
    obtain ⟨ha, -⟩ := r_post
    simp [ha, s_post, mid.p256.JacobianMontPoint.X, List.slice]

theorem jac_y_spec (pt : mid.p256.JacobianMontPoint) :
    mid.p256.JacobianMontPoint.y pt ⦃ fe => fe.val = (pt.xyz.val.drop 4).take 4 ⦄ := by
  unfold mid.p256.JacobianMontPoint.y
  have hl : (pt.xyz.val).length = 12 := pt.xyz.property
  step*
  · simp [mid.p256.JacobianMontPoint.Y]
  · simp [mid.p256.JacobianMontPoint.Y]
  · rcases r with a | _
    · exact ⟨a, rfl⟩
    · exact absurd (by simp [s_post1, mid.p256.JacobianMontPoint.Y]) r_post
  · subst r_post
    obtain ⟨ha, -⟩ := r_post
    simp [ha, s_post, mid.p256.JacobianMontPoint.Y, List.slice]

theorem jac_z_spec (pt : mid.p256.JacobianMontPoint) :
    mid.p256.JacobianMontPoint.z pt ⦃ fe => fe.val = (pt.xyz.val.drop 8).take 4 ⦄ := by
  unfold mid.p256.JacobianMontPoint.z
  have hl : (pt.xyz.val).length = 12 := pt.xyz.property
  step*
  · simp [mid.p256.JacobianMontPoint.Z]
  · simp [mid.p256.JacobianMontPoint.Z]
  · rcases r with a | _
    · exact ⟨a, rfl⟩
    · exact absurd (by simp [s_post1, mid.p256.JacobianMontPoint.Z]) r_post
  · subst r_post
    obtain ⟨ha, -⟩ := r_post
    simp [ha, s_post, mid.p256.JacobianMontPoint.Z, List.slice]

theorem from_affine_val (p : mid.p256.AffineMontPoint) :
    mid.p256.JacobianMontPoint.from_affine p ⦃ pt => pt.xyz.val = p.xy.val ++ mid.p256.CURVE_ONE_MONT.val ⦄ := by
  unfold mid.p256.JacobianMontPoint.from_affine core.default.DefaultArray.default
  have hl : (p.xy.val).length = 8 := p.xy.property
  step*
  · simp [mid.p256.JacobianMontPoint.XY]
  · simp [mid.p256.JacobianMontPoint.XY]
  · simp [s_post1, s1_post, mid.p256.JacobianMontPoint.XY, hl]
  · simp [mid.p256.JacobianMontPoint.Z]
  · simp [mid.p256.JacobianMontPoint.Z]
  · simp [s3_post1, s4_post, mid.p256.JacobianMontPoint.Z, mid.p256.CURVE_ONE_MONT, Array.make]
  · rw [s3_post2, s5_post, s4_post, s2_post, s_post2, s1_post]
    simp only [mid.p256.JacobianMontPoint.XY, mid.p256.JacobianMontPoint.Z, Array.val_to_slice]
    generalize p.xy.val = l at hl ⊢
    match l, hl with
    | [a, b, c, d, e, f, g, h], _ =>
      simp [Array.repeat, mid.p256.CURVE_ONE_MONT, Array.make, List.setSlice!]

/-! ## Affine conversion -/

theorem fe_inv_spec (a : mid.p256.FieldElement) :
    mid.p256.FieldElement.inv a ⦃ r => feNat r < p256 ∧
      (feNat a % p256 = 0 → feNat r = 0) ∧ (feNat a % p256 ≠ 0 → feNat a * feNat r % p256 = 1) ⦄ := by
  unfold mid.p256.FieldElement.inv mid.p256.FieldElement.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step*

/-- A finite point's Jacobian coordinates, as their values: z is nonzero and
the point is (x/z², y/z³). -/
theorem rep_some (P : P256Point) (t : Nat × Nat × Nat) (h : p256Represents P t) (hne : P ≠ none) :
    t.1 < p256 ∧ t.2.1 < p256 ∧ t.2.2 < p256 ∧ dec t.2.2 ≠ 0 ∧
      P = some ((dec t.1 * (dec t.2.2 ^ 2)⁻¹).val, (dec t.2.1 * (dec t.2.2 ^ 3)⁻¹).val) := by
  obtain ⟨hX, hY, hZ, hP⟩ := h
  rw [ofJacobian_dec] at hP
  have hZ0 : dec t.2.2 ≠ 0 := fun h0 => by
    rw [ite_eq_left_iff.mpr (fun h => absurd h0 h)] at hP; exact hne hP.symm
  rw [ite_eq_right_iff.mpr (fun h => absurd h hZ0)] at hP
  exact ⟨hX, hY, hZ, hZ0, hP.symm⟩

theorem as_affine_by_spec (_hr : Runs) (pt : mid.p256.JacobianMontPoint) (P : P256Point)
    (h : p256Represents P (tripleNat pt.xyz.val)) (hne : P ≠ none)
    (zi : mid.p256.FieldElement) (hzi : feNat zi < p256)
    (hinv : dec (feNat zi) = (dec (tripleNat pt.xyz.val).2.2)⁻¹) :
    mid.p256.JacobianMontPoint.as_affine_by pt zi ⦃ a => p256Represents2 P (pairNat a.xy.val) ⦄ := by
  obtain ⟨hX, hY, hZ, hZ0, rfl⟩ := rep_some P _ h hne
  have hlt : ∀ x, x % p256 < p256 := fun x => Nat.mod_lt _ p256_pos
  unfold mid.p256.JacobianMontPoint.as_affine_by
  step with mont_sqr_spec _hr zi hzi as ⟨z2, hz2⟩
  step with mont_mul_spec _hr z2 zi (by rw [hz2]; exact hlt _) hzi as ⟨z3, hz3⟩
  step with jac_x_spec pt as ⟨fx, hfx⟩
  have hfxX : feNat fx = (tripleNat pt.xyz.val).1 := by simp [tripleNat, feNat, hfx]
  step with mont_mul_spec _hr fx z2 (by rw [hfxX]; exact hX) (by rw [hz2]; exact hlt _) as ⟨x, hx⟩
  step with jac_y_spec pt as ⟨fy, hfy⟩
  have hfyY : feNat fy = (tripleNat pt.xyz.val).2.1 := by simp [tripleNat, feNat, hfy]
  step with mont_mul_spec _hr fy z3 (by rw [hfyY]; exact hY) (by rw [hz3]; exact hlt _) as ⟨y, hy⟩
  step as ⟨a, ha⟩
  rw [ha, pairNat_append _ _ x.property y.property]
  refine ⟨by rw [show wordsNat x.val = feNat x from rfl, hx]; exact hlt _,
    by rw [show wordsNat y.val = feNat y from rfl, hy]; exact hlt _, ?_⟩
  rw [show wordsNat x.val = feNat x from rfl, show wordsNat y.val = feNat y from rfl, val_dec, val_dec, hx, hy,
    dec_mont_mul, dec_mont_mul, hz3, hz2, dec_mont_mul, dec_mont_sqr, hinv, hfxX, hfyY]
  congr 3 <;> field_simp

/-- With a zero inverse, infinity's, `as_affine_by` gives zeros. -/
theorem as_affine_by_zero (_hr : Runs) (pt : mid.p256.JacobianMontPoint) (hX : (tripleNat pt.xyz.val).1 < p256)
    (hY : (tripleNat pt.xyz.val).2.1 < p256) (zi : mid.p256.FieldElement) (hzi : feNat zi = 0) :
    mid.p256.JacobianMontPoint.as_affine_by pt zi ⦃ a => pairNat a.xy.val = (0, 0) ⦄ := by
  unfold mid.p256.JacobianMontPoint.as_affine_by
  have hz : feNat zi < p256 := by rw [hzi]; exact p256_pos
  step with mont_sqr_spec _hr zi hz as ⟨z2, hz2⟩
  have hz2' : feNat z2 = 0 := by rw [hz2, hzi]; simp
  step with mont_mul_spec _hr z2 zi (by rw [hz2']; exact p256_pos) hz as ⟨z3, hz3⟩
  have hz3' : feNat z3 = 0 := by rw [hz3, hzi]; simp
  step with jac_x_spec pt as ⟨fx, hfx⟩
  have hfxX : feNat fx = (tripleNat pt.xyz.val).1 := by simp [tripleNat, feNat, hfx]
  step with mont_mul_spec _hr fx z2 (by rw [hfxX]; exact hX) (by rw [hz2']; exact p256_pos) as ⟨x, hx⟩
  step with jac_y_spec pt as ⟨fy, hfy⟩
  have hfyY : feNat fy = (tripleNat pt.xyz.val).2.1 := by simp [tripleNat, feNat, hfy]
  step with mont_mul_spec _hr fy z3 (by rw [hfyY]; exact hY) (by rw [hz3']; exact p256_pos) as ⟨y, hy⟩
  step as ⟨a, ha⟩
  rw [ha, pairNat_append _ _ x.property y.property]
  rw [show wordsNat x.val = feNat x from rfl, show wordsNat y.val = feNat y from rfl, hx, hy, hz2', hz3']
  simp

theorem tomont_rinv (x : Nat) (hx : x < p256) : 2 ^ 256 * (p256RInv * x % p256) % p256 = x := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.mul_assoc, Nat.mul_mod, p256RInv_spec.2, one_mul,
    Nat.mod_mod, Nat.mod_eq_of_lt hx]

theorem as_affine_spec (_hr : Runs) (jac : mid.p256.JacobianMontPoint) (P : P256Point)
    (hjac : p256Represents P (tripleNat jac.xyz.val)) (hc : p256OnCurve P) :
    mid.p256.JacobianMontPoint.as_affine jac ⦃ q =>
      ∃ rx ry, p256AffineZ (rx, ry) P ∧
        pairNat q.xy.val = (2 ^ 256 * rx % p256, 2 ^ 256 * ry % p256) ⦄ := by
  unfold mid.p256.JacobianMontPoint.as_affine
  step with jac_z_spec jac as ⟨fz, hfz⟩
  have hzf : feNat fz = (tripleNat jac.xyz.val).2.2 := by simp [tripleNat, feNat, hfz]
  obtain ⟨hX, hY, hZ, -⟩ := id hjac
  step with demont_spec _hr fz (by rw [hzf]; exact hZ) as ⟨fz1, hfz1⟩
  step with fe_inv_spec fz1 as ⟨fz2, hlt2, h0, h1⟩
  step with as_mont_spec _hr fz2 as ⟨fz3, hfz3⟩
  by_cases hP0 : P = none
  · rw [hP0] at hjac
    have hz0 : (tripleNat jac.xyz.val).2.2 = 0 := rep_none_z _ hjac
    have e1 : feNat fz1 = 0 := by rw [hfz1, hzf, hz0]; simp
    have e2 : feNat fz2 = 0 := h0 (by rw [e1]; simp)
    have e3 : feNat fz3 = 0 := by rw [hfz3, e2]; simp
    apply WP.spec_mono (as_affine_by_zero _hr jac hX hY fz3 e3)
    intro q hq
    refine ⟨0, 0, ?_, ?_⟩
    · rw [hP0]; simp [p256AffineZ]
    · rw [hq]; simp
  · obtain ⟨-, -, -, hZ0, -⟩ := rep_some _ _ hjac hP0
    have hfz1d : ((feNat fz1 : Nat) : ZMod p256) = dec (tripleNat jac.xyz.val).2.2 := by
      rw [hfz1, cast_mod_p, Nat.cast_mul, hzf]
    have hne : feNat fz1 % p256 ≠ 0 := by
      intro h
      apply hZ0
      rw [← hfz1d, ← cast_mod_p (feNat fz1), h, Nat.cast_zero]
    have hm : (feNat fz1 : ZMod p256) * (feNat fz2 : ZMod p256) = 1 := by
      have := congrArg (fun n : Nat => (n : ZMod p256)) (h1 hne)
      simpa only [Nat.cast_mul, ZMod.natCast_mod, Nat.cast_one] using this
    have hfz2 : (feNat fz2 : ZMod p256) = (feNat fz1 : ZMod p256)⁻¹ := eq_inv_of_mul_eq_one_right hm
    have hinv : dec (feNat fz3) = (dec (tripleNat jac.xyz.val).2.2)⁻¹ := by
      show (p256RInv : ZMod p256) * ((feNat fz3 : Nat) : ZMod p256) = _
      rw [hfz3, cast_mod_p, Nat.cast_mul, ← mul_assoc, mul_comm (p256RInv : ZMod p256), R_mul_RInv, one_mul,
        hfz2, hfz1d]
    apply WP.spec_mono (as_affine_by_spec _hr jac _ hjac hP0 fz3 (by rw [hfz3]; exact Nat.mod_lt _ p256_pos) hinv)
    intro q hq
    obtain ⟨hq1, hq2, hq3⟩ := hq
    refine ⟨p256RInv * (pairNat q.xy.val).1 % p256, p256RInv * (pairNat q.xy.val).2 % p256, ?_, ?_⟩
    · unfold p256AffineZ
      split_ifs with h00
      · exfalso
        simp only at h00
        rw [← hq3, h00.1, h00.2] at hc
        exact not_onCurve_zero hc
      · rw [← hq3, Nat.mod_mod, Nat.mod_mod]
    · rw [tomont_rinv _ hq1, tomont_rinv _ hq2]

end rind.x86_64.P256Base
