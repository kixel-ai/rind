module
public import Rind.X86_64.Nist.Funs
public import Rind.X86_64.S2nNist
public import Rind.X86_64.Naf
public import Rind.X86_64.NistField
public import Rind.RsaLemmas
public import Rind.P521Group
import Rind.Slice
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.x86_64.nist
open rind.x86_64.Naf (nafVal nafDigit nafVal_drop naf_bounded_spec)

-- COPY-BEGIN assembly
/-!
# P-521's point operations

`mid::p521`'s point operations over s2n-bignum's point routines, which hold
reduced coordinates rather than Montgomery forms: `Field.as_affine_spec`
normalizes Jacobian coordinates, and `public_add_affine` compares the points
before it adds, so it is P-521's addition for any two points.
`Rind.X86_64.P521Ecdsa`'s verification builds on them.
-/
-- COPY-END assembly
/- COPY-BEGIN armv7
/-!
# P-521 point operations

The field proof normalizes the Jacobian result of multiplication. Public
addition stays in field limbs through both verification walks.
-/
COPY-END armv7 -/
namespace rind.x86_64.P521

-- Jacobian and affine coordinates are fixed-length slices.
attribute [local step] try_from_copy_ok

/-! ## Affine coordinates

`Field.as_affine_spec` normalizes a point's Jacobian coordinates, as
`JacobianPoint::as_affine` does after a scalar multiplication. -/

namespace Field

theorem jac_x_spec (pt : mid.p521.JacobianPoint) :
    mid.p521.JacobianPoint.x pt ⦃ fe => fe.val = (pt.xyz.val.drop 0).take 9 ⦄ := by
  unfold mid.p521.JacobianPoint.x
  have hl : pt.xyz.val.length = 27 := pt.xyz.property
  step* <;> simp_all [mid.p521.JacobianPoint.X, List.slice, Slice.length]

theorem jac_y_spec (pt : mid.p521.JacobianPoint) :
    mid.p521.JacobianPoint.y pt ⦃ fe => fe.val = (pt.xyz.val.drop 9).take 9 ⦄ := by
  unfold mid.p521.JacobianPoint.y
  have hl : pt.xyz.val.length = 27 := pt.xyz.property
  step* <;> simp_all [mid.p521.JacobianPoint.Y, List.slice, Slice.length]

theorem jac_z_spec (pt : mid.p521.JacobianPoint) :
    mid.p521.JacobianPoint.z pt ⦃ fe => fe.val = (pt.xyz.val.drop 18).take 9 ⦄ := by
  unfold mid.p521.JacobianPoint.z
  have hl : pt.xyz.val.length = 27 := pt.xyz.property
  step* <;> simp_all [mid.p521.JacobianPoint.Z, List.slice, Slice.length]


private theorem affine_xy (x y : mid.p521.FieldElement) :
    mid.p521.AffinePoint.from_xy x y ⦃ pt => pt.xy.val = x.val ++ y.val ⦄ := by
  unfold mid.p521.AffinePoint.from_xy mid.p521.AffinePoint.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index]
  step*
  · simp [mid.p521.AffinePoint.X]
  · simp [mid.p521.AffinePoint.X]
  · simp [s_post1, mid.p521.AffinePoint.X]
  · simp [mid.p521.AffinePoint.Y]
  · simp [mid.p521.AffinePoint.Y]
  · simp [s3_post1, mid.p521.AffinePoint.Y]
  · have hx : (x.val).length = 9 := x.property
    have hy : (y.val).length = 9 := y.property
    rw [s3_post2, s5_post, s2_post, s_post2]
    have h8 : (Array.repeat 18#usize core.default.DefaultU64.default).val =
        [] ++ List.replicate 9 core.default.DefaultU64.default ++
          List.replicate 9 core.default.DefaultU64.default := by
      simp [Array.repeat]
    simp only [mid.p521.AffinePoint.X, mid.p521.AffinePoint.Y, Array.val_to_slice, h8]
    rw [show (0#usize).val = ([] : List U64).length by simp,
      setSlice!_append _ _ _ _ (by simp [hx]), List.nil_append,
      show (9#usize).val = x.val.length by simp [hx],
      ← List.append_nil (x.val ++ List.replicate 9 _), setSlice!_append _ _ _ _ (by simp [hy])]
    simp

private theorem invert (z : ZMod p521) : mid.p521.FieldElement.inv (repr z) = ok (repr z⁻¹) := by
  apply result_limbArray
  unfold mid.p521.FieldElement.inv mid.p521.FieldElement.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step as ⟨r, hr⟩
  simp only [value] at hr
  exact (hr z.val_lt).trans (nist.inv_val z)

/-- Normalize the three reduced Jacobian coordinates to affine coordinates. -/
theorem affine (h : Runs) (x y z : ZMod p521) (hz : z ≠ 0) (pt : mid.p521.JacobianPoint)
    (bytes : pt.xyz.val = (repr x).val ++ (repr y).val ++ (repr z).val) :
    mid.p521.JacobianPoint.as_affine pt ⦃ out => out.xy.val =
      (repr (x / z^2)).val ++ (repr (y / z^3)).val ⦄ := by
  unfold mid.p521.JacobianPoint.as_affine mid.p521.JacobianPoint.as_affine_by
  step with jac_z_spec pt as ⟨az, haz⟩
  have ez : az = repr z := by
    apply Std.Array.ext
    simpa [bytes, List.drop_append, List.take_of_length_le] using haz
  rw [ez]
  simp only [invert, bind_ok, sqr h, mul h]
  step with jac_x_spec pt as ⟨ax, hax⟩
  have ex : ax = repr x := by
    apply Std.Array.ext
    simpa [bytes, List.drop_append, List.take_of_length_le] using hax
  simp only [ex, mul h, bind_ok]
  step with jac_y_spec pt as ⟨ay, hay⟩
  have ey : ay = repr y := by
    apply Std.Array.ext
    simpa [bytes, List.drop_append, List.take_of_length_le] using hay
  simp only [ey, mul h, bind_ok]
  apply WP.spec_mono (affine_xy _ _)
  intro out eq
  rw [eq]
  have xx : x * z⁻¹ ^ 2 = x / z^2 := by simp [div_eq_mul_inv]
  have yy : y * (z⁻¹ ^ 2 * z⁻¹) = y / z^3 := by simp [div_eq_mul_inv, pow_succ, mul_assoc]
  rw [xx, yy]

private theorem affine_coordinates (h : Runs) (x y z : ZMod p521) (pt : mid.p521.JacobianPoint)
    (bytes : pt.xyz.val = (repr x).val ++ (repr y).val ++ (repr z).val) :
    mid.p521.JacobianPoint.as_affine pt ⦃ out => out.xy.val =
      (repr (x / z^2)).val ++ (repr (y / z^3)).val ⦄ := by
  by_cases hz : z = 0
  · subst z
    unfold mid.p521.JacobianPoint.as_affine mid.p521.JacobianPoint.as_affine_by
    step with jac_z_spec pt as ⟨az, haz⟩
    have ez : az = repr 0 := by
      apply Std.Array.ext
      simpa [bytes, List.drop_append, List.take_of_length_le] using haz
    simp only [ez, invert, inv_zero, bind_ok, sqr h, mul h, zero_mul,
      zero_pow (by decide : 2 ≠ 0)]
    step with jac_x_spec pt as ⟨ax, hax⟩
    have ex : ax = repr x := by
      apply Std.Array.ext
      simpa [bytes, List.take_of_length_le] using hax
    simp only [ex, mul h, mul_zero, bind_ok]
    step with jac_y_spec pt as ⟨ay, hay⟩
    have ey : ay = repr y := by
      apply Std.Array.ext
      simpa [bytes, List.drop_append, List.take_of_length_le] using hay
    simp only [ey, mul h, mul_zero, bind_ok, div_zero, zero_pow (by decide : 3 ≠ 0)]
    exact affine_xy _ _
  · exact affine h x y z hz pt bytes

private theorem repr_words (w : List U64) (hlen : w.length = 9) (hw : wordsNat w < p521) :
    (repr (wordsNat w : ZMod p521)).val = w := by
  apply rsa.wordsNat_inj _ _ (by simp [hlen])
  rw [value, ZMod.val_natCast_of_lt hw]

/-- Normalize reduced Jacobian coordinates to the corresponding affine coordinates.
At infinity, where the input's Z coordinate is zero, the operation returns (0, 0). -/
@[step]
theorem as_affine_spec (h : Runs) (pt : mid.p521.JacobianPoint) (P : nist.Point)
    (hrep : p521Represents P pt.xyz.val) :
    mid.p521.JacobianPoint.as_affine pt ⦃ out =>
      let x := wordsNat (out.xy.val.take 9)
      let y := wordsNat ((out.xy.val.drop 9).take 9)
      x < p521 ∧ y < p521 ∧ (x, y) = P.getD (0, 0) ⦄ := by
  let X := pt.xyz.val.take 9
  let Y := (pt.xyz.val.drop 9).take 9
  let Z := (pt.xyz.val.drop 18).take 9
  have hlen : pt.xyz.val.length = 27 := pt.xyz.property
  obtain ⟨hX, hY, hZ, hP⟩ := hrep
  change wordsNat X < p521 at hX
  change wordsNat Y < p521 at hY
  change wordsNat Z < p521 at hZ
  change nist.ofJacobian p521 (wordsNat X) (wordsNat Y) (wordsNat Z) = P at hP
  have bytes : pt.xyz.val =
      (repr (wordsNat X)).val ++ (repr (wordsNat Y)).val ++ (repr (wordsNat Z)).val := by
    rw [repr_words X (by simp [X, hlen]) hX, repr_words Y (by simp [Y, hlen]) hY,
      repr_words Z (by simp [Z, hlen]) hZ]
    have tail : Z = (pt.xyz.val.drop 9).drop 9 := by
      simp [Z, List.drop_drop, hlen, List.take_of_length_le]
    rw [tail, List.append_assoc]
    change pt.xyz.val = pt.xyz.val.take 9 ++
      ((pt.xyz.val.drop 9).take 9 ++ (pt.xyz.val.drop 9).drop 9)
    simp only [List.take_append_drop]
  apply WP.spec_mono (affine_coordinates h (wordsNat X) (wordsNat Y) (wordsNat Z) pt bytes)
  intro out coords
  dsimp only
  rw [coords, List.take_left' (by simp), List.drop_left' (by simp),
    List.take_of_length_le (by simp), value, value, ← hP]
  exact ⟨ZMod.val_lt _, ZMod.val_lt _, by
    unfold nist.ofJacobian
    split_ifs with hz
    · change wordsNat Z = 0 at hz
      simp [hz]
    · simp [div_eq_mul_inv]⟩

end Field

abbrev feNat (fe : mid.p521.FieldElement) := wordsNat fe.val

@[step]
theorem point_x_spec (pt : mid.p521.AffinePoint) :
    mid.p521.AffinePoint.x pt ⦃ fe => feNat fe = wordsNat (pt.xy.val.take 9) ⦄ := by
  unfold mid.p521.AffinePoint.x
  have hl : pt.xy.val.length = 18 := pt.xy.property
  step* <;> simp_all [feNat, mid.p521.AffinePoint.X, List.slice, Slice.length]

@[step]
theorem point_y_spec (pt : mid.p521.AffinePoint) :
    mid.p521.AffinePoint.y pt ⦃ fe => feNat fe = wordsNat ((pt.xy.val.drop 9).take 9) ⦄ := by
  unfold mid.p521.AffinePoint.y
  have hl : pt.xy.val.length = 18 := pt.xy.property
  step* <;> simp_all [feNat, mid.p521.AffinePoint.Y, List.slice, Slice.length]

@[step]
theorem jac_x_spec (j : mid.p521.JacobianPoint) :
    mid.p521.JacobianPoint.x j ⦃ fe => feNat fe = wordsNat (j.xyz.val.take 9) ⦄ := by
  apply WP.spec_mono (Field.jac_x_spec j)
  intro fe hfe
  simp [feNat, hfe]

@[step]
theorem jac_y_spec (j : mid.p521.JacobianPoint) :
    mid.p521.JacobianPoint.y j ⦃ fe => feNat fe = wordsNat ((j.xyz.val.drop 9).take 9) ⦄ := by
  apply WP.spec_mono (Field.jac_y_spec j)
  intro fe hfe
  simp [feNat, hfe]

@[step]
theorem jac_z_spec (j : mid.p521.JacobianPoint) :
    mid.p521.JacobianPoint.z j ⦃ fe => feNat fe = wordsNat ((j.xyz.val.drop 18).take 9) ⦄ := by
  apply WP.spec_mono (Field.jac_z_spec j)
  intro fe hfe
  simp [feNat, hfe]

@[step]
theorem mul_spec (_hr : Runs) (a b : mid.p521.FieldElement) (ha : feNat a < p521) (hb : feNat b < p521) :
    mid.p521.FieldElement.mul a b ⦃ r => feNat r = (feNat a * feNat b) % p521 ⦄ := by
  unfold mid.p521.FieldElement.mul mid.p521.FieldElement.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step with bignum_mul_p521_mux_spec _hr _ a b as ⟨r, hr⟩
  exact hr ha hb

@[step]
theorem sqr_spec (_hr : Runs) (a : mid.p521.FieldElement) (ha : feNat a < p521) :
    mid.p521.FieldElement.sqr a ⦃ r => feNat r = (feNat a ^ 2) % p521 ⦄ := by
  unfold mid.p521.FieldElement.sqr mid.p521.FieldElement.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step with bignum_sqr_p521_mux_spec _hr _ a as ⟨r, hr⟩
  exact hr ha

@[step]
theorem negate_spec (_hr : Runs) (a : mid.p521.FieldElement) (ha : feNat a < p521) :
    mid.p521.FieldElement.negate a ⦃ r => feNat r = (p521 - feNat a) % p521 ⦄ := by
  unfold mid.p521.FieldElement.negate mid.p521.FieldElement.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step with bignum_neg_p521_spec _ a as ⟨r, hr⟩
  exact hr ha.le

@[step]
theorem double_spec (_hr : Runs) (pt : mid.p521.JacobianPoint) (P : nist.Point)
    (h : p521Represents P pt.xyz.val) :
    mid.p521.JacobianPoint.double pt ⦃ r => p521Represents (nist.add p521 P P) r.xyz.val ⦄ := by
  unfold mid.p521.JacobianPoint.double mid.p521.JacobianPoint.infinity
  step*

-- COPY-BEGIN assembly
@[step]
theorem add_affine_ne_spec (_hr : Runs) (pt : mid.p521.JacobianPoint) (p : mid.p521.AffinePoint)
    (P Q : nist.Point) (hP : p521Represents P pt.xyz.val) (hQ : p521Affine Q p.xy.val) (hne : P ≠ Q) :
    mid.p521.JacobianPoint.add_affine pt p ⦃ r => p521Represents (nist.add p521 P Q) r.xyz.val ⦄ := by
  unfold mid.p521.JacobianPoint.add_affine mid.p521.JacobianPoint.infinity
  step*

/-! ## The field -/
-- COPY-END assembly

theorem p521_pos : 0 < p521 := by simp only [p521]; decide

/-- Numbers below the prime are equal where their residues are. -/
theorem cast_inj {a b : Nat} (ha : a < p521) (hb : b < p521) : a = b ↔ (a : ZMod p521) = b := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

/-- A number below the prime is a residue's value where it casts to it. -/
theorem eq_val_iff {a : Nat} (ha : a < p521) (v : ZMod p521) : a = v.val ↔ (a : ZMod p521) = v := by
  constructor
  · rintro rfl; exact ZMod.natCast_zmod_val v
  · rintro rfl; rw [ZMod.val_natCast, Nat.mod_eq_of_lt ha]

theorem ofJacobian_zero (x y : Nat) : nist.ofJacobian p521 x y 0 = none := by
  simp [nist.ofJacobian]

theorem ofJacobian_ne (x y z : Nat) (hz : z ≠ 0) :
    nist.ofJacobian p521 x y z =
      some (((x : ZMod p521) * ((z : ZMod p521) ^ 2)⁻¹).val, ((y : ZMod p521) * ((z : ZMod p521) ^ 3)⁻¹).val) := by
  unfold nist.ofJacobian
  rw [ite_eq_right_of_eq_false _ _ (eq_false hz)]

theorem wordsNat_zeros (n : Nat) : wordsNat (List.replicate n 0#u64) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [wordsNat, List.replicate_succ, List.map_cons, Nat.ofDigits_cons] at ih ⊢
    rw [ih]
    rfl

@[step]
theorem array_eq_spec (a b : Std.Array U64 9#usize) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a b ⦃ r => r ↔ a.val = b.val ⦄ := by
  have : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a b =
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU64 a.to_slice b.to_slice := by
    simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq, Array.val_to_slice]
  rw [this]
  apply WP.spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec _ _ _ (fun x y => by simp [liftFun2]))
  intro r hr
  rw [hr, Slice.eq_iff, Array.val_to_slice, Array.val_to_slice]

@[step]
theorem fe_public_eq_spec (a b : mid.p521.FieldElement) :
    mid.p521.FieldElement.public_eq a b ⦃ r => r ↔ feNat a = feNat b ⦄ := by
  unfold mid.p521.FieldElement.public_eq
  apply WP.spec_mono (array_eq_spec a b)
  intro r hr
  rw [hr]
  exact ⟨fun h => by simp [feNat, h],
    fun h => rind.spec.rsa.wordsNat_inj _ _ (by rw [a.property, b.property]) h⟩

/-! ## Points -/

instance : Inhabited mid.p521.AffinePoint := ⟨⟨Array.repeat 18#usize 0#u64⟩⟩

/-- `pt` holds `P` in s2n-bignum's Jacobian coordinates. -/
abbrev jrep (P : nist.Point) (pt : mid.p521.JacobianPoint) : Prop := p521Represents P pt.xyz.val

@[step]
theorem infinity_spec : mid.p521.JacobianPoint.infinity ⦃ pt => jrep none pt ⦄ := by
  unfold mid.p521.JacobianPoint.infinity
  simp only [WP.spec_ok, jrep, p521Represents, Std.Array.repeat_val, List.take_replicate, List.drop_replicate,
    wordsNat_zeros]
  exact ⟨p521_pos, p521_pos, p521_pos, ofJacobian_zero 0 0⟩

@[step]
theorem is_infinity_spec (pt : mid.p521.JacobianPoint) (P : nist.Point) (h : jrep P pt) :
    mid.p521.JacobianPoint.public_is_infinity pt ⦃ b => b ↔ P = none ⦄ := by
  unfold mid.p521.JacobianPoint.public_is_infinity mid.p521.FieldElement.Insts.CoreDefaultDefault.default
    core.default.DefaultArray.default
  step as ⟨fz, hfz⟩
  step as ⟨b, hb⟩
  obtain ⟨-, -, -, hP⟩ := h
  have h0 : feNat (Array.repeat 9#usize core.default.DefaultU64.default) = 0 := by
    simp [feNat, Std.Array.repeat_val, core.default.DefaultU64.default, wordsNat, Nat.ofDigits]
  rw [hb, h0, ← hP, ← hfz]
  by_cases hz : feNat fz = 0
  · simp [hz, ofJacobian_zero]
  · simp [hz, ofJacobian_ne _ _ _ hz]

theorem from_affine_val (p : mid.p521.AffinePoint) :
    mid.p521.JacobianPoint.from_affine p ⦃ pt => pt.xyz.val = p.xy.val ++ mid.p521.CURVE_ONE.val ⦄ := by
  unfold mid.p521.JacobianPoint.from_affine
  have hl : (p.xy.val).length = 18 := p.xy.property
  step*
  · simp [mid.p521.JacobianPoint.XY]
  · simp [mid.p521.JacobianPoint.XY]
  · simp [s_post1, s1_post, mid.p521.JacobianPoint.XY, hl]
  · simp [mid.p521.JacobianPoint.Z]
  · simp [mid.p521.JacobianPoint.Z]
  · simp [s3_post1, s4_post, mid.p521.JacobianPoint.Z, mid.p521.CURVE_ONE, Array.make]
  · rw [s3_post2, s5_post, s4_post, s2_post, s_post2, s1_post]
    simp [mid.p521.JacobianPoint.XY, mid.p521.JacobianPoint.Z, Array.val_to_slice, List.setSlice!, hl,
      Std.Array.repeat_val, mid.p521.CURVE_ONE, Array.make]

theorem CURVE_ONE_val : wordsNat mid.p521.CURVE_ONE.val = 1 := by
  simp [mid.p521.CURVE_ONE, Array.make, wordsNat, Nat.ofDigits]

@[step]
theorem from_affine_spec (p : mid.p521.AffinePoint) (P : nist.Point) (h : p521Affine P p.xy.val) :
    mid.p521.JacobianPoint.from_affine p ⦃ pt => jrep P pt ⦄ := by
  apply WP.spec_mono (from_affine_val p)
  intro pt hpt
  have hl : p.xy.val.length = 18 := p.xy.property
  have hol : mid.p521.CURVE_ONE.val.length = 9 := mid.p521.CURVE_ONE.property
  obtain ⟨hx, hy, rfl⟩ := h
  have e1 : (p.xy.val ++ mid.p521.CURVE_ONE.val).take 9 = p.xy.val.take 9 := by
    simp [List.take_append, hl]
  have e2 : ((p.xy.val ++ mid.p521.CURVE_ONE.val).drop 9).take 9 = (p.xy.val.drop 9).take 9 := by
    simp [List.drop_append, hl]
  have e3 : ((p.xy.val ++ mid.p521.CURVE_ONE.val).drop 18).take 9 = mid.p521.CURVE_ONE.val := by
    simp [hl, hol]
  simp only [jrep, p521Represents, hpt, e1, e2, e3, CURVE_ONE_val]
  refine ⟨hx, hy, by simp only [p521]; decide, ?_⟩
  rw [ofJacobian_ne _ _ _ one_ne_zero]
  simp [ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

@[step]
theorem negate_y_spec (_hr : Runs) (pt : mid.p521.AffinePoint) (P : nist.Point) (h : p521Affine P pt.xy.val) :
    mid.p521.AffinePoint.negate_y pt ⦃ r => p521Affine (nist.neg p521 P) r.xy.val ⦄ := by
  unfold mid.p521.AffinePoint.negate_y
  have hl : (pt.xy.val).length = 18 := pt.xy.property
  simp only [p521Affine] at h
  obtain ⟨hx, hy, rfl⟩ := h
  step as ⟨fy, hfy⟩
  step with negate_spec _hr fy (by rw [hfy]; exact hy) as ⟨ny, hny⟩
  step*
  · simp [mid.p521.AffinePoint.Y]
  · simp [mid.p521.AffinePoint.Y]
  · simp [s_post1, s1_post, mid.p521.AffinePoint.Y]
  · have hny' : ny.val.length = 9 := ny.property
    have hv : (index_mut_back s2).val = pt.xy.val.take 9 ++ ny.val := by
      rw [s_post2, s2_post, s1_post, Array.val_to_slice]
      simp [mid.p521.AffinePoint.Y, List.setSlice!, hl, hny']
    rw [hv]
    have e1 : (pt.xy.val.take 9 ++ ny.val).take 9 = pt.xy.val.take 9 := by simp [hl]
    have e2 : ((pt.xy.val.take 9 ++ ny.val).drop 9).take 9 = ny.val := by simp [hl, hny']
    simp only [p521Affine, e1, e2, nist.neg]
    refine ⟨hx, ?_, ?_⟩
    · show feNat ny < p521
      rw [hny]; exact Nat.mod_lt _ p521_pos
    · rw [show wordsNat ny.val = feNat ny from rfl, hny, hfy, Nat.mod_eq_of_lt hy]

/-- A reduced product `x · w` is `X` where `x` is `X / c`, for `w` naming `c`. -/
theorem cmp_iff {x X w : Nat} (c : ZMod p521) (hx : x < p521) (hX : X < p521) (hw : (w : ZMod p521) = c)
    (hc : c ≠ 0) : x * w % p521 = X ↔ x = ((X : ZMod p521) * c⁻¹).val := by
  rw [cast_inj (Nat.mod_lt _ p521_pos) hX, eq_val_iff hx, eq_mul_inv_iff_mul_eq₀ hc, ZMod.natCast_mod,
    Nat.cast_mul, hw]

-- COPY-BEGIN assembly
/-- `public_add_affine`: the sum, for any two points. It compares them first,
so `p521_jmixadd` only ever adds distinct ones. -/
@[step]
theorem add_affine_spec (_hr : Runs) (pt : mid.p521.JacobianPoint) (p : mid.p521.AffinePoint)
    (P1 P2 : nist.Point) (h1 : jrep P1 pt) (h2 : p521Affine P2 p.xy.val) :
    mid.p521.JacobianPoint.public_add_affine pt p ⦃ r => jrep (nist.add p521 P1 P2) r ⦄ := by
  unfold mid.p521.JacobianPoint.public_add_affine
  step with is_infinity_spec pt P1 h1 as ⟨b, hb⟩
  split
  · rename_i hbt
    rw [hb.mp hbt]
    step with from_affine_spec p P2 h2 as ⟨r, hr⟩
    exact hr
  · rename_i hbf
    have hP1 : P1 ≠ none := fun h => hbf (hb.mpr h)
    have h1' := h1
    have h2' := h2
    simp only [jrep, p521Represents] at h1'
    simp only [p521Affine] at h2'
    obtain ⟨hX, hY, hZ, hP1eq⟩ := h1'
    obtain ⟨hpx, hpy, hP2⟩ := h2'
    generalize hXd : wordsNat (pt.xyz.val.take 9) = X at hX hP1eq
    generalize hYd : wordsNat ((pt.xyz.val.drop 9).take 9) = Y at hY hP1eq
    generalize hZd : wordsNat ((pt.xyz.val.drop 18).take 9) = Z at hZ hP1eq
    generalize hxd : wordsNat (p.xy.val.take 9) = px at hpx hP2
    generalize hyd : wordsNat ((p.xy.val.drop 9).take 9) = py at hpy hP2
    have hZ0 : Z ≠ 0 := fun h => hP1 (by rw [← hP1eq, h, ofJacobian_zero])
    have hz : (Z : ZMod p521) ≠ 0 := fun h => hZ0 ((cast_inj hZ p521_pos).mpr (by simpa using h))
    rw [ofJacobian_ne _ _ _ hZ0] at hP1eq
    have hlt : ∀ x, x % p521 < p521 := fun x => Nat.mod_lt _ p521_pos
    step as ⟨fz, hfz⟩
    rw [hZd] at hfz
    step with sqr_spec _hr fz (by rw [hfz]; exact hZ) as ⟨z2, hz2⟩
    step as ⟨fe1, hfe1⟩
    rw [hxd] at hfe1
    step with mul_spec _hr fe1 z2 (by rw [hfe1]; exact hpx) (by rw [hz2]; exact hlt _) as ⟨fe2, hfe2⟩
    step as ⟨fe3, hfe3⟩
    rw [hXd] at hfe3
    step as ⟨b1, hb1⟩
    have hxe : b1 ↔ px = ((X : ZMod p521) * ((Z : ZMod p521) ^ 2)⁻¹).val := by
      rw [hb1, hfe2, hfe1, hfe3]
      exact cmp_iff _ hpx hX (by rw [hz2, hfz, ZMod.natCast_mod, Nat.cast_pow]) (pow_ne_zero 2 hz)
    split
    · rename_i hb1t
      step as ⟨fe4, hfe4⟩
      rw [hyd] at hfe4
      step with mul_spec _hr z2 fz (by rw [hz2]; exact hlt _) (by rw [hfz]; exact hZ) as ⟨fe5, hfe5⟩
      step with mul_spec _hr fe4 fe5 (by rw [hfe4]; exact hpy) (by rw [hfe5]; exact hlt _) as ⟨fe6, hfe6⟩
      step as ⟨fe7, hfe7⟩
      rw [hYd] at hfe7
      step as ⟨b2, hb2⟩
      have hye : b2 ↔ py = ((Y : ZMod p521) * ((Z : ZMod p521) ^ 3)⁻¹).val := by
        rw [hb2, hfe6, hfe4, hfe7]
        exact cmp_iff _ hpy hY (by rw [hfe5, hz2, hfz]; push_cast [ZMod.natCast_mod]; ring) (pow_ne_zero 3 hz)
      split
      · rename_i hb2t
        have heq : P1 = P2 := by rw [← hP1eq, ← hP2, hxe.mp hb1t, hye.mp hb2t]
        step with double_spec _hr pt P1 h1 as ⟨r, hr⟩
        rw [← heq]; exact hr
      · rename_i hb2f
        step as ⟨r, hr⟩
        have hn : nist.add p521 P1 P2 = none := by
          rw [← hP1eq, ← hP2]
          have hy' : py ≠ ((Y : ZMod p521) * ((Z : ZMod p521) ^ 3)⁻¹).val := fun h => hb2f (hye.mpr h)
          simp only [nist.add, hxe.mp hb1t, ite_true]
          rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hy' h.1.symm))]
        rw [hn]; exact hr
    · rename_i hb1f
      have hne : P1 ≠ P2 := by
        rw [← hP1eq, ← hP2]
        intro h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact hb1f (hxe.mpr h.1.symm)
      step with add_affine_ne_spec _hr pt p P1 P2 h1 h2 hne as ⟨r, hr⟩
      exact hr
-- COPY-END assembly

end rind.x86_64.P521
