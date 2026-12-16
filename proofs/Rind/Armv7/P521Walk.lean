module
public import Rind.Armv7.P521EcdsaBase
public import Rind.Armv7.Nist.P521.Naf
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.armv7.nist
open rind.armv7.nist.P521 (OddRows OddWords Accumulates from_nafs_spec)

namespace rind.armv7.P521

local notation "C" => p521Curve.Point
local notation "Sum521" => mid.p521.PublicSum

/-- The scalar pair currently represented by a public accumulator. -/
abbrev partialSum (X Y : C) (a b : Int) := a • X + b • Y
abbrev tracks (X : C) (s : Sum521) := Accumulates s X

theorem twin_double_rep (_hr : Runs) (X Y : C) (a b : Int) (res : Sum521)
    (hres : tracks (partialSum X Y a b) res) (bb : Bool) (hbb : bb = true ↔ twin X Y a b = none) :
    (if bb then ok res else mid.p521.PublicSum.double res) ⦃ r =>
      tracks (partialSum X Y (2 * a) (2 * b)) r ⦄ := by
  have e : partialSum X Y (2 * a) (2 * b) = partialSum X Y a b + partialSum X Y a b := by
    unfold partialSum
    rw [mul_zsmul, mul_zsmul, two_zsmul, two_zsmul]
    abel
  rw [e]
  split
  · rename_i hbt
    have h0 : partialSum X Y a b = 0 := nist.eq_zero_of_fromM (hbb.mp hbt)
    rw [WP.spec_ok, h0, add_zero, ← h0]
    exact hres
  · unfold mid.p521.PublicSum.double
    step with Accumulates.double hres as ⟨r, hr⟩
    exact hr

theorem sum_is_infinity_spec {X : C} {s : Sum521} (h : tracks X s) :
    mid.p521.PublicSum.public_is_infinity s ⦃ b => b = true ↔ nist.fromM X = none ⦄ :=
  Accumulates.is_infinity h

theorem add_affine_spec (_hr : Runs) (s : Sum521) (p : mid.p521.AffinePoint)
    (X Y : C) (hs : tracks X s) (hp : p521Affine (nist.fromM Y) p.xy.val) :
    mid.p521.PublicSum.public_add_affine s p ⦃ r => tracks (X + Y) r ⦄ := by
  unfold mid.p521.PublicSum.public_add_affine
  step with Accumulates.add hs p.xy hp as ⟨r, hr⟩
  exact hr

private theorem generator_rows (X : C) (hX : nist.fromM X = p521G) :
    core.array.from_fn 8#usize
      mid.p521.JacobianPoint.public_twin_multiply_naf.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU6418 ()
      ⦃ r => OddRows X r ⦄ := by
  apply rind.from_fn_spec 8#usize 8 rfl _ _ (fun i (a : nist.P521.AffineWords) => p521Affine (nist.fromM ((2*i+1 : Nat) • X)) a.val)
  intro i hi
  simp only [mid.p521.JacobianPoint.public_twin_multiply_naf.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU6418.call_mut]
  step as ⟨t, ht⟩
  step as ⟨j, hj⟩
  step as ⟨k, hk⟩
  simp only [lift, bind_ok]
  have hd : (UScalar.cast .U8 k).val = 2 * i.val + 1 := by
    rw [UScalar.cast_val_eq, UScalarTy.numBits, hk, hj]; omega
  step with public_lookup_spec t _ (by rw [hd]; omega) (by rw [hd]; omega) as ⟨p, hp⟩

  rw [hp, hd, ht, getElem_eq_getElem! _ _ (by simp), affine_take18]
  exact first_row X hX _ (by omega) (by omega)

private theorem peer_rows (Y : C) (odd : Std.Array mid.p521.AffinePoint 8#usize) (h : OddMultiples Y odd) :
    core.array.from_fn 8#usize
      mid.p521.JacobianPoint.public_twin_multiply_naf.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU6418 odd
      ⦃ r => OddRows Y r ⦄ := by
  apply rind.from_fn_spec 8#usize 8 rfl _ _ (fun i (a : nist.P521.AffineWords) => p521Affine (nist.fromM ((2*i+1 : Nat) • Y)) a.val)
  intro i hi
  simp only [mid.p521.JacobianPoint.public_twin_multiply_naf.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU6418.call_mut]
  step as ⟨p, hp⟩
  rw [hp, getElem_eq_getElem! _ _ (by simp; omega)]
  exact h _ hi

theorem twin_multiply_spec (_hr : Runs) (g p : mid.p521.Scalar) (hg : scNat g < 2 ^ 521) (hp : scNat p < 2 ^ 521)
    (X Y : C) (hX : nist.fromM X = p521G) (odd : Std.Array mid.p521.AffinePoint 8#usize)
    (hodd : OddMultiples Y odd) :
    mid.p521.JacobianPoint.public_twin_multiply g p odd ⦃ r =>
      jrep (twin X Y (scNat g) (scNat p)) r ⦄ := by
  unfold mid.p521.JacobianPoint.public_twin_multiply
  step with scalar_naf_spec 5#u32 (by simp) 522#usize (by simp) g hg as ⟨gd, hgv, hgd⟩
  step with scalar_naf_spec 5#u32 (by simp) 522#usize (by simp) p hp as ⟨pd, hpv, hpd⟩
  unfold mid.p521.JacobianPoint.public_twin_multiply_naf
  step with generator_rows X hX as ⟨tg, hg⟩
  step with peer_rows Y odd hodd as ⟨tp, hp⟩
  step with from_nafs_spec gd pd hg hp (by simpa using hgd) (by simpa using hpd) as ⟨s, hs⟩
  step with Accumulates.into_words hs as ⟨w, hw⟩
  rw [hgv, hpv] at hw
  exact hw

end rind.armv7.P521
