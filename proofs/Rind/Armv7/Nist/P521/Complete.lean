module
public import Rind.Armv7.Nist.P521.Prefix
public import Rind.NistJacobian
@[expose] public section
open rind.spec

/-! PublicSum represents infinity by None. A finite accumulator stays
finite when doubled because every nonzero point has odd order. For
addition the two scaled differences distinguish all exceptional cases. -/

namespace rind.armv7.nist.P521
open rind.spec.nist.Jacobian

theorem double_finite (X : p521Curve.Point) (h : rind.spec.nist.fromM X ≠ none) :
    rind.spec.nist.fromM (X + X) ≠ none := by
  have hx : X ≠ 0 := by rintro rfl; exact h rfl
  intro he
  have ha := rind.spec.nist.eq_zero_of_fromM he
  rw [← two_nsmul X] at ha
  exact nsmul_ne_zero_of_lt_addOrderOf (by decide : (2 : Nat) ≠ 0)
    (by rw [p521_addOrderOf X hx]; unfold n521; decide) ha

theorem same_affine (a : rind.spec.nist.Jacobian p521) (u v : ZMod p521) (hz : a.z ≠ 0) :
    a.point = some (u.val, v.val) ↔ a.z ^ 2 * u - a.x = 0 ∧ a.z ^ 2 * (a.z * v) - a.y = 0 := by
  obtain ⟨x, y, h⟩ := scale a hz
  rw [h, finite _ _ _ hz]
  simp only [Option.some.injEq, Prod.mk.injEq, (ZMod.val_injective p521).eq_iff, sub_eq_zero,
    mul_comm (a.z ^ 2) u, show a.z ^ 2 * (a.z * v) = v * a.z ^ 3 by ring,
    mul_left_inj' (pow_ne_zero 2 hz), mul_left_inj' (pow_ne_zero 3 hz), eq_comm (a := u), eq_comm (a := v)]

theorem opposite_affine (a : rind.spec.nist.Jacobian p521) (u v : ZMod p521) (hz : a.z ≠ 0)
    (hx : a.z ^ 2 * u - a.x = 0) (hy : a.z ^ 2 * (a.z * v) - a.y ≠ 0) :
    p521Add a.point (some (u.val, v.val)) = none := by
  have hne := (same_affine a u v hz).not.mpr (fun h => hy h.2)
  rw [p521Add, ← mix_point _ _ _ hne]
  simp [mix, hz, sum, point, hx]

end rind.armv7.nist.P521
