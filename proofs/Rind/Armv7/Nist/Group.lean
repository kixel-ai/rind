module
public import Rind.Armv7.Nist.Jacobian
import Mathlib.Tactic.FieldSimp
@[expose] public section
open rind.spec

/-! Project the internal coordinates onto the same affine group law as
the public P-256 proofs. No curve membership assumption is needed. -/

namespace rind.armv7.nist.XYZ

def point (p : XYZ) : P256Point :=
  if p.z = 0 then none else some ((p.x / p.z ^ 2).val, (p.y / p.z ^ 3).val)

theorem point_eq (p : XYZ) : p256OfJacobian p.x.val p.y.val p.z.val = p.point := by
  simp only [p256OfJacobian, point, ZMod.val_eq_zero, ZMod.natCast_zmod_val, div_eq_mul_inv]

private theorem finite (x y z : F) (hz : z ≠ 0) :
    point ⟨x * z ^ 2, y * z ^ 3, z⟩ = some (x.val, y.val) := by
  simp [point, hz]

private theorem scale (p : XYZ) (hz : p.z ≠ 0) :
    ∃ x y, p = ⟨x * p.z ^ 2, y * p.z ^ 3, p.z⟩ :=
  ⟨p.x / p.z ^ 2, p.y / p.z ^ 3, by simp [hz]⟩

private theorem twice (x y z : F) (hz : z ≠ 0) :
    point (double ⟨x * z ^ 2, y * z ^ 3, z⟩) =
      p256Add (some (x.val, y.val)) (some (x.val, y.val)) := by
  rw [p256Add, rind.spec.nist.add_val]
  by_cases hy : y = 0
  · simp [hy, double, point, rind.spec.nist.addF]
  have ht : (2 : F) ≠ 0 := rind.spec.nist.two_ne_zero'
  simp only [double, point, rind.spec.nist.addF, hy, ne_eq, not_false_eq_true,
    and_self, mul_eq_zero, pow_ne_zero 3 hz, hz, ht, or_self, ↓reduceIte]
  congr 3 <;> field_simp <;> ring

theorem double_point (p : XYZ) : p.double.point = p256Add p.point p.point := by
  by_cases hz : p.z = 0
  · simp [point, double, hz, p256Add, rind.spec.nist.add]
  obtain ⟨x, y, h⟩ := scale p hz
  rw [h, finite x y _ hz]
  exact twice _ _ _ hz

/-- Both additions first move to a common denominator z. Equal X with
unequal Y gives the point at infinity, so no inverse of zero is required. -/
private theorem sum_point (x y u v z : F) (hz : z ≠ 0)
    (hne : some (x.val, y.val) ≠ (some (u.val, v.val) : P256Point)) :
    (sum (x * z ^ 2) (u * z ^ 2) (y * z ^ 3) (v * z ^ 3) z).point =
      p256Add (some (x.val, y.val)) (some (u.val, v.val)) := by
  rw [p256Add, rind.spec.nist.add_val]
  by_cases hx : x = u
  · subst u
    have hy : y ≠ v := by intro he; exact hne (by rw [he])
    simp [sum, point, rind.spec.nist.addF, hy]
  have h : u - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have h' : (u - x) * z ^ 2 * z ≠ 0 := by exact mul_ne_zero (mul_ne_zero h (pow_ne_zero _ hz)) hz
  simp only [sum, point, rind.spec.nist.addF, hx, ← sub_mul, ite_eq_right h', ↓reduceIte]
  congr 3 <;> field_simp <;> ring

theorem mix_point (p : XYZ) (u v : F) (hne : p.point ≠ some (u.val, v.val)) :
    (p.mix u v).point = p256Add p.point (some (u.val, v.val)) := by
  by_cases hz : p.z = 0
  · simp [point, mix, hz, p256Add, rind.spec.nist.add]
  obtain ⟨x, y, h⟩ := scale p hz
  rw [h, finite x y _ hz] at hne ⊢
  simp only [mix, ite_eq_right hz]
  rw [mul_comm (p.z ^ 2) u, show p.z ^ 2 * (p.z * v) = v * p.z ^ 3 by ring]
  exact sum_point _ _ _ _ _ hz hne

theorem add_point (p q : XYZ) (hne : p.point = q.point → q.point = none) :
    (p.add q).point = p256Add p.point q.point := by
  by_cases hp : p.z = 0
  · by_cases hq : q.z = 0 <;> simp [point, add, hp, hq, sum, p256Add, rind.spec.nist.add]
  by_cases hq : q.z = 0
  · simp [point, add, hp, hq, p256Add, rind.spec.nist.add]
  obtain ⟨x, y, h⟩ := scale p hp
  obtain ⟨u, v, k⟩ := scale q hq
  rw [h, k, finite x y _ hp, finite u v _ hq] at hne ⊢
  simp only [add, ite_eq_right hp, ite_eq_right hq]
  rw [show q.z ^ 2 * (x * p.z ^ 2) = x * (p.z * q.z) ^ 2 by ring,
    show p.z ^ 2 * (u * q.z ^ 2) = u * (p.z * q.z) ^ 2 by ring,
    show q.z ^ 2 * (q.z * (y * p.z ^ 3)) = y * (p.z * q.z) ^ 3 by ring,
    show p.z ^ 2 * (p.z * (v * q.z ^ 3)) = v * (p.z * q.z) ^ 3 by ring]
  exact sum_point _ _ _ _ _ (mul_ne_zero hp hq) (fun h => by cases hne h)

end rind.armv7.nist.XYZ
