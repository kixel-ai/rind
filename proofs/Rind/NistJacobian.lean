module
public import Rind.NistGroup
import Mathlib.Tactic.FieldSimp
@[expose] public section

namespace rind.spec.nist

/-- Jacobian coordinates before projecting to the affine group law. -/
structure Jacobian (p : ℕ) where
  x : ZMod p
  y : ZMod p
  z : ZMod p

namespace Jacobian
variable {p : ℕ} [Fact p.Prime]

/-- A zero denominator represents infinity, regardless of X and Y. -/
def point (a : Jacobian p) : Point :=
  if a.z = 0 then none else some ((a.x / a.z ^ 2).val, (a.y / a.z ^ 3).val)

/-- The common addition formula in a shared projective scale. -/
def sum (u v s t z : ZMod p) : Jacobian p :=
  let d := v - u
  let h := t - s
  let x := h ^ 2 - d ^ 2 * u - d ^ 2 * v
  ⟨x, h * (d ^ 2 * u - x) - (d ^ 2 * v - d ^ 2 * u) * s, d * z⟩

/-- Add a finite affine input, selecting it directly when the accumulator is infinity. -/
def mix (a : Jacobian p) (u v : ZMod p) : Jacobian p :=
  if a.z = 0 then ⟨u, v, 1⟩ else sum a.x (a.z ^ 2 * u) a.y (a.z ^ 2 * (a.z * v)) a.z

theorem finite (x y z : ZMod p) (hz : z ≠ 0) :
    point ⟨x * z ^ 2, y * z ^ 3, z⟩ = some (x.val, y.val) := by
  simp [point, hz]

theorem scale (a : Jacobian p) (hz : a.z ≠ 0) :
    ∃ x y, a = ⟨x * a.z ^ 2, y * a.z ^ 3, a.z⟩ :=
  ⟨a.x / a.z ^ 2, a.y / a.z ^ 3, by simp [hz]⟩

variable [Fact (3 < p)]

/-- Equal X and unequal Y give Z = 0, including inverse points. The other
case uses only field arithmetic, so neither input needs a curve hypothesis. -/
theorem sum_point (x y u v z : ZMod p) (hz : z ≠ 0)
    (hne : some (x.val, y.val) ≠ (some (u.val, v.val) : Point)) :
    (sum (x * z ^ 2) (u * z ^ 2) (y * z ^ 3) (v * z ^ 3) z).point =
      add p (some (x.val, y.val)) (some (u.val, v.val)) := by
  rw [add_val]
  by_cases hx : x = u
  · subst u
    have hy : y ≠ v := by intro he; exact hne (by rw [he])
    simp [sum, point, addF, hy]
  have h : u - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have h' : (u - x) * z ^ 2 * z ≠ 0 := mul_ne_zero (mul_ne_zero h (pow_ne_zero _ hz)) hz
  simp only [sum, point, addF, hx, ← sub_mul, ite_eq_right h', ↓reduceIte]
  congr 3 <;> field_simp <;> ring

/-- Mixed addition agrees with the affine law except at doubling. -/
theorem mix_point (a : Jacobian p) (u v : ZMod p) (hne : a.point ≠ some (u.val, v.val)) :
    (a.mix u v).point = add p a.point (some (u.val, v.val)) := by
  by_cases hz : a.z = 0
  · simp [point, mix, hz, add]
  obtain ⟨x, y, h⟩ := scale a hz
  rw [h, finite x y _ hz] at hne ⊢
  simp only [mix, ite_eq_right hz]
  rw [mul_comm (a.z ^ 2) u, show a.z ^ 2 * (a.z * v) = v * a.z ^ 3 by ring]
  exact sum_point _ _ _ _ _ hz hne

end Jacobian
end rind.spec.nist
