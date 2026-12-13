module
public import Rind.Armv7.Nist.Pack
public import Rind.Armv7.Nist.Square
@[expose] public section
open Aeneas Aeneas.Std Result

namespace rind.armv7.nist
open low.generic.limb32

/-- Both reductions add a multiple of the modulus below R times that
modulus, making the sum divisible by R. Thus one subtraction suffices. -/
theorem mont_finish (x : Limbs) (top : U32) (m : Limbs) (t q : Nat)
    (ht : t < 2 ^ 256 * eval256 m) (hq : q < 2 ^ 256)
    (he : 2 ^ 256 * (eval256 x + 2 ^ 256 * top.val) = t + q * eval256 m) :
    p256_mul.subtract_if_above x top m ⦃ r =>
      ∀ inv, 2 ^ 256 * inv % eval256 m = 1 % eval256 m →
        eval256 r = inv * t % eval256 m ⦄ := by
  have hb : eval256 x + 2 ^ 256 * top.val < 2 * eval256 m := by
    have := Nat.mul_le_mul_right (eval256 m) hq.le
    omega
  apply WP.spec_mono (subtract_if_above_spec x top m hb)
  intro r hr inv hinv
  have hc : 2 ^ 256 * (eval256 x + 2 ^ 256 * top.val) % eval256 m = t % eval256 m := by
    rw [he, Nat.add_mul_mod_self_right]
  rw [hr, ← Nat.mul_mod_mod, ← hc, Nat.mul_mod_mod, ← Nat.mul_assoc, Nat.mul_comm inv,
    ← Nat.mod_mul_mod, hinv, Nat.mod_mul_mod, one_mul]

theorem mul_bound {x y m : Nat} (h : m < 2 ^ 256) (hx : x < m) (hy : y < m) :
    x * y < 2 ^ 256 * m :=
  Nat.mul_lt_mul_of_le_of_lt (hx.trans h).le hy (by decide)

end rind.armv7.nist
