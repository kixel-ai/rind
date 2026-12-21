module
public import Rind.Armv7.Nist.Prime
public import Rind.Armv7.Nist.Scalar
public import Rind.N256Prime
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! Interpret the reduced limbs as a Montgomery residue. Both fields use
the same radix, so the cancellation proof works for both moduli. -/

namespace rind.armv7.nist
open low.generic.limb32

structure Encoded {m : Nat} (x : Limbs) (a : ZMod m) : Prop where
  bound : eval256 x < m
  val : (eval256 x : ZMod m) = 2 ^ 256 * a

namespace Encoded
variable {m : Nat} {x y r : Limbs} {a b : ZMod m}

theorem cancel {i : Nat} (hi : 2 ^ 256 * i % m = 1 % m) :
    (i : ZMod m) * 2 ^ 256 = 1 := by
  have h := congrArg (fun n : Nat => (n : ZMod m)) hi
  simpa only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one, mul_comm] using h

theorem product {i : Nat} (hi : 2 ^ 256 * i % m = 1 % m) (hx : Encoded x a)
    (hy : Encoded y b) (hr : eval256 r = i * eval256 x * eval256 y % m) : Encoded r (a * b) := by
  refine ⟨by rw [hr]; exact Nat.mod_lt _ (Nat.zero_le _ |>.trans_lt hx.bound), ?_⟩
  rw [hr, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_mul, hx.val, hy.val, ← mul_assoc (i : ZMod m) (2 ^ 256) a,
    cancel hi, one_mul]
  ring

theorem square {i : Nat} (hi : 2 ^ 256 * i % m = 1 % m) (hx : Encoded x a)
    (hr : eval256 r = i * eval256 x ^ 2 % m) : Encoded r (a ^ 2) := by
  rw [sq]
  exact product hi hx hx (by rw [hr, sq, mul_assoc])

theorem decoded {i : Nat} (hi : 2 ^ 256 * i % m = 1 % m) (hx : Encoded x a)
    [NeZero m] : i * eval256 x % m = a.val := by
  rw [← ZMod.val_natCast, Nat.cast_mul, hx.val, ← mul_assoc, cancel hi, one_mul]

end Encoded

theorem pInv : 2 ^ 256 * p256RInv % p256 = 1 % p256 := by
  rw [p256RInv_spec.2, Nat.mod_eq_of_lt p256_prime.one_lt]

variable {x y : Limbs} {a b : ZMod p256}

theorem fe_mul (hx : Encoded x a) (hy : Encoded y b) :
    p256_mul.fe_mul x y ⦃ r => Encoded r (a * b) ⦄ :=
  WP.spec_mono (fe_mul_spec x y hx.bound hy.bound) fun _ => Encoded.product pInv hx hy

theorem fe_sqr (hx : Encoded x a) :
    p256_mul.fe_sqr x ⦃ r => Encoded r (a ^ 2) ⦄ :=
  WP.spec_mono (fe_sqr_spec x hx.bound) fun _ => Encoded.square pInv hx

theorem fe_add (hx : Encoded x a) (hy : Encoded y b) :
    p256.fe_add x y ⦃ r => Encoded r (a + b) ⦄ := by
  apply WP.spec_mono (fe_add_spec x y hx.bound hy.bound)
  intro r hr
  refine ⟨by rw [hr]; exact Nat.mod_lt _ p256_prime.pos, ?_⟩
  rw [hr, ZMod.natCast_mod, Nat.cast_add, hx.val, hy.val, mul_add]

theorem fe_sub (hx : Encoded x a) (hy : Encoded y b) :
    p256.fe_sub x y ⦃ r => Encoded r (a - b) ⦄ := by
  apply WP.spec_mono (fe_sub_spec x y hx.bound hy.bound)
  intro r hr
  refine ⟨by rw [hr]; exact Nat.mod_lt _ p256_prime.pos, ?_⟩
  rw [hr, ZMod.natCast_mod, Nat.cast_sub (hy.bound.le.trans (Nat.le_add_left _ _)),
    Nat.cast_add, ZMod.natCast_self, add_zero, hx.val, hy.val, mul_sub]

theorem fe_opp (hx : Encoded x a) :
    p256.fe_opp x ⦃ r => Encoded r (-a) ⦄ := by
  apply WP.spec_mono (fe_opp_spec x hx.bound)
  intro r hr
  refine ⟨by rw [hr]; exact Nat.mod_lt _ p256_prime.pos, ?_⟩
  rw [hr, ZMod.natCast_mod, Nat.cast_sub hx.bound.le, ZMod.natCast_self, zero_sub, hx.val, mul_neg]

theorem fe_double (hx : Encoded x a) :
    p256.fe_double x ⦃ r => Encoded r (2 * a) ⦄ := by
  rw [two_mul]
  exact fe_add hx hx

@[step]
theorem bignum_montmul_p256_spec (z x y : Words) (hx : wordsNat x.val < p256) (hy : wordsNat y.val < p256) :
    p256.bignum_montmul_p256 z x y ⦃ r =>
      wordsNat r.val = p256RInv * wordsNat x.val * wordsNat y.val % p256 ⦄ := by
  unfold p256.bignum_montmul_p256 p256.fe
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with fe_mul_spec a b (ha ▸ hx) (hb ▸ hy) as ⟨c, hc⟩
  step as ⟨r, hr⟩
  rw [hr, hc, ha, hb]

@[step]
theorem bignum_montsqr_p256_spec (z x : Words) (hx : wordsNat x.val < p256) :
    p256.bignum_montsqr_p256 z x ⦃ r => wordsNat r.val = p256RInv * wordsNat x.val ^ 2 % p256 ⦄ := by
  unfold p256.bignum_montsqr_p256 p256.fe
  step as ⟨a, ha⟩
  step with fe_sqr_spec a (ha ▸ hx) as ⟨b, hb⟩
  step as ⟨r, hr⟩
  rw [hr, hb, ha]

end rind.armv7.nist
