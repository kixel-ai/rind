module
public import Rind.Portable.Curve25519.Comb
public import Rind.Portable.Curve25519.Msm
public import Rind.Portable.Curve25519.Scalar
public import Rind.Portable.Edwards.Bignum
public import Rind.Portable.Entry
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec rind.edwards

/-!
# The routines `mid::ed25519` calls, `low::portable::curve25519`

Each has the statement s2n-bignum's routine of the same name does, but for a
bound where fiat-crypto's reads 255 bits, so that one proof of Ed25519 covers
every target.
-/

namespace rind.portable.edwards
open rind.portable.low.portable.curve25519 rind.portable.edwards.low.portable.curve25519

theorem p25519_lt : p25519 < 2 ^ 255 := by decide

@[step]
theorem bignum_neg_p25519_spec (z x : Std.Array U64 4#usize) :
    bignum_neg_p25519 z x ⦃ r =>
      wordsNat x.val ≤ p25519 → wordsNat r.val = (p25519 - wordsNat x.val) % p25519 ⦄ := by
  unfold bignum_neg_p25519
  step as ⟨a, ta, ha⟩
  step as ⟨b, tb, hb⟩
  step as ⟨r, hr⟩
  rename_i h
  rw [hr, hb, ha, Nat.mod_eq_of_lt (h.trans_lt p25519_lt), ← ZMod.val_natCast, Nat.cast_sub h, ZMod.natCast_self,
    zero_sub]

@[step]
theorem bignum_mul_p25519_spec (z x y : Std.Array U64 4#usize) :
    bignum_mul_p25519 z x y ⦃ r =>
      wordsNat x.val < 2 ^ 255 → wordsNat y.val < 2 ^ 255 →
        wordsNat r.val = wordsNat x.val * wordsNat y.val % p25519 ⦄ := by
  unfold bignum_mul_p25519
  step as ⟨a, ta, ha⟩
  step as ⟨b, tb, hb⟩
  step as ⟨c, tc, hc⟩
  step as ⟨r, hr⟩
  rename_i hx hy
  rw [hr, hc, ha, hb, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, ← Nat.cast_mul, ZMod.val_natCast]

theorem edModEncode_ofPoint (P : Point dF) :
    edModEncodePair (ofPoint P) = (P.1.1.val, P.1.2.val) := by
  have h : ∀ a : Fp, edModEncode (a.val : Int) = a.val := fun a => by
    rw [edModEncode, Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.2 (ZMod.val_lt a)), Int.toNat_natCast]
  exact Prod.ext (h _) (h _)

@[step]
theorem edwards25519_scalarmulbase_spec (res : Std.Array U64 8#usize) (scalar : Std.Array U64 4#usize)
    (hk : wordsNat scalar.val < 2 ^ 255) :
    edwards25519_scalarmulbase res scalar ⦃ r =>
      pairNat r.val = edModEncodePair (edPow edB (wordsNat scalar.val)) ⦄ := by
  have hresl : res.val.length = 8 := res.property
  unfold edwards25519_scalarmulbase
  step as ⟨p, hp⟩
  obtain ⟨hx, hy, hz, ht, hZ, eX, eY, eT⟩ := hp
  step as ⟨i, ti, hi⟩
  step as ⟨s0, b0, hs0, _, hb0⟩
  step as ⟨x, tx, ex⟩
  step as ⟨w0, hw0⟩
  have l0 : w0.val.length = 4 := w0.property
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  have e0 : (b0 s2).val = w0.val ++ res.val.drop 4 := by
    rw [hb0, hs2, hs1, Array.val_to_slice]
    have := setSlice!_append [] (res.val.take 4) (res.val.drop 4) w0.val (by simp [hresl, l0])
    simpa using this
  step as ⟨s3, b1, hs3, _, hb1⟩
  step as ⟨y, ty, ey⟩
  step as ⟨w1, hw1⟩
  have l1 : w1.val.length = 4 := w1.property
  step as ⟨s4, hs4⟩
  step as ⟨s5, hs5⟩
  have e1 : (b1 s5).val = w0.val ++ w1.val := by
    rw [hb1, e0, hs5, hs4, Array.val_to_slice]
    have := setSlice!_append w0.val (res.val.drop 4) [] w1.val (by simp [hresl, l1])
    simpa [l0] using this
  rw [pairNat_words e1, hw0, hw1, ex, ey, hi, eX, eY]
  rw [show edB = ofPoint Bpt from (ofPoint_toPoint edB edOnCurve_B).symm, edPow_ofPoint, edModEncode_ofPoint]
  simp only [mul_right_comm (fe p.z) _ (fe p.z)⁻¹, mul_inv_cancel₀ hZ, one_mul]

end rind.portable.edwards
