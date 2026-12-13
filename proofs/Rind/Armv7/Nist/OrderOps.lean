module
public import Rind.Armv7.Nist.ScalarInvert
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! The scalar operations through the generic order dispatch. -/

namespace rind.armv7.nist
open rind.armv7.nist.low.generic low.generic.limb32

local instance : Fact n256.Prime := ⟨prime_n256⟩

private theorem check_order :
    Shared0Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU64 p256.N.to_slice p256.N = ok true := by
  unfold Shared0Slice.Insts.CoreCmpPartialEqArray.eq
  have h := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU64 p256.N.to_slice p256.N.to_slice
    (fun x y => by simp [liftFun2])
  cases he : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU64 p256.N.to_slice p256.N.to_slice <;>
    simp [he] at h ⊢
  exact h

private theorem fs_spec (x : Slice U64) (hx : x.length = 4) :
    p256.fs x ⦃ r => eval256 r = wordsNat x.val ⦄ := by
  have hh : x.len = 4#usize := by scalar_tac
  simp only [p256.fs, core.array.TryFromSharedArraySlice.try_from, hh, ↓reduceDIte, bind_ok,
    core.result.Result.expect]
  step as ⟨r, hr⟩
  rwa [Std.Array.from_val] at hr

theorem bignum_montmul_spec (z x y : Slice U64) (hz : z.length = 4)
    (hl : x.length = 4) (hl' : y.length = 4) (hx : wordsNat x.val < n256) (hy : wordsNat y.val < n256) :
    order.bignum_montmul z x y p256.N.to_slice ⦃ r =>
      r.length = 4 ∧ wordsNat r.val = nInv * wordsNat x.val * wordsNat y.val % n256 ⦄ := by
  rw [montmul_n256]
  simp only [p256.bignum_montmul, check_order, massert, ite_true, bind_ok]
  step with fs_spec x hl as ⟨a, ha⟩
  step with fs_spec y hl' as ⟨b, hb⟩
  step with fs_mul_spec a b (ha ▸ hx) (hb ▸ hy) as ⟨c, hc⟩
  step as ⟨d, hd⟩
  simp only [lift, bind_ok]
  step as ⟨s, hs⟩
  refine ⟨by simp [hs], ?_⟩
  rw [hs, Array.val_to_slice, hd, hc _ nInv_spec, ha, hb]

theorem bignum_modadd_spec (z x y : Slice U64) (hz : z.length = 4)
    (hl : x.length = 4) (hl' : y.length = 4) (hx : wordsNat x.val < n256) (hy : wordsNat y.val < n256) :
    order.bignum_modadd z x y p256.N.to_slice ⦃ r =>
      r.length = 4 ∧ wordsNat r.val = (wordsNat x.val + wordsNat y.val) % n256 ⦄ := by
  rw [modadd_n256]
  simp only [p256.bignum_modadd, check_order, massert, ite_true, bind_ok]
  step with fs_spec x hl as ⟨a, ha⟩
  step with fs_spec y hl' as ⟨b, hb⟩
  step with fiat_p256_scalar_add_spec _ a b (ha ▸ hx) (hb ▸ hy) as ⟨c, hc⟩
  step as ⟨d, hd⟩
  simp only [lift, bind_ok]
  step as ⟨s, hs⟩
  refine ⟨by simp [hs], ?_⟩
  rw [hs, Array.val_to_slice, hd, hc, ha, hb]

theorem bignum_demont_spec (z x : Slice U64) (hz : z.length = 4)
    (hl : x.length = 4) (hx : wordsNat x.val < n256) :
    order.bignum_demont z x p256.N.to_slice ⦃ r =>
      r.length = 4 ∧ wordsNat r.val = nInv * wordsNat x.val % n256 ⦄ := by
  rw [demont_n256]
  simp only [p256.bignum_demont, check_order, massert, ite_true, bind_ok]
  step with fs_spec x hl as ⟨a, ha⟩
  step with fiat_p256_scalar_from_montgomery_spec _ a (ha ▸ hx) as ⟨c, hc, he⟩
  step as ⟨d, hd⟩
  simp only [lift, bind_ok]
  step as ⟨s, hs⟩
  refine ⟨by simp [hs], ?_⟩
  rw [hs, Array.val_to_slice, hd, ← ha, ← he, Nat.mul_mod_mod, ← Nat.mul_assoc,
    Nat.mul_comm nInv, ← Nat.mod_mul_mod, nInv_spec, Nat.mod_mul_mod, one_mul, Nat.mod_eq_of_lt hc]

theorem bignum_modinv_spec (z x t : Slice U64) (hz : z.length = 4) (hl : x.length = 4) :
    order.bignum_modinv z x p256.N.to_slice t ⦃ r =>
      r.2 = t ∧ r.1.length = 4 ∧ wordsNat r.1.val < n256 ∧
      (wordsNat x.val % n256 = 0 → wordsNat r.1.val = 0) ∧
      (wordsNat x.val % n256 ≠ 0 → wordsNat x.val * wordsNat r.1.val % n256 = 1) ⦄ := by
  rw [modinv_n256]
  simp only [p256.bignum_modinv, check_order, massert, ite_true, bind_ok]
  have hh : x.len = 4#usize := by scalar_tac
  simp only [core.array.TryFromSharedArraySlice.try_from, hh, ↓reduceDIte, bind_ok, core.result.Result.expect]
  step as ⟨a, ha⟩
  rw [Std.Array.from_val] at ha
  step as ⟨n, hn⟩
  rw [wordsNat_N] at hn
  have h : eval256 a < 2 * eval256 n := by rw [hn]; exact (eval256_lt a).trans (by unfold n256; decide)
  step with reduce_spec a n h as ⟨b, hb⟩
  rw [ha, hn] at hb
  step with fiat_p256_scalar_to_montgomery_spec _ b (by rw [hb]; exact Nat.mod_lt _ prime_n256.pos) as ⟨c, hc⟩
  have he : Encoded c (wordsNat x.val : ZMod n256) := by
    refine ⟨by rw [hc]; exact Nat.mod_lt _ prime_n256.pos, ?_⟩
    rw [hc, hb, Nat.mul_mod_mod, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  step with fs_invert_spec he as ⟨d, hd⟩
  step as ⟨e, he'⟩
  simp only [lift, bind_ok]
  rw [← demont_n256]
  step with bignum_demont_spec z e.to_slice hz (by simp) (by rw [Array.val_to_slice, he']; exact hd.bound) as ⟨s, hl, hs⟩
  refine ⟨hl, ?_⟩
  rw [hs, Array.val_to_slice, he', hd.decoded nInv_spec]
  exact inverse_spec _

end rind.armv7.nist
