module
public import Rind.Armv7.Nist.P521.ScalarInvert
public import Rind.Armv7.Nist.P521.Fold
@[expose] public section
open Aeneas Aeneas.Std Result rind.spec

/-! The scalar operations through the generic order dispatch. -/

namespace rind.armv7.nist.P521
open rind.armv7.nist.low.generic low.generic.limb32

set_option exponentiation.threshold 768

private theorem check_order :
    Shared0Slice.Insts.CoreCmpPartialEqArray.eq core.cmp.PartialEqU64 p521.N.to_slice p521.N = ok true := by
  unfold Shared0Slice.Insts.CoreCmpPartialEqArray.eq
  have h := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU64 p521.N.to_slice p521.N.to_slice
    (fun x y => by simp [liftFun2])
  cases he : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU64 p521.N.to_slice p521.N.to_slice <;>
    simp [he] at h ⊢
  exact h

private theorem scalar_spec (x : Slice U64) (hx : x.length = 9) :
    p521.scalar x ⦃ r => wordsNat r.val = wordsNat x.val ⦄ := by
  simp only [p521.scalar, core.array.TryFromArrayCopySlice.try_from, hx, show (9#usize).val = 9 from rfl, ↓reduceDIte, bind_ok,
    core.result.Result.expect]
  rw [WP.spec_ok, Std.Array.from_val]

theorem bignum_montmul_spec (z x y : Slice U64) (hz : z.length = 9)
    (hl : x.length = 9) (hl' : y.length = 9) (hx : wordsNat x.val < n521) (hy : wordsNat y.val < n521) :
    order.bignum_montmul z x y p521.N.to_slice ⦃ r =>
      r.length = 9 ∧ wordsNat r.val = nInv * wordsNat x.val * wordsNat y.val % n521 ⦄ := by
  rw [montmul_n521]
  simp only [p521.bignum_montmul, check_order, massert, ite_true, bind_ok]
  step with scalar_spec x hl as ⟨u, hu⟩
  step with split_spec u as ⟨a, ha⟩
  rw [hu] at ha
  step with scalar_spec y hl' as ⟨v, hv⟩
  step with split_spec v as ⟨b, hb⟩
  rw [hv] at hb
  step with mont_mul_spec a b (ha ▸ hx) (hb ▸ hy) as ⟨c, hc⟩
  step with join_spec c as ⟨d, hd⟩
  simp only [lift, bind_ok]
  step as ⟨s, hs⟩
  refine ⟨by simp [hs], ?_⟩
  rw [hs, Array.val_to_slice, hd, hc, ha, hb]

theorem bignum_modadd_spec (z x y : Slice U64) (hz : z.length = 9)
    (hl : x.length = 9) (hl' : y.length = 9) (hx : wordsNat x.val < n521) (hy : wordsNat y.val < n521) :
    order.bignum_modadd z x y p521.N.to_slice ⦃ r =>
      r.length = 9 ∧ wordsNat r.val = (wordsNat x.val + wordsNat y.val) % n521 ⦄ := by
  rw [modadd_n521]
  simp only [p521.bignum_modadd, check_order, massert, ite_true, bind_ok]
  step with scalar_spec x hl as ⟨u, hu⟩
  step with split_spec u as ⟨a, ha⟩
  rw [hu] at ha
  step with scalar_spec y hl' as ⟨v, hv⟩
  step with split_spec v as ⟨b, hb⟩
  rw [hv] at hb
  step with add_spec a b (ha ▸ hx) (hb ▸ hy) as ⟨sum, _, hsum⟩
  step with subtract_spec sum (by rw [hsum, ha, hb]; omega) as ⟨c, hc⟩
  rw [hsum] at hc
  step with join_spec c as ⟨d, hd⟩
  simp only [lift, bind_ok]
  step as ⟨s, hs⟩
  refine ⟨by simp [hs], ?_⟩
  rw [hs, Array.val_to_slice, hd, hc, ha, hb]

theorem bignum_demont_spec (z x : Slice U64) (hz : z.length = 9)
    (hl : x.length = 9) (hx : wordsNat x.val < n521) :
    order.bignum_demont z x p521.N.to_slice ⦃ r =>
      r.length = 9 ∧ wordsNat r.val = nInv * wordsNat x.val % n521 ⦄ := by
  rw [demont_n521]
  simp only [p521.bignum_demont, check_order, massert, ite_true, bind_ok]
  step with scalar_spec x hl as ⟨u, hu⟩
  step with split_spec u as ⟨a, ha⟩
  rw [hu] at ha
  step with split_spec p521.ONE as ⟨one, ho⟩
  rw [show wordsNat p521.ONE.val = 1 by unfold p521.ONE; rfl] at ho
  step with mont_mul_spec a one (ha ▸ hx) (by rw [ho]; exact n521_prime.one_lt) as ⟨c, hc⟩
  step with join_spec c as ⟨d, hd⟩
  simp only [lift, bind_ok]
  step as ⟨s, hs⟩
  refine ⟨by simp [hs], ?_⟩
  rw [hs, Array.val_to_slice, hd, hc, ha, ho, mul_one]

theorem bignum_modinv_spec (z x t : Slice U64) (hz : z.length = 9) (hl : x.length = 9) :
    order.bignum_modinv z x p521.N.to_slice t ⦃ r =>
      r.2 = t ∧ r.1.length = 9 ∧ wordsNat r.1.val < n521 ∧
      (wordsNat x.val % n521 = 0 → wordsNat r.1.val = 0) ∧
      (wordsNat x.val % n521 ≠ 0 → wordsNat x.val * wordsNat r.1.val % n521 = 1) ⦄ := by
  rw [modinv_n521]
  simp only [p521.bignum_modinv, check_order, massert, ite_true, bind_ok]
  step with scalar_spec x hl as ⟨u, hu⟩
  step with bignum_mod_n521_spec _ u as ⟨a, ha⟩
  step with split_spec a as ⟨b, hb⟩
  rw [ha, hu] at hb
  step with split_spec p521.MM as ⟨mm, hm⟩
  step with encode_spec b (by rw [hb]; exact Nat.mod_lt _ n521_prime.pos) mm hm as ⟨c, hc⟩
  rw [hb, ZMod.natCast_mod] at hc
  step with mont_pow_spec hc as ⟨d, hd⟩
  step with split_spec p521.ONE as ⟨one, ho⟩
  rw [show wordsNat p521.ONE.val = 1 by unfold p521.ONE; rfl] at ho
  step with mont_mul_spec d one hd.bound (by rw [ho]; exact n521_prime.one_lt) as ⟨e, he⟩
  step with join_spec e as ⟨v, hv⟩
  simp only [lift, bind_ok]
  step as ⟨s, hs⟩
  refine ⟨by simp [hs], ?_⟩
  rw [hs, Array.val_to_slice, hv, he, ho, mul_one, hd.decoded]
  exact inverse_spec _

end rind.armv7.nist.P521
