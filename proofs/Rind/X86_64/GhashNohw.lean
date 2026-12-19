module
public import Rind.X86_64.AesOps.Funs
public import Rind.X86_64.GhashWide
@[expose] public section
open Aeneas Aeneas.Std Result rind.vale rind.simd Polynomial

namespace rind.x86_64
open low.x86_64.ghash_nohw

private theorem mul64_call_eq (x y : U64) :
    gcm_mul64_wide.closure.Insts.CoreOpsFunctionFnPairU64U64U128.call () (x, y) =
      ok ⟨x.bv.setWidth 128 * y.bv.setWidth 128⟩ := by
  unfold gcm_mul64_wide.closure.Insts.CoreOpsFunctionFnPairU64U64U128.call
  simp only [lift, bind_ok]
  have h := UScalar.mul_bv_spec (x := core.convert.num.FromU128U64.from x)
    (y := core.convert.num.FromU128U64.from y) (by
      have := Nat.mul_lt_mul'' x.hBounds y.hBounds
      simp only [core.convert.num.FromU128U64.from_val_eq, UScalar.max, UScalarTy.numBits] at this ⊢
      omega)
  change (core.convert.num.FromU128U64.from x * core.convert.num.FromU128U64.from y : Result U128) =
    ok ⟨x.bv.setWidth 128 * y.bv.setWidth 128⟩
  generalize core.convert.num.FromU128U64.from x * core.convert.num.FromU128U64.from y = r at h ⊢
  cases r with
  | ret z => exact congrArg (fun v => ok (UScalar.mk v : U128)) ((WP.spec_ok z).mp h).2
  | vis e k => exact absurd h (by simp [WP.spec_vis])
  | div => exact absurd h (by simp [WP.spec_div])

private theorem join_masked (p q r s e : BitVec 128) :
    let part := fun (x : BitVec 128) (n : Nat) => (x >>> n).setWidth 64
    let word := fun n =>
      (part p n &&& 0x1111111111111111#64) ^^^ (part q n &&& 0x2222222222222222#64) ^^^
      (part r n &&& 0x4444444444444444#64) ^^^ (part s n &&& 0x8888888888888888#64) ^^^ part e n
    word 64 ++ word 0 =
      (p &&& 0x11111111111111111111111111111111#128) ^^^ (q &&& 0x22222222222222222222222222222222#128) ^^^
      (r &&& 0x44444444444444444444444444444444#128) ^^^ (s &&& 0x88888888888888888888888888888888#128) ^^^ e := by
  bv_decide

/-- The translated 64-bit multiplier returns the polynomial product, low word first. -/
@[step]
theorem gcm_mul64_wide_spec (a b : U64) :
    gcm_mul64_wide a b ⦃ r => toPoly r.1.bv + X ^ 64 * toPoly r.2.bv = toPoly a.bv * toPoly b.bv ⦄ := by
  unfold gcm_mul64_wide
  simp +decide only [lift, bind_ok, low.ct.opaque, U64.Insts.RindLowCtOpaque.opaque, low.ct.opaque_u64,
    mul64_call_eq, HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft,
    HShiftRight.hShiftRight, UScalar.shiftRight_IScalar, UScalar.shiftRight, ↓reduceIte, WP.spec_ok]
  rw [← toPoly_append, ← wide.mul_spec]
  congr 1
  unfold wide.mul
  rw [← join_masked]
  rfl

end rind.x86_64
