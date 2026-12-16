module

public import VerifiedGarbage.Impl.Bignum.AArch64.ProductCalls
public import VerifiedGarbage.Proof.Bignum.AArch64.Called
public import VerifiedGarbage.Proof.Bignum.AArch64.SquareEightMont
public import VerifiedGarbage.Proof.Bignum.AArch64.BlockedRedcMont
public import VerifiedGarbage.Impl.Bignum.AArch64.SquareEightDispatch
import VerifiedGarbage.Proof.Framework.KernelRfl

/-! # The Montgomery products' pieces, called, on AArch64

`ProductCalls`' products are Montgomery multiplications, as the code they are
with their pieces in place is (`Mont.called`). -/

@[expose] public section

namespace VG.Proof.Bignum.AArch64
open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64 VG.Impl.Bignum.Public VG.Proof.Bignum
open VG.Proof.MlKem.AArch64 (Keep)

namespace ProductCalls
open VG.Impl.Bignum.AArch64.ProductCalls

theorem blockedMm_inl (o a b : Nat) : (blockedMm o a b).inl.nrm = (VG.Impl.Bignum.AArch64.BlockedRedc.mm o a b).nrm := by
  unfold blockedMm blocked VG.Impl.Bignum.AArch64.BlockedRedc.mm wordsMm VG.Impl.Bignum.AArch64.Square.montMul
  by_cases h : a = b
  · by_cases h' : o = aN
    · simp only [h, h', ne_eq, not_true_eq_false, and_false, ↓reduceIte]; kernel_rfl
    · simp only [h, h', ne_eq, not_false_eq_true, and_self, ↓reduceIte]; kernel_rfl
  · simp only [h, false_and, ↓reduceIte]; kernel_rfl

theorem blockedMm_ok (o a b : Nat) : Dirty.okK lanes (blockedMm o a b) = true := by
  unfold blockedMm blocked wordsMm
  by_cases h : a = b
  · by_cases h' : o = aN
    · simp only [h, h', ne_eq, not_true_eq_false, and_false, ↓reduceIte]; kernel_rfl
    · simp only [h, h', ne_eq, not_false_eq_true, and_self, ↓reduceIte]; kernel_rfl
  · simp only [h, false_and, ↓reduceIte]; kernel_rfl

theorem blockedMm_noV28 (o a b : Nat) : (blockedMm o a b).allInstrs (fun i => !vclobbers i .v28) = true := by
  unfold blockedMm blocked wordsMm
  by_cases h : a = b
  · by_cases h' : o = aN
    · simp only [h, h', ne_eq, not_true_eq_false, and_false, ↓reduceIte]; kernel_rfl
    · simp only [h, h', ne_eq, not_false_eq_true, and_self, ↓reduceIte]; kernel_rfl
  · simp only [h, false_and, ↓reduceIte]; kernel_rfl

theorem eightMm_inl (o a b : Nat) : (eightMm o a b).inl.nrm = (VG.Impl.Bignum.AArch64.SquareEightDispatch.mm o a b).nrm := by
  unfold eightMm eight VG.Impl.Bignum.AArch64.SquareEightDispatch.mm VG.Impl.Bignum.AArch64.SquareEightDispatch.guarded
    blocked VG.Impl.Bignum.AArch64.BlockedRedc.mm wordsMm VG.Impl.Bignum.AArch64.Square.montMul
  by_cases h : a = b
  · by_cases h' : o = aN
    · simp only [h, h', ne_eq, not_true_eq_false, and_false, ↓reduceIte]; kernel_rfl
    · simp only [h, h', ne_eq, not_false_eq_true, and_self, ↓reduceIte]; kernel_rfl
  · simp only [h, false_and, ↓reduceIte]; kernel_rfl

theorem eightMm_ok (o a b : Nat) : Dirty.okK lanes (eightMm o a b) = true := by
  unfold eightMm eight blocked wordsMm
  by_cases h : a = b
  · by_cases h' : o = aN
    · simp only [h, h', ne_eq, not_true_eq_false, and_false, ↓reduceIte]; kernel_rfl
    · simp only [h, h', ne_eq, not_false_eq_true, and_self, ↓reduceIte]; kernel_rfl
  · simp only [h, false_and, ↓reduceIte]; kernel_rfl

theorem eightMm_noV28 (o a b : Nat) : (eightMm o a b).allInstrs (fun i => !vclobbers i .v28) = true := by
  unfold eightMm eight blocked wordsMm
  by_cases h : a = b
  · by_cases h' : o = aN
    · simp only [h, h', ne_eq, not_true_eq_false, and_false, ↓reduceIte]; kernel_rfl
    · simp only [h, h', ne_eq, not_false_eq_true, and_self, ↓reduceIte]; kernel_rfl
  · simp only [h, false_and, ↓reduceIte]; kernel_rfl

theorem multiplyMm_inl (o a b : Nat) :
    (multiplyMm o a b).inl.nrm = (VG.Impl.Bignum.AArch64.ProductEight.multiply o a b).nrm := by kernel_rfl

theorem multiplyMm_ok (o a b : Nat) : Dirty.okK lanes (multiplyMm o a b) = true := by kernel_rfl

end ProductCalls

/-- A Montgomery multiplication, with its pieces called. -/
def Mont.called (M : Mont) (mm : Nat → Nat → Nat → Prog isa) (hi : ∀ o a b, (mm o a b).inl.nrm = (M.mm o a b).nrm)
    (hk : ∀ o a b, Dirty.okK lanes (mm o a b) = true)
    (hv : ∀ o a b, (mm o a b).allInstrs (fun i => !vclobbers i .v28) = true) : Mont where
  mm := mm
  noV28 := hv
  ok := by
    intro s B Z w minv hg hz hw hw' o a b ho ha hb d1 d2 d3 d4 d5 d6 hinv hB
    refine WP.mono (WP.of_inlK _ (hi o a b) (hk o a b) (M.ok hg hz hw hw' ho ha hb d1 d2 d3 d4 d5 d6 hinv hB))
      fun t ⟨t', ⟨hgt, hn, hv, hf, kt⟩, he, hx⟩ => ?_
    rw [← he.mem] at hn hv hf
    exact ⟨hgt.of_end he, hn, hv,
      hf, keep_of_end he hx lanes_free (by decide) (by decide) kt⟩
  ct h := RelCT.of_inlK _ (hi _ _ _) (hk _ _ _) (M.ct h)

/-- `Mont.blocked` and `Mont.squareEight`, their pieces called. -/
def Mont.blockedC : Mont := Mont.called Mont.blocked _ ProductCalls.blockedMm_inl ProductCalls.blockedMm_ok ProductCalls.blockedMm_noV28
def Mont.squareEightC : Mont := Mont.called Mont.squareEight _ ProductCalls.eightMm_inl ProductCalls.eightMm_ok ProductCalls.eightMm_noV28

end VG.Proof.Bignum.AArch64
