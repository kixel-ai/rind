module

import VerifiedGarbage.Proof.Bignum.AArch64.SquareCallMont

import VerifiedGarbage.Proof.Bignum.AArch64.ProductCalls
import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Impl.Bignum.AArch64.SquareEightCall
public import VerifiedGarbage.Proof.Bignum.AArch64.MontCore
import VerifiedGarbage.Proof.Bignum.AArch64.SquareCallCT
import VerifiedGarbage.Proof.Bignum.AArch64.SquareCall

@[expose] public section

namespace VG.Proof.Bignum.AArch64.SquareEightCall
open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64

theorem r2_keepsLink : (ProductCalls.eightMm 4 4 4).allInstrs (fun i => !vclobbers i .v31) = true := by
  decide +kernel

theorem y_keepsLink : (ProductCalls.eightMm 6 6 6).allInstrs (fun i => !vclobbers i .v31) = true := by
  decide +kernel

theorem no_v31 {o : Nat} (ho : o = 4 ∨ o = 6) :
    ∀ i ∈ instrs (ProductCalls.eightMm o o o), vclobbers i .v31 = false := by
  have h : (ProductCalls.eightMm o o o).allInstrs (fun i => !vclobbers i .v31) = true := by
    rcases ho with rfl | rfl
    · exact r2_keepsLink
    · exact y_keepsLink
  rw [Code.allInstrs_eq, List.all_eq_true] at h
  exact fun i hi => by simpa using h i hi

end VG.Proof.Bignum.AArch64.SquareEightCall

namespace VG.Proof.Bignum.AArch64
open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64 VG.Proof.Bignum

/-- The scheduled Montgomery interface, with the two repeated squares shared
by calls. The fixed-slot helper contract is already reviewed and merged. -/
def Mont.calledSquareEight : Mont where
  mm := VG.Impl.Bignum.AArch64.SquareEightCall.mm
  noV28 o a b := by
    unfold VG.Impl.Bignum.AArch64.SquareEightCall.mm VG.Impl.Bignum.AArch64.SquareCall.call
    split
    · exact Bool.and_eq_true_iff.mpr ⟨by kernel_rfl, Bool.and_eq_true_iff.mpr ⟨Mont.squareEightC.noV28 o o o, by kernel_rfl⟩⟩
    · exact Mont.calledSquare.noV28 o a b
  ok := by
    intro s B Z w minv hg hz hw hw' o a b ho ha hb d1 d2 d3 d4 d5 d6 hi hv
    unfold VG.Impl.Bignum.AArch64.SquareEightCall.mm
    by_cases h : o = a ∧ a = b ∧ o = 6
    · rw [ite_eq_left h]
      obtain ⟨rfl, rfl, hs⟩ := h
      exact SquareCall.call_ok Mont.squareEightC (SquareEightCall.no_v31 (Or.inr hs))
        hg hz hw hw' ho ha hb d1 d2 d3 d4 d5 d6 hi hv
    · rw [ite_eq_right h]
      exact Mont.calledSquare.ok hg hz hw hw' ho ha hb d1 d2 d3 d4 d5 d6 hi hv
  ct := by
    intro o a b huse
    unfold VG.Impl.Bignum.AArch64.SquareEightCall.mm
    by_cases h : o = a ∧ a = b ∧ o = 6
    · rw [ite_eq_left h]
      obtain ⟨rfl, rfl, _⟩ := h
      exact SquareCall.wrapper_ct (Mont.squareEightC.ct huse)
    · rw [ite_eq_right h]
      exact Mont.calledSquare.ct huse

end VG.Proof.Bignum.AArch64
