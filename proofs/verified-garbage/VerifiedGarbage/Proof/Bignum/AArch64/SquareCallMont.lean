module
import VerifiedGarbage.Proof.Framework.KernelRfl
public import VerifiedGarbage.Impl.Bignum.AArch64.SquareCall
public import VerifiedGarbage.Proof.Bignum.AArch64.MontCore

import VerifiedGarbage.Proof.Bignum.AArch64.SquareCallCT
import VerifiedGarbage.Proof.Framework.Omega
import VerifiedGarbage.Proof.Bignum.AArch64.SquareCall
import VerifiedGarbage.Proof.Bignum.AArch64.ProductCalls

@[expose] public section

namespace VG.Proof.Bignum.AArch64.SquareCall
open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64

theorem r2_noVec : (ProductCalls.blockedMm 4 4 4).allInstrs (fun i => !vclobbers i .v31) = true := by
  decide +kernel

theorem y_noVec : (ProductCalls.blockedMm 6 6 6).allInstrs (fun i => !vclobbers i .v31) = true := by
  decide +kernel

theorem no_v31 {o : Nat} (ho : o = 4 ∨ o = 6) :
    ∀ i ∈ instrs (ProductCalls.blockedMm o o o), vclobbers i .v31 = false := by
  have h : (ProductCalls.blockedMm o o o).allInstrs (fun i => !vclobbers i .v31) = true := by
    rcases ho with rfl | rfl
    · exact r2_noVec
    · exact y_noVec
  rw [Code.allInstrs_eq, List.all_eq_true] at h
  exact fun i hi => by simpa using h i hi

end VG.Proof.Bignum.AArch64.SquareCall

namespace VG.Proof.Bignum.AArch64
open VG VG.AArch64 VG.Impl.Bignum VG.Impl.Bignum.AArch64 VG.Proof.Bignum

/-- The same Montgomery interface, with the two repeated squares shared
by calls. The helper contracts are registered separately from their callers. -/
def Mont.calledSquare : Mont where
  mm := VG.Impl.Bignum.AArch64.SquareCall.mm
  noV28 o a b := by
    unfold VG.Impl.Bignum.AArch64.SquareCall.mm VG.Impl.Bignum.AArch64.SquareCall.call
    split
    · exact Bool.and_eq_true_iff.mpr ⟨by kernel_rfl, Bool.and_eq_true_iff.mpr ⟨Mont.blockedC.noV28 o o o, by kernel_rfl⟩⟩
    · exact Mont.blockedC.noV28 o a b
  ok := by
    intro s B Z w minv hg hz hw hw' o a b ho ha hb d1 d2 d3 d4 d5 d6 hi hv
    unfold VG.Impl.Bignum.AArch64.SquareCall.mm
    by_cases h : o = a ∧ a = b ∧ (o = 4 ∨ o = 6)
    · rw [ite_eq_left h]
      obtain ⟨rfl, rfl, hs⟩ := h
      exact SquareCall.call_ok Mont.blockedC (SquareCall.no_v31 hs)
        hg hz hw hw' ho ha hb d1 d2 d3 d4 d5 d6 hi hv
    · rw [ite_eq_right h]
      exact Mont.blockedC.ok hg hz hw hw' ho ha hb d1 d2 d3 d4 d5 d6 hi hv
  ct := by
    intro o a b huse
    unfold VG.Impl.Bignum.AArch64.SquareCall.mm
    by_cases h : o = a ∧ a = b ∧ (o = 4 ∨ o = 6)
    · rw [ite_eq_left h]
      obtain ⟨rfl, rfl, _⟩ := h
      exact SquareCall.wrapper_ct (Mont.blockedC.ct huse)
    · rw [ite_eq_right h]
      exact Mont.blockedC.ct huse

end VG.Proof.Bignum.AArch64
