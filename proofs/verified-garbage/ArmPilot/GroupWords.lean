module
public import ArmPilot.Encode
import Std.Tactic.BVDecide

public section
namespace ArmPilot
open VG.AArch64

set_option maxHeartbeats 1200000

theorem structure_words (t : VReg) (n : Reg) (a : VArr) :
    let sz := BitVec.ofNat 2 (Enc.vsize a)
    RindDecodes (.ld1D t n false) (.ld1 (vec t) (reg n) 3 7 1 0) ∧
    RindDecodes (.ld1D t n true) (.ld1Post (vec t) (reg n) 3 7 31 1 0) ∧
    RindDecodes (.st1B8Post t n) (.st1Post (vec t) (reg n) 0 7 31 0 0) ∧
    RindDecodes (.ld2Post a t n) (.ld2Post (vec t) (reg n) sz 8 31 1 1) ∧
    RindDecodes (.ld4r t n false) (.ld4r (vec t) (reg n) 2 0 7 0 1 1 1) ∧
    RindDecodes (.ld4r t n true) (.ld4rPost (vec t) (reg n) 2 0 7 31 1 1 1) := by
  have := vec_lt t
  have := reg_lt n
  have sz : Enc.vsize a < 2^2 := by cases a <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp [RindDecodes, Rind.AArch64.Instr.encode, Nat.shiftLeft_eq]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd, gpr, widen sz]
      simp [dispatch, ite_eq_iff, vec, reg]
      bv_decide

theorem block_words (t : VReg) (n : Reg) (a : VArr) (k op : Nat)
    (h : Rind.AArch64.ldstOpcode k = some op) (lt : op < 2^4) :
    let sz := BitVec.ofNat 2 (Enc.vsize a)
    let o := BitVec.ofNat 4 op
    RindDecodes (.ld1 k a t n false) (.ld1 (vec t) (reg n) sz o 1 1) ∧
    RindDecodes (.ld1 k a t n true) (.ld1Post (vec t) (reg n) sz o 31 1 1) ∧
    RindDecodes (.st1 k a t n false) (.st1 (vec t) (reg n) sz o 0 1) ∧
    RindDecodes (.st1 k a t n true) (.st1Post (vec t) (reg n) sz o 31 0 1) := by
  have := vec_lt t
  have := reg_lt n
  have sz : Enc.vsize a < 2^2 := by cases a <;> decide
  have flag : (BitVec.ofNat 4 op &&& 2) = 2 := by
    unfold Rind.AArch64.ldstOpcode at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst op <;> decide
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp [RindDecodes, Rind.AArch64.Instr.encode, h, Nat.shiftLeft_eq]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd, gpr, widen sz, widen lt]
      simp [dispatch, ite_eq_iff, vec, reg]
      bv_decide

end ArmPilot
