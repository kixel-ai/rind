module
public import ArmPilot.DataWords
import Std.Tactic.BVDecide

public section
namespace ArmPilot
open VG.AArch64

set_option maxHeartbeats 1200000

theorem stack_words (k : Fin 4096) :
    RindDecodes (.subSp k) (.subImm 31 31 (.ofNat 12 k.val) 0 0 1 1) ∧
    RindDecodes (.addSp k) (.add 31 31 (.ofNat 12 k.val) 0 0 0 1) := by
  constructor
  all_goals
    simp [RindDecodes, Rind.AArch64.Instr.encode, Nat.shiftLeft_eq]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, widen (k := 12) k.isLt]
      simp [dispatch, ite_eq_iff]
      bv_decide

theorem writeback_words (t u : Reg) :
    RindDecodes (.savePair t u) (.stpPre (reg t) 31 (reg u) 126 0 2) ∧
    RindDecodes (.restorePair t u) (.ldpPost (reg t) 31 (reg u) 2 1 2) := by
  have := reg_lt t
  have := reg_lt u
  constructor
  all_goals
    simp [RindDecodes, Rind.AArch64.Instr.encode, Nat.shiftLeft_eq]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr]
      simp [dispatch, ite_eq_iff, reg]
      bv_decide

theorem mixed_words (d n m : Reg) (sh : Fin 64) (cc : CondCode) :
    RindDecodes (.addsLsl d n m sh) (.adds (reg d) (reg n) (.ofNat 6 sh.val) (reg m) 0 1 0 1) ∧
    RindDecodes (.cselZeroLeft d m cc) (.csel (reg d) 31 0 (ccBits cc) (reg m) 0 1) ∧
    RindDecodes (.csetCs d) (.csinc (reg d) 31 1 3 31 0 1) ∧
    RindDecodes (.csetmCc d) (.csinv (reg d) 31 0 2 31 1 1) := by
  have := reg_lt d
  have := reg_lt n
  have := reg_lt m
  have hc : Enc.cond cc < 2^4 := by cases cc <;> decide
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp [RindDecodes, Rind.AArch64.Instr.encode, Enc.rdnm, Enc.r31, Nat.shiftLeft_eq]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr, widen hc, widen (k := 6) sh.isLt]
      simp [dispatch, ite_eq_iff, reg, ccBits]
      bv_decide

theorem constant_words (d : Reg) (imm : BitVec 16) (len : Fin 63) (rot : Fin 64) :
    RindDecodes (.movn d imm) (.movn (reg d) imm 0 0 1) ∧
    RindDecodes (.movMask d len rot) (.orrI (reg d) 31 (.ofNat 6 len.val) (.ofNat 6 rot.val) 1 1 1) := by
  have := reg_lt d
  have hi := imm.isLt
  have hl : len.val < 2^6 := by omega
  constructor
  all_goals
    simp [RindDecodes, Rind.AArch64.Instr.encode, Nat.shiftLeft_eq]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr, widen hi, widen hl, widen (k := 6) rot.isLt]
      simp [dispatch, ite_eq_iff, reg]
      bv_decide

theorem zero_words (d n : Reg) :
    RindDecodes (.adcZero d) (.adc (reg d) 31 31 0 0 1) ∧
    RindDecodes (.adcsZr d n) (.adcs (reg d) (reg n) 31 1 0 1) ∧
    RindDecodes (.sbcsZr d n) (.sbcs (reg d) (reg n) 31 1 1 1) ∧
    RindDecodes (.sbcZr d n) (.sbc (reg d) (reg n) 31 0 1 1) ∧
    RindDecodes (.sbcsFlags n) (.sbcs 31 (reg n) 31 1 1 1) ∧
    RindDecodes (.cmpZr n) (.subs 31 (reg n) 0 31 0 1 1 1) := by
  have := reg_lt d
  have := reg_lt n
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp [RindDecodes, Rind.AArch64.Instr.encode, Nat.shiftLeft_eq]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr]
      simp [dispatch, ite_eq_iff, reg]
      bv_decide

end ArmPilot
