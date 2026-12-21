module
public import ArmPilot.Encode
import Std.Tactic.BVDecide

public section
namespace ArmPilot
open VG.AArch64
open Rind.AArch64 (FrameBase)

set_option maxHeartbeats 1200000

theorem shifted_words (d n m : Reg) (k : Fin 32) (l : Fin 64) :
    RindDecodes (.bicW d n m) (.bicR (reg d) (reg n) 0 (reg m) 1 0 0 0) ∧
    RindDecodes (.eorLsrW d n m k) (.eorR (reg d) (reg n) (.ofNat 6 k.val) (reg m) 0 1 2 0) ∧
    RindDecodes (.addLsl d n m l) (.addReg (reg d) (reg n) (.ofNat 6 l.val) (reg m) 0 0 0 1) := by
  have := reg_lt d
  have := reg_lt n
  have := reg_lt m
  have hk : k.val < 2^6 := by omega
  refine ⟨?_, ?_, ?_⟩
  all_goals
    simp [RindDecodes, Rind.AArch64.Instr.encode, Enc.rdnm, Nat.shiftLeft_eq]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr, widen hk, widen (k := 6) l.isLt]
      simp [dispatch, ite_eq_iff, reg]
      bv_decide

theorem test_words (n : Reg) (imm : Fin 4096) (bit : Fin 64) :
    RindDecodes (.cmpImmW n imm) (.subsImm 31 (reg n) (.ofNat 12 imm.val) 0 1 1 0) ∧
    RindDecodes (.tstBit n bit) (.andsI 31 (reg n) 0 (.ofNat 6 ((64 - bit.val) % 64)) 1 3 1) := by
  have := reg_lt n
  have hr : (64 - bit.val) % 64 < 2^6 := by omega
  constructor
  all_goals
    simp [RindDecodes, Rind.AArch64.Instr.encode, Enc.addSubImm, Enc.r31, Enc.sf, Nat.shiftLeft_eq]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr, widen hr, widen (k := 12) imm.isLt]
      simp [dispatch, ite_eq_iff, reg]
      bv_decide

theorem word_transfers (t u n : Reg) (off : Fin 64) :
    RindDecodes (.ldrWPost t n) (.ldrPost (reg t) (reg n) 4 1 2) ∧
    RindDecodes (.ldpW t u n off) (.ldp (reg t) (reg n) (reg u) (.ofNat 7 off.val) 1 0) ∧
    RindDecodes (.ldpWPost t u n) (.ldpPost (reg t) (reg n) (reg u) 2 1 0) ∧
    RindDecodes (.stpW t u n off) (.stp (reg t) (reg n) (reg u) (.ofNat 7 off.val) 0 0) := by
  have := reg_lt t
  have := reg_lt u
  have := reg_lt n
  have lo : off.val < 2^7 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp [RindDecodes, Rind.AArch64.Instr.encode, Nat.shiftLeft_eq]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr, widen lo]
      simp [dispatch, ite_eq_iff, reg]
      bv_decide

theorem frame_pairs (t u : Reg) (b : FrameBase) (off : Fin 64) :
    let n := BitVec.ofNat 5 b.index
    RindDecodes (.ldpFrame t u b off) (.ldp (reg t) n (reg u) (.ofNat 7 off.val) 1 2) ∧
    RindDecodes (.stpFrameAt t u b off) (.stp (reg t) n (reg u) (.ofNat 7 off.val) 0 2) := by
  have := reg_lt t
  have := reg_lt u
  have hb : b.index < 2^5 := by cases b <;> decide
  have lo : off.val < 2^7 := by omega
  constructor
  all_goals
    simp [RindDecodes, Rind.AArch64.Instr.encode, Nat.shiftLeft_eq]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr, widen lo, widen hb]
      simp [dispatch, ite_eq_iff, reg]
      bv_decide

theorem frame_singles (sz : Size) (t : Reg) (b : FrameBase) (off : Fin 4096) :
    let n := BitVec.ofNat 5 b.index
    let size : BitVec 2 := if sz == .x then 3 else 2
    RindDecodes (.ldrFrame sz t b off) (.ldr (reg t) n (.ofNat 12 off.val) 1 size) ∧
    RindDecodes (.strFrame sz t b off) (.str (reg t) n (.ofNat 12 off.val) 0 size) := by
  have := reg_lt t
  have hb : b.index < 2^5 := by cases b <;> decide
  cases sz <;> constructor
  all_goals
    simp [RindDecodes, Rind.AArch64.Instr.encode, Nat.shiftLeft_eq]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr, widen (k := 12) off.isLt, widen hb]
      simp [dispatch, ite_eq_iff, reg]
      bv_decide

end ArmPilot
