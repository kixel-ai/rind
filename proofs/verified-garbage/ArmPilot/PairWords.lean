module
public import ArmPilot.Encode
import Std.Tactic.BVDecide

public section
namespace ArmPilot
open VG.AArch64

set_option maxHeartbeats 1200000

theorem pair_words (t u n : Reg) (off : Nat) (h : off % 8 = 0 ∧ off ≤ 504) :
    let k := BitVec.ofNat 7 (off / 8)
    Decodes (.ldp t u n off) (.ldp (reg t) (reg n) (reg u) k 1 2) ∧
    Decodes (.stp t u n off) (.stp (reg t) (reg n) (reg u) k 0 2) ∧
    RindDecodes (.ldpPost t u n off) (.ldpPost (reg t) (reg n) (reg u) k 1 2) ∧
    RindDecodes (.stpZr t off) (.stp (reg t) 31 31 k 0 2) := by
  have := reg_lt t
  have := reg_lt u
  have := reg_lt n
  have lo : off / 8 < 2^7 := by omega
  have enc : off % 8 = 0 ∧ off < 512 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp only [Decodes, RindDecodes, Instr.encode, Rind.AArch64.Instr.encode, Enc.r31, Nat.shiftLeft_eq,
      ite_eq_left h, ite_eq_left enc, Option.some.injEq, List.cons.injEq, and_true]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr, widen lo]
      simp [dispatch, ite_eq_iff, reg]
      bv_decide

theorem stpq_words (t u : VReg) (n : Reg) (off : Nat) (h : off % 16 = 0 ∧ off ≤ 1008) :
    Decodes (.stpq t u n off) (.stpV (vec t) (reg n) (vec u) (.ofNat 7 (off / 16)) 0 2) := by
  have := vec_lt t
  have := vec_lt u
  have := reg_lt n
  have lo : off / 16 < 2^7 := by omega
  simp only [Decodes, Instr.encode, ite_eq_left h, Option.some.injEq, List.cons.injEq, and_true]
  apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd, gpr, widen lo]
      simp [dispatch, ite_eq_iff, vec, reg]
      bv_decide

theorem double_words (t u : VReg) (off : Nat) (h : off ≤ 512) :
    let k := BitVec.ofNat 7 (off / 8)
    RindDecodes (.ldpD t u off) (.ldpV (vec t) 31 (vec u) k 1 1) ∧
    RindDecodes (.stpD t u off) (.stpV (vec t) 31 (vec u) k 0 1) ∧
    RindDecodes (.ldpDPost t u off) (.ldpVPost (vec t) 31 (vec u) k 1 1) ∧
    RindDecodes (.stpDPre t u off) (.stpVPre (vec t) 31 (vec u) (.ofNat 7 ((128 - off / 8) % 128)) 0 1) := by
  have := vec_lt t
  have := vec_lt u
  have lo : off / 8 < 2^7 := by omega
  have neg : (128 - off / 8) % 128 < 2^7 := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp only [RindDecodes, Rind.AArch64.Instr.encode, Rind.AArch64.Instr.encode.dpair, Enc.r31,
      Nat.shiftLeft_eq, ite_eq_left lo, ite_eq_left neg, Option.some.injEq, List.cons.injEq, and_true]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd, widen lo, widen neg]
      simp [dispatch, ite_eq_iff, vec]
      bv_decide

theorem quad_words (t u : VReg) (n : Reg) (off : Int) (h : off % 16 = 0 ∧ -1024 ≤ off ∧ off < 1024) :
    let k := BitVec.ofNat 7 ((off / 16) % 128).toNat
    RindDecodes (.ldpQ t u n off) (.ldpV (vec t) (reg n) (vec u) k 1 2) ∧
    ∀ imm : Nat, off = imm →
      RindDecodes (.ldpQPost t u n imm) (.ldpVPost (vec t) (reg n) (vec u) k 1 2) ∧
      RindDecodes (.stpQPost t u n imm) (.stpVPost (vec t) (reg n) (vec u) k 0 2) := by
  have := vec_lt t
  have := vec_lt u
  have := reg_lt n
  have lo : ((off / 16) % 128).toNat < 2^7 := by omega
  refine ⟨?_, fun imm eq => ⟨?_, ?_⟩⟩
  all_goals
    simp only [RindDecodes, Rind.AArch64.Instr.encode, Rind.AArch64.Instr.encode.qpair]
    try rw [← eq]
    simp only [ite_eq_left h, Nat.shiftLeft_eq, Option.some.injEq, List.cons.injEq, and_true]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd, gpr, widen lo]
      simp [dispatch, ite_eq_iff, vec, reg]
      bv_decide

end ArmPilot
