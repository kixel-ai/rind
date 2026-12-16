module
public import ArmPilot.Encode
import Std.Tactic.BVDecide

public section
namespace ArmPilot
open VG.AArch64

set_option maxHeartbeats 1200000

/-! Decoded fields of the bn_mul_mont forms that reuse imported Sail clauses. -/

theorem mont_nop : RindDecodes .nop (.nop 0 0) := ⟨0xd503201f, rfl, rfl⟩

theorem mont_fp_sp : RindDecodes (.movSp none) (.add 31 29 0 0 0 0 1) := ⟨0x910003bf, rfl, rfl⟩

theorem mont_regs (d n m : Reg) :
    RindDecodes (.movSp (some n)) (.add 31 (reg n) 0 0 0 0 1) ∧
    RindDecodes (.cmpFp n) (.subs 31 (reg n) 0 29 0 1 1 1) ∧
    RindDecodes (.adcsZeroLeft d m) (.adcs (reg d) 31 (reg m) 1 0 1) ∧
    RindDecodes (.movZero d) (.orrR (reg d) 31 0 31 0 0 1 1) := by
  have := reg_lt d
  have := reg_lt n
  have := reg_lt m
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    simp [RindDecodes, Rind.AArch64.Instr.encode, Option.elim, Nat.shiftLeft_eq]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr]
      simp [dispatch, ite_eq_iff, reg]
      bv_decide

theorem mont_imms (d m n : Reg) (k : Fin 63) (lsb : Fin 64) (bytes : Fin 4096) :
    RindDecodes (.tstLow n k) (.andsI 31 (reg n) (.ofNat 6 k.val) 0 1 3 1) ∧
    RindDecodes (.extrZeroLeft d m lsb) (.extr (reg d) 31 (.ofNat 6 lsb.val) (reg m) 1 1) ∧
    RindDecodes (.subToSp n bytes) (.subImm 31 (reg n) (.ofNat 12 bytes.val) 0 0 1 1) := by
  have := reg_lt d
  have := reg_lt m
  have := reg_lt n
  have hk : k.val < 2^6 := by omega
  refine ⟨?_, ?_, ?_⟩
  all_goals
    simp [RindDecodes, Rind.AArch64.Instr.encode, Nat.shiftLeft_eq]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr, widen hk, widen (k := 6) lsb.isLt,
        widen (k := 12) bytes.isLt]
      simp [dispatch, ite_eq_iff, reg]
      bv_decide

theorem mont_transfers (t u n : Reg) (b : Rind.AArch64.Base) (post : Fin 256) (back : Fin 65)
    (off : Fin 64) :
    RindDecodes (.ldrPost t n post) (.ldrPost (reg t) (reg n) (.ofNat 9 post.val) 1 3) ∧
    RindDecodes (.stpBack t u n back)
      (.stp (reg t) (reg n) (reg u) (.ofNat 7 ((128 - back.val) % 128)) 0 2) ∧
    RindDecodes (.stpZeros b off) (.stp 31 (.ofNat 5 b.index) 31 (.ofNat 7 off.val) 0 2) := by
  have := reg_lt t
  have := reg_lt u
  have := reg_lt n
  have hp : post.val < 2^9 := by omega
  have hb : (128 - back.val) % 128 < 2^7 := by omega
  have ho : off.val < 2^7 := by omega
  have hi : b.index < 2^5 := by
    cases b with
    | sp => decide
    | reg r => have := reg_lt r; simp only [Rind.AArch64.Base.index]; omega
  refine ⟨?_, ?_, ?_⟩
  all_goals
    simp only [RindDecodes, Rind.AArch64.Instr.encode, Nat.shiftLeft_eq, Option.some.injEq,
      List.cons.injEq, and_true]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr, widen hp, widen hb, widen ho, widen hi]
      simp [dispatch, ite_eq_iff, reg]
      bv_decide

theorem mont_frame (save : Fin 33) (load : Fin 16) :
    RindDecodes (.saveFp save) (.stpPre 29 31 30 (.ofNat 7 ((128 - 2 * save.val) % 128)) 0 2) ∧
    RindDecodes (.loadFp load) (.ldrPost 29 31 (.ofNat 9 (16 * load.val)) 1 3) := by
  have hs : (128 - 2 * save.val) % 128 < 2^7 := by omega
  have hl : load.val < 2^4 := by omega
  -- The encoding shifts the unit count by 16, so relate both fields to one 4-bit atom.
  have nine : BitVec.ofNat 9 load.val = (BitVec.ofNat 4 load.val).setWidth 9 :=
    (BitVec.setWidth_ofNat_of_le_of_lt (by decide) hl).symm
  constructor
  all_goals
    simp only [RindDecodes, Rind.AArch64.Instr.encode, Nat.shiftLeft_eq, Option.some.injEq,
      List.cons.injEq, and_true]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, widen hs, widen hl, nine]
      simp [dispatch, ite_eq_iff]
      bv_decide

end ArmPilot
