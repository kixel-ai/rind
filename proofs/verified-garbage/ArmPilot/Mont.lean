module
public import ArmPilot.Rind

public section
namespace ArmPilot
open VG.AArch64

/-! Register and SP forms of bn_mul_mont. Loads, stores and TST are with
their families in Data, Transfer and Pair, which hold the shared helpers. -/

theorem nop_refines : RindRefines execute .nop := by
  apply mont_nop.refines rfl
  intro s a t h ok
  simp only [Rind.AArch64.exec, Option.some.injEq] at ok
  subst t
  exact ⟨a, rfl, ⟨⟨⟨h.gpr, h.sp, h.nzcv, h.dit, h.low, h.mem⟩, h.fp⟩,
    ⟨rfl, rfl, rfl, by simp [accesses, Rind.AArch64.addrs]⟩⟩⟩

theorem movSp_refines (n : Option Reg) : RindRefines execute (.movSp n) := by
  cases n with
  | none =>
    apply mont_fp_sp.refines rfl
    intro s a t h ok
    simp only [Rind.AArch64.exec, Option.elim, Option.some.injEq] at ok
    subst t
    have hrun : execute (.add 31 29 0 0 0 0 1) a = some { a with sp := s.x29 } := by
      change some { a with sp := (AddWithCarry ((a.x 29).setWidth 64) 0 0).1.setWidth 64 } = _
      rw [plus]
      simp [h.fp]
    exact ⟨_, hrun, ⟨⟨⟨h.gpr, rfl, h.nzcv, h.dit, h.low, h.mem⟩, h.fp⟩,
      ⟨rfl, rfl, rfl, by simp [accesses, Rind.AArch64.addrs]⟩⟩⟩
  | some r =>
    apply (mont_regs r r r).1.refines rfl
    intro s a t h ok
    simp only [Rind.AArch64.exec, Option.elim, Option.some.injEq] at ok
    subst t
    have hrun : execute (.add 31 (reg r) 0 0 0 0 1) a = some { a with sp := s.vg.gpr r } := by
      simp only [execute, run, decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate,
        execute_aarch64_instrs_integer_arithmetic_add_sub_immediate, reg_nat, X_read, normal]
      change some { a with sp := (AddWithCarry ((a.x r.index).setWidth 64) 0 0).1.setWidth 64 } = _
      rw [plus]
      simp [h.gpr]
    exact ⟨_, hrun, ⟨⟨⟨h.gpr, rfl, h.nzcv, h.dit, h.low, h.mem⟩, h.fp⟩,
      ⟨rfl, rfl, rfl, by simp [accesses, Rind.AArch64.addrs]⟩⟩⟩

theorem subToSp_refines (n : Reg) (k : Fin 4096) : RindRefines execute (.subToSp n k) := by
  apply (mont_imms n n n 0 0 k).2.2.refines rfl
  intro s a t h ok
  simp only [Rind.AArch64.exec, Option.some.injEq] at ok
  subst t
  have hrun : execute (.subImm 31 (reg n) (.ofNat 12 k.val) 0 0 1 1) a =
      some { a with sp := s.vg.gpr n - BitVec.ofNat 64 k.val } := by
    simp only [execute, run, decode_add_addsub_imm_aarch64_instrs_integer_arithmetic_add_sub_immediate,
      execute_aarch64_instrs_integer_arithmetic_add_sub_immediate, reg_nat, X_read, normal]
    change some { a with sp := (AddWithCarry ((a.x n.index).setWidth 64)
      (~~~(extend (BitVec.ofNat 12 k.val) 64)) 1).1.setWidth 64 } = _
    rw [BitVec.setWidth_eq, BitVec.setWidth_eq, minus, h.gpr,
      show extend (BitVec.ofNat 12 k.val) 64 = BitVec.ofNat 64 k.val from
        BitVec.setWidth_ofNat_of_le_of_lt (by decide) k.isLt]
  exact ⟨_, hrun, ⟨⟨⟨h.gpr, rfl, h.nzcv, h.dit, h.low, h.mem⟩, h.fp⟩,
    ⟨rfl, rfl, rfl, by simp [accesses, Rind.AArch64.addrs]⟩⟩⟩

theorem cmpFp_refines (n : Reg) : RindRefines execute (.cmpFp n) := by
  apply (mont_regs n n n).2.1.refines rfl
  intro s a t h ok
  simp only [Rind.AArch64.exec, Option.some.injEq] at ok
  subst t
  refine ⟨_, ?_, compareFlags h (s.vg.gpr n) s.x29 true⟩
  simp only [execute, run, decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg,
    execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, ShiftReg, reg_nat, X_read, normal]
  change some { a with nzcv := (AddWithCarry ((a.x n.index).setWidth 64)
    (~~~(((a.x 29).setWidth 64) <<< 0)) 1).2 } = _
  simp [h.gpr, h.fp]

theorem adcsZeroLeft_refines (d m : Reg) : RindRefines execute (.adcsZeroLeft d m) := by
  apply (mont_regs d m m).2.2.1.refines rfl
  intro s a t h ok
  simp only [Rind.AArch64.exec, Option.some.injEq] at ok
  subst t
  refine ⟨_, ?_, liftResult h (h.withCarry .x d 0 (s.vg.gpr m) s.vg.c)⟩
  simp only [execute, run, decode_adc_aarch64_instrs_integer_arithmetic_add_sub_carry,
    execute_aarch64_instrs_integer_arithmetic_add_sub_carry, reg_nat, X_read, X_set, normal, ← h.gpr,
    ← h.carryBit]
  rfl

-- EXTR with Rn = XZR shifts in zeros from the high half.
private theorem zero_extract (x : BitVec 64) (k : Nat) :
    ((0 : BitVec 64) ++ x).extractLsb' k 64 = x >>> k := by
  ext i hi
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, BitVec.getLsbD_ushiftRight]
  simp only [hi, decide_true, Bool.true_and]
  split
  · rfl
  · rw [BitVec.getLsbD_of_ge x _ (by omega)]
    simp

theorem extrZeroLeft_refines (d m : Reg) (k : Fin 64) : RindRefines execute (.extrZeroLeft d m k) := by
  apply (mont_imms d m d 0 k 0).2.1.refines rfl
  intro s a t h ok
  simp only [Rind.AArch64.exec, Option.some.injEq] at ok
  subst t
  have lo : (BitVec.ofNat 6 k.val).toNat = k.val := Nat.mod_eq_of_lt k.isLt
  rw [← zero_extract]
  refine ⟨_, ?_, liftResult h (h.write .x d _)⟩
  simp only [execute, run, decode_extr_aarch64_instrs_integer_ins_ext_extract_immediate,
    execute_aarch64_instrs_integer_ins_ext_extract_immediate, reg_nat, X_read, X_set, normal, lo, ← h.gpr]
  rfl

theorem movZero_refines (d : Reg) : RindRefines execute (.movZero d) := by
  apply (mont_regs d d d).2.2.2.refines rfl
  intro s a t h ok
  simp only [Rind.AArch64.exec, Option.some.injEq] at ok
  subst t
  refine ⟨_, ?_, liftResult h (h.write .x d 0)⟩
  simp only [execute, run, decode_and_log_shift_aarch64_instrs_integer_logical_shiftedreg,
    execute_aarch64_instrs_integer_logical_shiftedreg, ShiftReg, reg_nat, X_read, X_set, normal]
  rfl

end ArmPilot
