module
public import ArmPilot.Rind
import Std.Tactic.BVDecide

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

theorem addFromSp_refines (d m : Reg) : RindRefines execute (.addFromSp d m) := by
  apply (mont_new_words d m d d d 0 0 0 0).1.refines rfl
  intro s a t h ok
  simp only [Rind.AArch64.exec, Option.some.injEq] at ok
  subst t
  have hrun : execute (.addFromSp (reg d) 31 0 3 (reg m) 0 0 1) a =
      some (a.writeX d.index (BitVec.setWidth 64 (a.sp + a.x m.index))) := by
    simp only [execute, run, decode_add_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg,
      execute_aarch64_instrs_integer_arithmetic_add_sub_extendedreg, reg_nat, X_read, X_set, normal]
    have hm : m.index ≠ 31 := by have := reg_lt m; omega
    simp [DecodeRegExtend, ExtendReg]
    simp [StateT.run, StateT.bind, StateT.pure, SP_read, X_read, hm, plus]
    simp [AddWithCarry, BitVec.ofNat_add]
  refine ⟨_, hrun, ?_⟩
  simpa [h.sp, h.gpr, accesses, Rind.AArch64.addrs] using
    (liftResult h (h.write .x d (s.vg.sp + s.vg.gpr m)))

theorem subFromSp_refines (d m : Reg) (sh : Fin 5) : RindRefines execute (.subFromSp d m sh) := by
  apply (mont_new_words d m d d d sh 0 0 0).2.1.refines rfl
  intro s a t h ok
  simp only [Rind.AArch64.exec, Option.some.injEq] at ok
  subst t
  have hrun : execute (.subFromSp (reg d) 31 (.ofNat 3 sh.val) 3 (reg m) 0 1 1) a =
      some (a.writeX d.index (BitVec.setWidth 64 (a.sp - (a.x m.index <<< sh.val)))) := by
    simp only [execute, run, decode_sub_addsub_ext_aarch64_instrs_integer_arithmetic_add_sub_extendedreg,
      execute_aarch64_instrs_integer_arithmetic_add_sub_extendedreg, reg_nat, X_read, X_set, normal]
    have hm : m.index ≠ 31 := by have := reg_lt m; omega
    have hsh : ¬ 4 < sh.val % 8 := by omega
    have hlen : 64 - sh.val % 8 ≠ 0 := by omega
    simp [DecodeRegExtend, ExtendReg]
    simp [StateT.run, StateT.bind, StateT.pure, SP_read, X_read, hm, hsh, hlen, minus]
    change ∃ u : Unit, some (u, a.writeX d.index
      (AddWithCarry a.sp
        (~~~(BitVec.setWidth 64
          (BitVec.setWidth (min 64 (64 - (BitVec.ofNat 3 sh.val).toNat)) (a.x m.index) ++
            0#(BitVec.ofNat 3 sh.val).toNat))) 1#1).1) =
      some (u, a.writeX d.index (a.sp - (a.x m.index <<< sh.val)))
    refine ⟨(), ?_⟩
    have one : (1#1 : BitVec 1) = 1 := by decide
    have shift (v : BitVec 64) : v <<< sh.val =
        BitVec.setWidth 64 (BitVec.setWidth
          (min 64 (64 - (BitVec.ofNat 3 sh.val).toNat)) v ++
          0#(BitVec.ofNat 3 sh.val).toNat) := by
      have hs : sh.val = 0 ∨ sh.val = 1 ∨ sh.val = 2 ∨ sh.val = 3 ∨ sh.val = 4 := by omega
      rcases hs with hs | hs | hs | hs | hs
      · rw [hs]
        simp
      · rw [hs]
        change v <<< 1 = BitVec.setWidth 64 (BitVec.setWidth 63 v ++ 0#1)
        rw [BitVec.setWidth_append_of_eq (x := BitVec.setWidth 63 v) (y := 0#1) (w' := 1) (by decide),
          BitVec.setWidth_eq_extractLsb' (x := v) (w := 63) (by decide)]
        exact BitVec.shiftLeft_eq_concat_of_lt (by decide)
      · rw [hs]
        change v <<< 2 = BitVec.setWidth 64 (BitVec.setWidth 62 v ++ 0#2)
        rw [BitVec.setWidth_append_of_eq (x := BitVec.setWidth 62 v) (y := 0#2) (w' := 2) (by decide),
          BitVec.setWidth_eq_extractLsb' (x := v) (w := 62) (by decide)]
        exact BitVec.shiftLeft_eq_concat_of_lt (by decide)
      · rw [hs]
        change v <<< 3 = BitVec.setWidth 64 (BitVec.setWidth 61 v ++ 0#3)
        rw [BitVec.setWidth_append_of_eq (x := BitVec.setWidth 61 v) (y := 0#3) (w' := 3) (by decide),
          BitVec.setWidth_eq_extractLsb' (x := v) (w := 61) (by decide)]
        exact BitVec.shiftLeft_eq_concat_of_lt (by decide)
      · rw [hs]
        change v <<< 4 = BitVec.setWidth 64 (BitVec.setWidth 60 v ++ 0#4)
        rw [BitVec.setWidth_append_of_eq (x := BitVec.setWidth 60 v) (y := 0#4) (w' := 4) (by decide),
          BitVec.setWidth_eq_extractLsb' (x := v) (w := 60) (by decide)]
        exact BitVec.shiftLeft_eq_concat_of_lt (by decide)
    rw [one, minus, ← shift]
  refine ⟨_, hrun, ?_⟩
  simpa [h.sp, h.gpr, accesses, Rind.AArch64.addrs] using
    (liftResult h (h.write .x d (s.vg.sp - (s.vg.gpr m <<< sh.val))))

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

end ArmPilot
