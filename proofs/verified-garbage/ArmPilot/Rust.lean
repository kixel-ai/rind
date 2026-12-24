module
public import ArmPilot.Pair
import Std.Tactic.BVDecide

public section
namespace ArmPilot
open VG.AArch64

/-- Rind's scaled Fin 64 offset encodes the same STP Q as VG's byte offset. -/
theorem stpQ_refines (t u : VReg) (n : Reg) (k : Fin 64) :
    RindRefines execute (.stpQ t u n k) := by
  have bound : 16 * k.val % 16 = 0 ∧ 16 * k.val ≤ 1008 := by omega
  obtain ⟨w, enc, run⟩ := (quad_store t u n (16 * k.val) bound).rind
  refine ⟨w, ?_, ?_⟩
  · change (Instr.stpq t u n (16 * k.val)).encode = _ at enc
    simp only [Instr.encode, ite_eq_left bound] at enc
    have h : (↑(16 * k.val : Nat) : Int) % 16 = 0 ∧
        -1024 ≤ (↑(16 * k.val : Nat) : Int) ∧ (↑(16 * k.val : Nat) : Int) < 1024 := by omega
    simp only [Rind.AArch64.Instr.encode, Rind.AArch64.Instr.encode.qpair, ite_eq_left h,
      show (((↑(16 * k.val : Nat) : Int) / 16) % 128).toNat = 16 * k.val / 16 by omega,
      Nat.shiftLeft_eq]
    exact enc
  intro s a b rel _ ok
  apply run s a b rel trivial
  simp only [Rind.AArch64.exec, exec, ite_eq_left bound]
  exact ok

private theorem negW_word (d m : Reg) :
    RindDecodes (.negW d m) (.sub (reg d) 31 0 (reg m) 0 0 1 0) := by
  have := reg_lt d
  have := reg_lt m
  simp [RindDecodes, Rind.AArch64.Instr.encode, Nat.shiftLeft_eq]
  apply pack
  · repeat' first | apply Nat.or_lt_two_pow | omega
  · simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr]
    simp [dispatch, ite_eq_iff, reg]
    bv_decide

theorem negW_refines (d m : Reg) : RindRefines execute (.negW d m) := by
  apply (negW_word d m).refines rfl
  intro s a t h ok
  simp only [Rind.AArch64.exec, Option.some.injEq] at ok
  subst t
  refine ⟨_, ?_, liftResult h (h.write .w d (-(s.vg.read .w m)))⟩
  simp only [execute, run, decode_add_addsub_shift_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg,
    execute_aarch64_instrs_integer_arithmetic_add_sub_shiftedreg, ShiftReg, reg_nat, X_read, X_set, normal]
  change some (a.writeX d.index ((AddWithCarry 0
    (~~~(((a.x m.index).setWidth 32) <<< 0)) 1).1.setWidth 64)) = _
  rw [minus]
  simp [h.gpr, State.read, Size.bits]

private theorem ldrbSp_word (t : Reg) (k : Fin 4096) :
    RindDecodes (.ldrbSp t k) (.ldrb (reg t) 31 (.ofNat 12 k.val) 1 0) := by
  have := reg_lt t
  simp [RindDecodes, Rind.AArch64.Instr.encode, Nat.shiftLeft_eq]
  apply pack
  · repeat' first | apply Nat.or_lt_two_pow | omega
  · simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr, widen (k := 12) k.isLt]
    simp [dispatch, ite_eq_iff, reg]
    bv_decide

theorem ldrbSp_refines (t : Reg) (k : Fin 4096) : RindRefines execute (.ldrbSp t k) := by
  apply (ldrbSp_word t k).refines rfl
  intro s a b h ok
  simp only [Rind.AArch64.exec, Option.ite_none_right_eq_some, State.load,
    Option.map_eq_some_iff, Option.some.injEq] at ok
  obtain ⟨al, _, ⟨_, rfl⟩, rfl⟩ := ok
  have aligned : a.sp.toNat % 16 = 0 := h.sp ▸ al
  let p := s.vg.sp + BitVec.ofNat 64 k.val
  let v := (s.vg.mem.read p 1).setWidth 32
  have r := h.write .w t v
  refine ⟨{ a.writeX t.index (v.setWidth 64) with trace := a.trace ++ [p] }, ?_,
    liftResult h ⟨⟨r.gpr, r.sp, r.nzcv, r.dit, r.low, r.mem⟩, ⟨r.x18, r.vl, r.pc, rfl⟩, r.x29⟩⟩
  have imm : (⟨k⟩ : BitVec 12).setWidth 64 = BitVec.ofNat 64 k.val :=
    by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat]
  simp only [execute, run, decode_ldr_imm_gen_aarch64_instrs_memory_single_general_immediate_unsigned,
    execute_aarch64_instrs_memory_single_general_immediate_signed_post_idx, reg_nat, X_set, normal]
  simp [StateT.run_bind, sp_ok aligned]
  simp only [StateT.run, SP_read, Option.bind_some, Function.comp_apply, h.sp, imm, Mem_read,
    Machine.writeX, h.mem, v]
  rfl

end ArmPilot
