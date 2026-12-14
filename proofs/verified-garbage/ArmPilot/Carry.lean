module
public import ArmPilot.Scalar
import Std.Tactic.BVDecide

public section
namespace ArmPilot
open VG.AArch64

set_option maxHeartbeats 800000 in
private theorem carry_words (sz : Size) (d n m : Reg) :
    let sf : BitVec 1 := if sz == .x then 1 else 0
    Decodes (.adc sz d n m) (.adc (reg d) (reg n) (reg m) 0 0 sf) ∧
    Decodes (.adcs sz d n m) (.adcs (reg d) (reg n) (reg m) 1 0 sf) ∧
    Decodes (.sbc sz d n m) (.sbc (reg d) (reg n) (reg m) 0 1 sf) ∧
    Decodes (.sbcs sz d n m) (.sbcs (reg d) (reg n) (reg m) 1 1 sf) ∧
    RindDecodes (.adcZr d n) (.adc (reg d) (reg n) 31 0 0 1) := by
  have := reg_lt d
  have := reg_lt n
  have := reg_lt m
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals try (clear sz)
  all_goals try cases sz
  all_goals
    simp only [Decodes, RindDecodes, Rind.AArch64.Instr.encode, Instr.encode, Enc.rdnm, Enc.sf,
      Enc.r31, Option.some.injEq, List.cons.injEq, and_true]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr]
      simp [dispatch, ite_eq_iff, reg]
      bv_decide

theorem adcZr_word (d n : Reg) :
    RindDecodes (.adcZr d n) (.adc (reg d) (reg n) 31 0 0 1) :=
  (carry_words .x d n d).2.2.2.2

theorem Related.carryBit {s a} (h : Related s a) :
    a.nzcv.extractLsb' 1 1 = BitVec.ofBool s.c := by
  rw [h.nzcv, flags]
  generalize s.nf = n, s.zf = z, s.c = c, s.vf = v
  revert n z c v
  decide +kernel

theorem carry_refines (sz : Size) (d n m : Reg) :
    Refines execute (.adc sz d n m) ∧ Refines execute (.adcs sz d n m) ∧
    Refines execute (.sbc sz d n m) ∧ Refines execute (.sbcs sz d n m) := by
  obtain ⟨adc, adcs, sbc, sbcs, _⟩ := carry_words sz d n m
  refine ⟨adc.refines rfl ?_, adcs.refines rfl ?_, sbc.refines rfl ?_, sbcs.refines rfl ?_⟩
  all_goals
    intro s a t h _ ok
    simp only [exec, Option.some.injEq] at ok
    subst t
  · refine ⟨_, ?_, h.write sz d (s.read sz n + s.read sz m + BitVec.ofNat _ s.c.toNat)⟩
    simp only [execute, run, decode_adc_aarch64_instrs_integer_arithmetic_add_sub_carry,
      execute_aarch64_instrs_integer_arithmetic_add_sub_carry, reg_nat, X_read, X_set, normal]
    rw [← carry_sum, ← h.carryBit]
    simp only [State.read, ← h.gpr]
    cases sz <;> rfl
  · refine ⟨_, ?_, h.withCarry sz d (s.read sz n) (s.read sz m) s.c⟩
    simp only [execute, run, decode_adc_aarch64_instrs_integer_arithmetic_add_sub_carry,
      execute_aarch64_instrs_integer_arithmetic_add_sub_carry, reg_nat, X_read, X_set, normal,
      State.read, ← h.gpr, ← h.carryBit]
    cases sz <;> rfl
  · refine ⟨_, ?_, h.write sz d (s.read sz n + ~~~s.read sz m + BitVec.ofNat _ s.c.toNat)⟩
    simp only [execute, run, decode_adc_aarch64_instrs_integer_arithmetic_add_sub_carry,
      execute_aarch64_instrs_integer_arithmetic_add_sub_carry, reg_nat, X_read, X_set, normal]
    rw [← carry_sum, ← h.carryBit]
    simp only [State.read, ← h.gpr]
    cases sz <;> rfl
  · refine ⟨_, ?_, h.withCarry sz d (s.read sz n) (~~~s.read sz m) s.c⟩
    simp only [execute, run, decode_adc_aarch64_instrs_integer_arithmetic_add_sub_carry,
      execute_aarch64_instrs_integer_arithmetic_add_sub_carry, reg_nat, X_read, X_set, normal,
      State.read, ← h.gpr, ← h.carryBit]
    cases sz <;> rfl

end ArmPilot
