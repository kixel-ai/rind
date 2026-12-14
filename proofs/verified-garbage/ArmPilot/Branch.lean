module
public import ArmPilot.Scalar
import Std.Tactic.BVDecide

@[expose] public section
namespace ArmPilot
open VG.AArch64
open Rind.AArch64 (branchWord jumpWord)

private def branchFields (off : BitVec 19) : Rind.AArch64.Cond → Fields
  | .vg (.zero sz r) => .cbz (reg r) off 0 (if sz == .x then 1 else 0)
  | .vg (.nonzero sz r) => .cbnz (reg r) off 1 (if sz == .x then 1 else 0)
  | .flags cc => .bcond (.ofNat 4 (Enc.cond cc)) off

private theorem branch_word (c : Rind.AArch64.Cond) (off : Int)
    (h : -2^18 ≤ off ∧ off < 2^18) :
    ∃ w : BitVec 32, branchWord c off = some w.toNat ∧
      dispatch w = some (branchFields (.ofInt 19 off) c) := by
  have hi : (off % 2^19).toNat < 2^19 := by omega
  have field : BitVec.ofInt 19 off = .ofNat 19 (off % 2^19).toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]
    rfl
  rw [field]
  cases c with
  | vg c =>
    cases c with
    | zero sz r | nonzero sz r =>
      have := reg_lt r
      cases sz <;>
        simp only [branchWord, ite_eq_left h, Enc.sf, Nat.shiftLeft_eq, Option.some.injEq] <;> apply pack
      all_goals first
        | solve | repeat' first | apply Nat.or_lt_two_pow | omega
        | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, gpr, widen hi]
          simp [dispatch, ite_eq_iff, branchFields, reg]
          bv_decide
  | flags cc =>
    have hc : Enc.cond cc < 2^4 := by cases cc <;> decide
    simp only [branchWord, ite_eq_left h, Nat.shiftLeft_eq, Option.some.injEq]
    apply pack
    · repeat' first | apply Nat.or_lt_two_pow | omega
    · simp only [BitVec.ofNat_or, BitVec.ofNat_mul, widen hc, widen hi]
      simp [dispatch, ite_eq_iff, branchFields]
      bv_decide

private theorem jump_word (off : Int) (h : -2^25 ≤ off ∧ off < 2^25) :
    ∃ w : BitVec 32, jumpWord off = some w.toNat ∧ dispatch w = some (.b (.ofInt 26 off) 0) := by
  have hi : (off % 2^26).toNat < 2^26 := by omega
  have field : BitVec.ofInt 26 off = .ofNat 26 (off % 2^26).toNat := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi]
    rfl
  simp only [field, jumpWord, ite_eq_left h, Option.some.injEq]
  apply pack
  · repeat' first | apply Nat.or_lt_two_pow | omega
  · simp only [BitVec.ofNat_or, widen hi]
    simp [dispatch, ite_eq_iff]
    bv_decide

private theorem displacement {n : Nat} (pos : 0 < n) (fit : n + 2 ≤ 64) (off : Int)
    (h : -2^(n-1) ≤ off ∧ off < 2^(n-1)) :
    sign_extend (BitVec.ofInt n off ++ 0#2) 64 = BitVec.ofInt 64 (4 * off) := by
  unfold sign_extend
  rw [← BitVec.ofInt_toInt (x := (BitVec.ofInt n off ++ 0#2).signExtend 64),
    BitVec.toInt_signExtend_of_le fit, BitVec.toInt_append_zero,
    BitVec.toInt_ofInt_eq_self pos h.1 h.2]
  rfl

/-- A signed offset counts words from the branch itself, even for a back edge. -/
def target (a : Machine) (off : Int) (taken : Bool) : Machine :=
  { a with pc := a.pc + (if taken then BitVec.ofInt 64 (4 * off) else 4) }

theorem jump (off : Int) (h : -2^25 ≤ off ∧ off < 2^25) :
    ∃ w : BitVec 32, jumpWord off = some w.toNat ∧
      ∀ a, step execute w a = some (target a off true) := by
  obtain ⟨w, hw, dec⟩ := jump_word off h
  refine ⟨w, hw, fun a => ?_⟩
  simp [step, dec, Fields.branch]
  simp only [execute, run,
    decode_b_uncond_aarch64_instrs_branch_unconditional_immediate,
    displacement (n := 26) (by decide) (by decide) off h]
  rfl

private theorem condition (cc : CondCode) (s : State) (a : Machine) (h : a.nzcv = flags s) :
    (ConditionHolds (.ofNat 4 (Enc.cond cc))).run a = some (cc.holds s, a) := by
  cases cc <;> simp [ConditionHolds, Enc.cond, StateT.run_bind, StateT.run_get,
    h, flags, CondCode.holds] <;>
    generalize s.nf = n, s.zf = z, s.c = c, s.vf = v <;>
    revert n z c v <;> decide +kernel

private theorem compare_result (a : Machine) (off : Int) (zero iszero : Bool) :
    ((if zero == iszero then do
        let pc ← PC_read ()
        BranchTo (pc + BitVec.ofInt 64 (4 * off)) .BranchType_DIR true
      else BranchNotTaken .BranchType_DIR true).run a).map Prod.snd =
      some (target a off (if iszero then zero else !zero)) := by
  cases zero <;> cases iszero <;> rfl

theorem branch (c : Rind.AArch64.Cond) (off : Int) (h : -2^18 ≤ off ∧ off < 2^18) :
    ∃ w : BitVec 32, branchWord c off = some w.toNat ∧
      ∀ s a taken, Related s.vg a → Rind.AArch64.isa.eval c s = some taken →
        step execute w a = some (target a off taken) := by
  obtain ⟨w, hw, dec⟩ := branch_word c off h
  refine ⟨w, hw, ?_⟩
  intro s a taken rel ok
  have disp := displacement (n := 19) (by decide) (by decide) off h
  cases c with
  | flags cc =>
    change some (cc.holds s.vg) = some taken at ok
    have hc := condition cc s.vg a rel.nzcv
    simp [step, dec, branchFields, Fields.branch]
    simp only [execute, run,
      decode_b_cond_aarch64_instrs_branch_conditional_cond,
      execute_aarch64_instrs_branch_conditional_cond, disp, StateT.run_bind, hc,
      Option.bind_eq_bind, Option.bind_some, Option.some.inj ok]
    cases taken <;> rfl
  | vg c =>
    cases c with
    | zero sz r | nonzero sz r =>
      simp only [eval, Option.some.injEq, State.read] at ok
      cases sz
      all_goals
        simp [step, dec, branchFields, Fields.branch]
        simp only [execute, run, disp,
          decode_cbnz_aarch64_instrs_branch_conditional_compare,
          execute_aarch64_instrs_branch_conditional_compare, reg_nat, X_read, normal,
          StateT.run_bind, Option.bind_eq_bind, Bool.false_eq_true, ↓reduceIte]
        simp only [StateT.run, Option.bind_some, rel.gpr]
        subst taken
        exact compare_result a off _ _

end ArmPilot
