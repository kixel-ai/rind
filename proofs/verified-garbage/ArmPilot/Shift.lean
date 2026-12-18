module
public import ArmPilot.Lanes
import Std.Tactic.BVDecide

public section
namespace ArmPilot
open VG.AArch64

set_option maxHeartbeats 2000000

private def encoded (op : VShiftOp) (w sh : Nat) :=
  match op with
  | .shl | .sli => w + sh
  | .sshr | .ushr | .usra | .sri => 2*w - sh

private def fields (op : VShiftOp) (d n : VReg) (imm : BitVec 7) : Fields :=
  let h := imm.extractLsb' 3 4
  let b := imm.extractLsb' 0 3
  match op with
  | .shl => .shl (vec d) (vec n) b h 1
  | .sli => .sli (vec d) (vec n) b h 1
  | .sri => .sri (vec d) (vec n) b h 1
  | .sshr => .sshr (vec d) (vec n) 0 0 b h 0 1
  | .usra => .ushr (vec d) (vec n) 1 0 b h 1 1
  | .ushr => .ushr (vec d) (vec n) 0 0 b h 1 1

private theorem interval (op : VShiftOp) (a : VArr) (sh : Nat) (h : op.ok a.esize sh) :
    a.esize ≤ encoded op a.esize sh ∧ encoded op a.esize sh < 2*a.esize := by
  cases op <;> simp [encoded, VShiftOp.ok] at h ⊢ <;> omega

private theorem shift_word (op : VShiftOp) (a : VArr) (d n : VReg) (sh : Nat) (plain : op ≠ .usra) (h : op.ok a.esize sh) :
    Decodes (.vop (.shift op a d n sh)) (fields op d n (.ofNat 7 (encoded op a.esize sh))) := by
  have := vec_lt d
  have := vec_lt n
  have bounds : 8 ≤ a.esize ∧ a.esize ≤ 64 := by cases a <;> decide
  have range := interval op a sh h
  have lt : encoded op a.esize sh < 2^7 := by omega
  have nz : (BitVec.ofNat 7 (encoded op a.esize sh)).extractLsb' 3 4 ≠ 0 := by
    intro zero
    have eq := congrArg BitVec.toNat zero
    simp [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at eq
    omega
  cases op <;> try contradiction
  all_goals simp only [encoded] at lt nz ⊢ <;> simp [VShiftOp.ok] at h
  all_goals
    simp [Decodes, Instr.encode, VOp.encode, Enc.v2, h]
    apply pack
  all_goals first
    | solve | repeat' first | apply Nat.or_lt_two_pow | omega
    | simp only [BitVec.ofNat_or, BitVec.ofNat_mul, simd, widen lt]
      simp [dispatch, ite_eq_iff, vec, fields]
      bv_decide

private theorem decode_shift (a : VArr) (x : Nat) (h : a.esize ≤ x ∧ x < 2*a.esize) :
    let imm := BitVec.ofNat 7 x
    let hi := imm.extractLsb' 3 4
    (hi == 0#4) = false ∧ (hi.extractLsb' 3 1 ++ (1 : BitVec 1) == 2#2) = false ∧
    shiftSize hi = a.esize ∧ (hi ++ imm.extractLsb' 0 3).toNat = x := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply beq_eq_false_iff_ne.mpr
    intro eq
    have hn := congrArg BitVec.toNat eq
    simp [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow] at hn
    cases a <;> simp [VArr.esize] at h <;> omega
  · bv_decide
  · simp [shiftSize, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    cases a <;> simp [VArr.esize] at h ⊢ <;> (repeat' split) <;> omega
  · rw [show ∀ y : BitVec 7, y.extractLsb' 3 4 ++ y.extractLsb' 0 3 = y by decide +kernel]
    apply Nat.mod_eq_of_lt
    cases a <;> simp [VArr.esize] at h <;> omega

theorem shift_refines (op : VShiftOp) (a : VArr) (d n : VReg) (sh : Nat) (legal : op ≠ .usra ∧ op.ok a.esize sh) :
    Refines execute (.vop (.shift op a d n sh)) := by
  obtain ⟨plain, h⟩ := legal
  apply simd_refines (d := d) (value := fun s => a.map2 (op.eval sh) (s.v d) (s.v n))
    (shift_word op a d n sh plain h) (by cases op <;> rfl) (fun _ => by simp [VOp.eval, h])
  intro s b rel
  obtain ⟨nz, q, size, imm⟩ := decode_shift a _ (interval op a sh h)
  have le : sh ≤ 2 * a.esize := by cases op <;> simp [VShiftOp.ok] at h <;> omega
  rw [← map_lanes, ← rel.low, ← rel.low]
  cases op <;> try contradiction
  all_goals simp only [execute, run, fields, vec_nat, nz, q, size, imm,
    decode_shl_advsimd_aarch64_instrs_vector_shift_left_simd,
    decode_sli_advsimd_aarch64_instrs_vector_shift_left_insert_simd,
    decode_sri_advsimd_aarch64_instrs_vector_shift_right_insert_simd,
    decode_sshr_advsimd_aarch64_instrs_vector_shift_right_simd]
  all_goals
    simp only [encoded, Nat.add_sub_cancel_left, Nat.mul_comm a.esize 2, Nat.sub_sub_self le]
    rfl

end ArmPilot
