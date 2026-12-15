module
public import ArmPilot.Lanes
public import ArmPilot.VectorWords
import Std.Tactic.BVDecide

public section
namespace ArmPilot
open VG.AArch64

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem compare_refines (a : VArr) (d n m : VReg) :
    Refines execute (.vop (.cmeq a d n m)) ∧ ∀ op, Refines execute (.vop (.cmp op a d n m)) := by
  constructor
  · apply simd_refines (d := d) (value := fun s =>
      a.map2 (fun w x y => if x = y then BitVec.allOnes w else 0) (s.v n) (s.v m))
      (cmp_words a d n m).1 rfl (fun _ => rfl)
    intro s b h
    simp only [execute, run, decode_cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd,
      vec_nat, ← map_lanes, ← h.low]
    cases a <;> rfl
  · intro op
    apply simd_refines (d := d) (value := fun s =>
      a.map2 (fun w x y => if op.test x y then BitVec.allOnes w else 0) (s.v n) (s.v m))
      ((cmp_words a d n m).2 op) (by cases op <;> rfl) (fun _ => rfl)
    intro s b h
    cases op <;> simp only [execute, run, cmpFields, vec_nat, ← map_lanes, ← h.low,
      decode_cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd]
    all_goals cases a <;> rfl

theorem umin_refines (d n m : VReg) : Refines execute (.vop (.umin d n m)) := by
  apply simd_refines (d := d) (value := fun s =>
    VArr.s4.map2 (fun _ x y => if x.toNat ≤ y.toNat then x else y) (s.v n) (s.v m))
    (misc_words d n m).2.1 rfl (fun _ => rfl)
  intro s b h
  simp only [execute, run, decode_umin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single,
    vec_nat, ← map_lanes, ← h.low]
  rfl

private theorem sum_eq (a : VArr) (x : BitVec 128) :
    sumLanes x (128 / a.esize) a.esize = a.laneSum x := by
  have unpack {w : Nat} (v : BitVec w) (h : w ≤ 128) : (v.setWidth 128).toNat = v.toNat := by
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide) h))]
  cases a <;> simp (disch := decide) [sumLanes, VArr.laneSum, VArr.lanes, VArr.esize, vword,
    vdword, vbyte, vhalf, List.range_succ, unpack, Nat.mul_comm]

private theorem widen_sum (n w : Nat) (h : w ≤ 128) :
    (BitVec.ofNat 128 (n % 2^w)).setWidth 2048 = (BitVec.ofNat w n).setWidth 2048 := by
  have : BitVec.ofNat 128 (n % 2^w) = (BitVec.ofNat w n).setWidth 128 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat]
  rw [this, BitVec.setWidth_setWidth (by omega)]

theorem reduce_refines (a : VArr) (d n : VReg) (ha : a ≠ .d2) :
    Refines execute (.vop (.addv a d n)) ∧ Refines execute (.vop (.uaddlv a d n)) := by
  have bound : 2 * a.esize ≤ 128 := by cases a <;> decide
  constructor
  · apply simd_refines (d := d) (value := fun s => BitVec.ofNat 128 (a.laneSum (s.v n) % 2 ^ a.esize))
      (reduce_words a d n ha).1 rfl (fun _ => by simp [VOp.eval, ha])
    intro s b h
    rw [widen_sum _ _ (by omega), ← sum_eq, ← h.low]
    simp only [execute, run, decode_addv_advsimd_aarch64_instrs_vector_reduce_add_simd, vec_nat]
    cases a <;> first | contradiction | rfl
  · apply simd_refines (d := d) (value := fun s => BitVec.ofNat 128 (a.laneSum (s.v n) % 2 ^ (2 * a.esize)))
      (reduce_words a d n ha).2 rfl (fun _ => by simp [VOp.eval, ha])
    intro s b h
    rw [widen_sum _ _ bound, ← sum_eq, ← h.low]
    simp only [execute, run, decode_uaddlv_advsimd_aarch64_instrs_vector_reduce_add_long, vec_nat]
    cases a <;> first | contradiction | rfl

end ArmPilot
