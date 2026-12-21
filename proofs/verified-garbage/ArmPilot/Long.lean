module
public import ArmPilot.Permute
import Std.Tactic.BVDecide

@[expose] public section
namespace ArmPilot
open VG.AArch64

set_option maxHeartbeats 1000000

def sourcePart (hi : Bool) (z : BitVec 2048) :=
  if hi then (z.setWidth 128).extractLsb' 64 64 else z.setWidth 64

theorem extractHigh (z : BitVec n) (i w : Nat) (h : i+w ≤ 64) :
    (z.extractLsb' 64 64).extractLsb' i w = z.extractLsb' (i+64) w := by
  ext j hj
  simp [show i+j < 64 by omega, show 64+(i+j) = i+64+j by omega]

private theorem halves (hi : Bool) (z : BitVec 2048) (i : Nat) (h : i < 4) :
    vhalf (z.setWidth 128) ((if hi then 4 else 0) + i) =
      (sourcePart hi z).extractLsb' (i*16) 16 := by
  cases hi <;> simp (disch := omega) [vhalf, sourcePart, extractHigh,
    BitVec.extractLsb'_setWidth_of_le, Nat.add_mul, Nat.mul_comm, Nat.add_comm]

private theorem words (hi : Bool) (z : BitVec 2048) (i : Nat) (h : i < 2) :
    vword (z.setWidth 128) (if hi then i+2 else i) =
      (sourcePart hi z).extractLsb' (i*32) 32 := by
  cases hi <;> simp (disch := omega) [vword, sourcePart, extractHigh,
    BitVec.extractLsb'_setWidth_of_le, Nat.add_mul, Nat.mul_comm]

private theorem unsigned (x y : BitVec 16) :
    x.setWidth 32 * y.setWidth 32 = BitVec.ofNat 32 (x.toNat * y.toNat) := by
  rw [BitVec.ofNat_mul]
  congr 1 <;> apply BitVec.eq_of_toNat_eq <;> simp [BitVec.toNat_setWidth]

private theorem signed (x y : BitVec 32) :
    x.signExtend 64 * y.signExtend 64 = BitVec.ofInt 64 (x.toInt * y.toInt) := by
  rw [BitVec.ofInt_mul]
  rfl

theorem umlalH_refines (hi : Bool) (d n m : VReg) : Refines execute (.vop (.umlalH hi d n m)) := by
  let sum (s : State) (i : Nat) :=
    let j := (if hi then 4 else 0) + i
    vword (s.v d) i + (vhalf (s.v n) j).setWidth 32 * (vhalf (s.v m) j).setWidth 32
  apply simd_refines (d := d) (value := fun s => lanes (sum s) 3)
    (widen_product_words hi d n m).2.2.1 rfl (fun s => by rw [pack_words]; rfl)
  intro s a h
  simp (disch := decide) only [execute, run, lanes,
    decode_smlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum,
    vec_nat, sum, ← h.low, halves, unsigned]
  cases hi <;> rfl

theorem smulLong_refines (op : Rind.AArch64.SMulLong) (hi : Bool) (d n m : VReg) :
    RindRefines execute (.smulLong op hi d n m) := by
  apply ((widen_product_words hi d n m).2.2.2 op).refines (by cases op <;> rfl)
  intro s a t h ok
  simp only [Rind.AArch64.exec, Option.some.injEq] at ok
  subst t
  have hv := liftResult h (h.setV d ((op.eval hi (s.vg.v d) (s.vg.v n) (s.vg.v m)).setWidth 2048))
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq] at hv
  refine ⟨_, ?_, hv⟩
  cases op <;> simp (disch := decide) only [execute, run, longFields, vec_nat,
    decode_smlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_accum,
    decode_smull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_product,
    Rind.AArch64.SMulLong.eval, ← h.low, words, signed]
  all_goals cases hi <;> rfl

end ArmPilot
