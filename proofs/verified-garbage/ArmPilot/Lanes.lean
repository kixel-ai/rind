module
public import ArmPilot.TransferWords
public import ArmPilot.Rind
import Std.Tactic.BVDecide

public section
namespace ArmPilot
open VG.AArch64

set_option maxRecDepth 4096

private theorem map_lanes (a : VArr) (f : (w : Nat) → BitVec w → BitVec w → BitVec w)
    (x y : BitVec 128) :
    (lanes (fun i => f a.esize (x.extractLsb' (i * a.esize) a.esize)
      (y.extractLsb' (i * a.esize) a.esize)) (128 / a.esize - 1)).setWidth 128 = a.map2 f x y := by
  cases a <;> simp [VArr.esize, lanes, VArr.map2, vbyte, vhalf, vword, vdword, ofVBytes,
    ofVHalves, ofVWords, ofVDwords] <;> bv_decide

theorem vector_sum (arr : VArr) (d n m : VReg) :
    Refines execute (.vop (.add arr d n m)) ∧ Refines execute (.vop (.sub arr d n m)) := by
  obtain ⟨_, _, _, _, words⟩ := lane_arithmetic_words d n m
  constructor
  · apply simd_refines (d := d) (value := fun s => arr.map2 (fun _ x y => x + y) (s.v n) (s.v m))
      (words arr).1 rfl (fun _ => rfl)
    intro s a h
    simp only [execute, run, decode_add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd,
      vec_nat, ← map_lanes, ← h.low]
    cases arr <;> rfl
  · apply simd_refines (d := d) (value := fun s => arr.map2 (fun _ x y => x - y) (s.v n) (s.v m))
      (words arr).2 rfl (fun _ => rfl)
    intro s a h
    simp only [execute, run, decode_add_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_single_simd,
      vec_nat, ← map_lanes, ← h.low]
    cases arr <;> rfl

private theorem product (x y : BitVec 32) : BitVec.ofNat 32 (x.toNat * y.toNat) = x * y := by
  simp [BitVec.ofNat_mul]

private theorem accumulate (f : BitVec 32 → BitVec 32 → BitVec 32) (a x y : BitVec 128) :
    lanes (fun i => f (a.extractLsb' (i*32) 32) (BitVec.ofNat 32
      ((x.extractLsb' (i*32) 32).toNat * (y.extractLsb' (i*32) 32).toNat))) 3 =
      mapWords3 (fun acc b c => f acc (b * c)) a x y := by
  simp only [product]
  simp [mapWords3, lanes, vword, ofVWords]
  bv_decide

theorem vector_product (d n m : VReg) :
    Refines execute (.vop (.mul d n m)) ∧ Refines execute (.vop (.mla d n m)) ∧
    Refines execute (.vop (.mls d n m)) := by
  obtain ⟨mul, mla, mls, _⟩ := lane_arithmetic_words d n m
  refine ⟨?_, ?_, ?_⟩
  · apply simd_refines (d := d) (value := fun s =>
      VArr.s4.map2 (fun _ x y => x * y) (s.v n) (s.v m)) mul rfl (fun _ => rfl)
    intro s a h
    simp only [execute, run, decode_mul_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_product,
      vec_nat, ← map_lanes, ← h.low, VArr.esize, ← product]
    rfl
  · apply simd_refines (d := d) (value := fun s =>
      mapWords3 (fun acc x y => acc + x * y) (s.v d) (s.v n) (s.v m)) mla rfl (fun _ => rfl)
    intro s a h
    rw [← accumulate (· + ·)]
    simp only [execute, run, decode_mla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum,
      vec_nat, ← h.low]
    rfl
  · apply simd_refines (d := d) (value := fun s =>
      mapWords3 (fun acc x y => acc - x * y) (s.v d) (s.v n) (s.v m)) mls rfl (fun _ => rfl)
    intro s a h
    rw [← accumulate (· - ·)]
    simp only [execute, run, decode_mla_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_accum,
      vec_nat, ← h.low]
    rfl

theorem not_refines (d n : VReg) : Refines execute (.vop (.not d n)) := by
  apply simd_refines (d := d) (value := fun s => ~~~s.v n) (lane_arithmetic_words d n n).2.2.2.1
    rfl (fun _ => rfl)
  intro s a h
  have bytes (x : BitVec 128) : lanes (fun i => ~~~x.extractLsb' (i*8) 8) 15 = ~~~x := by
    simp [lanes]
    bv_decide
  rw [← bytes]
  simp only [execute, run, decode_not_advsimd_aarch64_instrs_vector_arithmetic_unary_not, vec_nat, ← h.low]
  rfl

theorem ext_refines (d n m : VReg) (i : Nat) (hi : i < 16) : Refines execute (.vop (.ext d n m i)) := by
  apply simd_refines (d := d) (value := fun s => (s.v m ++ s.v n).extractLsb' (8 * i) 128)
    ((ext_words d n m).1 i hi) rfl
  · intro s
    simp [VOp.eval, hi, Nat.mul_comm, BitVec.extractLsb']
  intro s a h
  have hw : (BitVec.ofNat 4 i).toNat = i := Nat.mod_eq_of_lt hi
  simp only [execute, run, decode_ext_advsimd_aarch64_instrs_vector_transfer_vector_extract, hw, vec_nat, ← h.low]
  rfl

theorem ext8_refines (d n m : VReg) (i : Fin 8) : RindRefines execute (.ext8 d n m i) := by
  apply ((ext_words d n m).2 i).refines rfl
  intro s a t h ok
  simp only [Rind.AArch64.exec, Option.some.injEq] at ok
  subst t
  let v := ((s.vg.v m).setWidth 64 ++ (s.vg.v n).setWidth 64).extractLsb' (8 * i.val) 64
  have hv := liftResult h (h.setV d (v.setWidth 2048))
  rw [BitVec.setWidth_setWidth_of_le _ (by decide)] at hv
  refine ⟨_, ?_, hv⟩
  have hw : (BitVec.ofNat 4 i.val).toNat = i.val := Nat.mod_eq_of_lt (by omega)
  have low : (BitVec.ofNat 4 i.val).extractLsb' 3 1 = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  simp (disch := decide) only [execute, run, decode_ext_advsimd_aarch64_instrs_vector_transfer_vector_extract,
    hw, low, vec_nat, v, ← h.low, BitVec.setWidth_setWidth_of_le]
  rfl

private theorem lane_read (a : Machine) (d : Reg) (n : VReg) (index bits size : Nat)
    (size_ok : index * bits + bits ≤ size) (fits : index * bits + bits ≤ 128) (w : Nat) :
    ((execute_aarch64_instrs_vector_transfer_integer_move_unsigned d.index w bits size index n.index).run a).map
        Prod.snd = some (a.writeX d.index
          (((((a.z n.index).setWidth 128).extractLsb' (bits * index) bits).setWidth w).setWidth 64)) := by
  simp only [execute_aarch64_instrs_vector_transfer_integer_move_unsigned, X_set, normal]
  change some (a.writeX d.index
    (((((a.z n.index).setWidth size).extractLsb' (index * bits) bits).setWidth w).setWidth 64)) = _
  rw [Nat.mul_comm bits index, BitVec.extractLsb'_setWidth_of_le size_ok, BitVec.extractLsb'_setWidth_of_le fits]

theorem umov_refines (sz : Size) (d : Reg) (n : VReg) (i : Nat) (hi : i * sz.bits < 128) :
    Refines execute (.umov sz d n i) := by
  obtain ⟨_, word, double⟩ := lane_words d n
  cases sz <;> simp only [Size.bits] at hi
  · apply (word i (by omega)).refines rfl
    intro s a t h _ ok
    simp only [exec, ite_eq_left hi, Option.some.injEq] at ok
    subst t
    refine ⟨_, ?_, h.write .w d _⟩
    simp only [execute, run, decode_umov_advsimd_aarch64_instrs_vector_transfer_integer_move_unsigned,
      vec_nat, reg_nat, ← h.low]
    have read := lane_read a d n i 32 (if i < 2 then 64 else 128) (by split <;> omega) (by omega) 32
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> exact read
  · apply (double i (by omega)).refines rfl
    intro s a t h _ ok
    simp only [exec, ite_eq_left hi, Option.some.injEq] at ok
    subst t
    refine ⟨_, ?_, h.write .x d _⟩
    simp only [execute, run, decode_umov_advsimd_aarch64_instrs_vector_transfer_integer_move_unsigned,
      vec_nat, reg_nat, ← h.low]
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · exact lane_read a d n 0 64 64 (by decide) (by decide) 64
    · exact lane_read a d n 1 64 128 (by decide) (by decide) 64

theorem umovB_refines (d : Reg) (n : VReg) (i : Nat) (hi : i < 16) :
    RindRefines execute (.umovB d n i) := by
  apply ((lane_words d n).1 i hi).refines rfl
  intro s a t h ok
  simp only [Rind.AArch64.exec, ite_eq_left hi, Option.some.injEq] at ok
  subst t
  refine ⟨_, ?_, liftResult h (h.write .w d _)⟩
  simp only [execute, run, decode_umov_advsimd_aarch64_instrs_vector_transfer_integer_move_unsigned,
    vec_nat, reg_nat, ← h.low]
  have read := lane_read a d n i 8 (if i < 8 then 64 else 128) (by split <;> omega) (by omega) 32
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact read

end ArmPilot
