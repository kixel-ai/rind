module
public import ArmPilot.Permute
public import ArmPilot.CopyWords
public import ArmPilot.Lanes
import Std.Tactic.BVDecide

public section
namespace ArmPilot
open VG.AArch64

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

private theorem spread (x : BitVec 8) :
    lanes (fun _ => x) 7 ++ lanes (fun _ => x) 7 = ofVBytes fun _ => x := by
  simp [lanes, ofVBytes]
  bv_decide

private theorem byteValue (i : BitVec 8) :
    i.extractLsb' 7 1 ++ i.extractLsb' 6 1 ++ i.extractLsb' 5 1 ++ i.extractLsb' 4 1 ++
      i.extractLsb' 3 1 ++ i.extractLsb' 2 1 ++ i.extractLsb' 1 1 ++ i.extractLsb' 0 1 = i := by
  bv_decide

theorem movi_refines (d : VReg) :
    Refines execute (.vop (.movi0 d)) ∧ RindRefines execute (.moviZero8 d) ∧
    ∀ i, RindRefines execute (.moviB d i) := by
  obtain ⟨full, half, byte⟩ := movi_words d
  refine ⟨?_, ?_, fun i => ?_⟩
  · apply simd_refines (d := d) (value := fun _ => 0) full rfl (fun _ => rfl)
    intro s a h
    simp only [execute, run, moviFields, decode_movi_advsimd_aarch64_instrs_vector_logical, vec_nat]
    rfl
  · apply half.refines rfl
    intro s a t h ok
    simp only [Rind.AArch64.exec, Option.some.injEq] at ok
    subst t
    refine ⟨_, ?_, liftResult h (h.setV d ((0#128).setWidth 2048))⟩
    simp only [execute, run, moviFields, decode_movi_advsimd_aarch64_instrs_vector_logical, vec_nat]
    rfl
  · apply (byte i).refines rfl
    intro s a t h ok
    simp only [Rind.AArch64.exec, Option.some.injEq] at ok
    subst t
    have hv := liftResult h (h.setV d ((ofVBytes fun _ => i).setWidth 2048))
    rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq] at hv
    refine ⟨_, ?_, hv⟩
    simp only [execute, run, moviFields, decode_movi_advsimd_aarch64_instrs_vector_logical,
      vec_nat, byteValue, ← spread]
    rfl

-- Decode both immediate fields, including the 64/128-bit source read.
private theorem lane_info (a : VArr) (i : Nat) (hi : i < 128 / a.esize) :
    let imm := BitVec.ofNat 5 (laneCode a i)
    let src := BitVec.ofNat 4 (sourceCode a i)
    laneSize imm = Enc.vlog a ∧ (imm >>> (Enc.vlog a + 1)).toNat = i ∧
    (src >>> Enc.vlog a).toNat = i ∧
    imm.extractLsb' 4 1 = src.extractLsb' 3 1 ∧
    a.esize * i + a.esize ≤ (if src.extractLsb' 3 1 == 1 then 128 else 64) := by
  suffices ∀ j : Fin (128 / a.esize),
      let imm := BitVec.ofNat 5 (laneCode a j.val)
      let src := BitVec.ofNat 4 (sourceCode a j.val)
      laneSize imm = Enc.vlog a ∧ (imm >>> (Enc.vlog a + 1)).toNat = j.val ∧
      (src >>> Enc.vlog a).toNat = j.val ∧
      imm.extractLsb' 4 1 = src.extractLsb' 3 1 ∧
      a.esize * j.val + a.esize ≤ (if src.extractLsb' 3 1 == 1 then 128 else 64) from this ⟨i, hi⟩
  cases a <;> decide +kernel

private theorem read_lane (a : VArr) (i : Nat) (hi : i < 128 / a.esize) (x : BitVec 2048) :
    let src := BitVec.ofNat 4 (sourceCode a i)
    let w := if src.extractLsb' 3 1 == 1 then 128 else 64
    ((x.setWidth w).extractLsb' (a.esize * i) a.esize) =
      (x.setWidth 128).extractLsb' (a.esize * i) a.esize := by
  obtain ⟨_, _, _, _, fits⟩ := lane_info a i hi
  dsimp only
  rw [BitVec.extractLsb'_setWidth_of_le fits, BitVec.extractLsb'_setWidth_of_le (by split at fits <;> omega)]

theorem dup_refines (arr : VArr) (d : VReg) (r : Reg) : Refines execute (.vop (.dup arr d r)) := by
  apply simd_refines (d := d) (value := fun s => arr.map2 (fun w _ _ => (s.gpr r).setWidth w) 0 0)
    (dup_words arr d d r).1 rfl (fun _ => by cases arr <;> rfl)
  intro s a h
  rw [← map_lanes, ← h.gpr]
  simp only [execute, run, decode_dup_advsimd_gen_aarch64_instrs_vector_transfer_integer_dup,
    execute_aarch64_instrs_vector_transfer_integer_dup, reg_nat, vec_nat, X_read, normal]
  cases arr <;> rfl

theorem ins_refines (arr : VArr) (d : VReg) (i : Nat) (r : Reg) (hi : i < 128 / arr.esize) :
    Refines execute (.vop (.ins arr d i r)) := by
  apply simd_refines (d := d) (value := fun s => setLane (s.v d) arr.esize i ((s.gpr r).setWidth arr.esize))
    (copy_words arr d d r i hi).1 rfl
  · intro s
    cases arr <;> simp [VOp.eval, VArr.esize] at hi ⊢ <;> simp [hi]
  intro s a h
  obtain ⟨sz, idx, _⟩ := lane_info arr i hi
  simp only [execute, run, decode_ins_advsimd_gen_aarch64_instrs_vector_transfer_integer_insert,
    sz, idx, reg_nat, vec_nat, ← h.gpr, ← h.low]
  simp only [execute_aarch64_instrs_vector_transfer_integer_insert, X_read, normal]
  cases arr <;> rfl

theorem dupE_refines (arr : VArr) (d n : VReg) (i : Nat) (hi : i < 128 / arr.esize) :
    Refines execute (.vop (.dupE arr d n i)) := by
  apply simd_refines (d := d) (value := fun s =>
      arr.map2 (fun w _ _ => (s.v n).extractLsb' (w * i) w) 0 0)
    (copy_words arr d n .x0 i hi).2.1 rfl (fun _ => by simp [VOp.eval, hi])
  intro s a h
  obtain ⟨sz, idx, _, top, _⟩ := lane_info arr i hi
  rw [← map_lanes, ← h.low, ← read_lane _ _ hi]
  simp only [execute, run, decode_dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_simd,
    sz, idx, top, vec_nat]
  cases arr <;> rfl

theorem dupS_refines (d n : VReg) (i : Nat) (hi : i < 4) :
    Refines execute (.vop (.dupS d n i)) := by
  apply simd_refines (d := d) (value := fun s => (vword (s.v n) i).setWidth 128)
    ((dup_words .s4 d n .x0).2 i hi) rfl (fun _ => by simp [VOp.eval, hi])
  intro s a h
  obtain ⟨sz, idx, _, top, _⟩ := lane_info .s4 i hi
  rw [BitVec.setWidth_setWidth (by decide), vword, ← h.low, ← read_lane .s4 i hi]
  simp only [execute, run, decode_dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd,
    sz, idx, top, vec_nat]
  rfl

theorem insE_refines (arr : VArr) (d : VReg) (i : Nat) (n : VReg) (j : Nat)
    (hl : i < 128 / arr.esize ∧ j < 128 / arr.esize) :
    Refines execute (.vop (.insE arr d i n j)) := by
  apply simd_refines (d := d) (value := fun s =>
      setLane (s.v d) arr.esize i ((s.v n).extractLsb' (arr.esize * j) arr.esize))
    ((copy_words arr d n .x0 i hl.1).2.2 j hl.2) rfl (fun _ => by simp [VOp.eval, hl])
  intro s a h
  obtain ⟨sz, dst, _⟩ := lane_info arr i hl.1
  have src := (lane_info arr j hl.2).2.2.1
  rw [← h.low, ← h.low, ← read_lane _ _ hl.2]
  simp only [execute, run, decode_ins_advsimd_elt_aarch64_instrs_vector_transfer_vector_insert,
    sz, dst, src, vec_nat]
  cases arr <;> rfl

end ArmPilot
