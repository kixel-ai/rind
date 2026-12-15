module
public import ArmPilot.VectorWords
public import ArmPilot.ImmediateWords
public import ArmPilot.Rind
import Std.Tactic.BVDecide

public section
namespace ArmPilot
open VG.AArch64

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem pack_bytes (f : Nat → BitVec 8) : lanes f 15 = ofVBytes f := by
  simp [lanes, ofVBytes]
  bv_decide

theorem pack_halves (f : Nat → BitVec 16) : lanes f 7 = ofVHalves f := by
  simp [lanes, ofVHalves]
  bv_decide

theorem pack_words (f : Nat → BitVec 32) : lanes f 3 = ofVWords (f 0) (f 1) (f 2) (f 3) := by
  simp [lanes, ofVWords]
  bv_decide

private theorem wrapped (n : VReg) (i : Nat) :
    (n.index + i) % 32 = (Nat.repeat VReg.succ i n).index := by
  have next (r : VReg) : (r.index + 1) % 32 = r.succ.index := by cases r <;> decide
  induction i with
  | zero => exact Nat.mod_eq_of_lt (vec_lt n)
  | succ i ih =>
    rw [Nat.repeat, ← next, ← ih, Nat.mod_add_mod, Nat.add_assoc]

private def lookup (b : Machine) (n : VReg) (len : Nat) (indices old : BitVec 128) :=
  lanes (fun i =>
    let k := (indices.extractLsb' (i*8) 8).toNat
    if k < 16 * len then ((b.z ((n.index + k/16) % 32)).setWidth 128).extractLsb' (k%16*8) 8
    else old.extractLsb' (i*8) 8) 15

private theorem table_run (x : Bool) (len : Nat) (d n m : VReg) (b : Machine) (hl : 1 ≤ len ∧ len ≤ 4) :
    execute (tableFields x len d n m) b = some (b.writeZ d.index
      ((lookup b n len ((b.z m.index).setWidth 128) (if x then (b.z d.index).setWidth 128 else 0)).setWidth 2048)) := by
  have h : (BitVec.ofNat 2 (len-1)).toNat + 1 = len := by simp [BitVec.toNat_ofNat]; omega
  cases x <;> simp only [tableFields, Bool.false_eq_true, ↓reduceIte, execute, run,
    decode_tbl_advsimd_aarch64_instrs_vector_transfer_vector_table, vec_nat, h] <;> rfl

theorem tables_refine (d n m : VReg) :
    Refines execute (.vop (.tbl d n m)) ∧
    ∀ x len, 1 ≤ len ∧ len ≤ 4 → Refines execute (.vop (.tblN x len d n m)) := by
  constructor
  · apply simd_refines (d := d) (value := fun s => ofVBytes fun i =>
      let k := (vbyte (s.v m) i).toNat
      if k < 16 then vbyte (s.v n) k else 0) (table_words d n m).1 rfl (fun _ => rfl)
    intro s b h
    rw [table_run _ _ _ _ _ _ (by decide), lookup, pack_bytes, h.low]
    congr 4
    funext i
    let k := (vbyte (s.v m) i).toNat
    simp only [Nat.mul_comm i 8, Bool.false_eq_true, ↓reduceIte, Nat.mul_one]
    change (if k < 16 then ((b.z ((n.index + k/16) % 32)).setWidth 128).extractLsb' (k%16*8) 8
      else (0#128).extractLsb' (8*i) 8) = if k < 16 then vbyte (s.v n) k else 0
    split
    · rename_i lt
      rw [Nat.div_eq_of_lt lt, Nat.add_zero, Nat.mod_eq_of_lt (vec_lt n), h.low,
        Nat.mod_eq_of_lt lt, Nat.mul_comm]
      rfl
    · simp
  · intro x len hl
    apply simd_refines (d := d) (value := fun s => ofVBytes fun i =>
      let k := (vbyte (s.v m) i).toNat
      if k < 16 * len then tableByte s.v n k else if x then vbyte (s.v d) i else 0)
      ((table_words d n m).2 x len hl) (by cases x <;> rfl) (fun _ => by simp [VOp.eval, hl])
    intro s b h
    rw [table_run _ _ _ _ _ _ hl, lookup, pack_bytes, h.low, h.low]
    congr 4
    funext i
    cases x <;> simp [tableByte, vbyte, wrapped, h.low, Nat.mul_comm]

private def reverseLanes (x : BitVec 128) (w count : Nat) :=
  (lanes (fun i =>
    let base := i / count * count
    x.extractLsb' ((base + count - 1 - i % count) * w) w) (128 / w - 1)).setWidth 128

theorem rev_refines (op : VRevOp) (d n : VReg) : Refines execute (.vop (.rev op d n)) := by
  apply simd_refines (d := d) (value := fun s => op.eval (s.v n))
    (rev_word op d n) (by cases op <;> rfl) (fun _ => rfl)
  intro s a h
  have rev (x : BitVec 128) : op.eval x = match op with
      | .rev32b => reverseLanes x 8 4
      | .rev32h => reverseLanes x 16 2
      | .rev64b => reverseLanes x 8 8
      | .rev64s => reverseLanes x 32 2 := by
    cases op <;> simp [VRevOp.eval, ofVBytes, vbyte, reverseLanes, lanes] <;> bv_decide
  rw [rev, ← h.low]
  cases op <;> simp only [execute, run, revFields,
    decode_rev32_advsimd_aarch64_instrs_vector_arithmetic_unary_rev, vec_nat] <;> rfl

private def permute (op : VPermOp) (w : Nat) (x y : BitVec 128) :=
  let pairs := 128 / w / 2
  let interleave (f : Nat → Nat) :=
    (lanes (fun i => y.extractLsb' (f i*w) w ++ x.extractLsb' (f i*w) w) (pairs-1)).setWidth 128
  let unzip (part : Nat) :=
    (lanes (fun i => (y ++ x).extractLsb' ((2*i+part)*w) w) (128 / w - 1)).setWidth 128
  match op with
  | .zip1 => interleave (fun i => 0*pairs+i)
  | .zip2 => interleave (fun i => 1*pairs+i)
  | .trn1 => interleave (fun i => 2*i+0)
  | .trn2 => interleave (fun i => 2*i+1)
  | .uzp1 => unzip 0
  | .uzp2 => unzip 1

set_option maxHeartbeats 6000000 in
private theorem permute_eq (op : VPermOp) (a : VArr) (x y : BitVec 128) :
    op.eval a x y = permute op a.esize x y := by
  cases op <;> cases a <;>
    simp [VPermOp.eval, VArr.lanes, VArr.ofLanes, VArr.esize, vbyte, vhalf, vword, vdword,
      ofVBytes, ofVHalves, ofVWords, ofVDwords, List.range_succ, List.getD, permute, lanes] <;> bv_decide

theorem perm_refines (op : VPermOp) (arr : VArr) (d n m : VReg) :
    Refines execute (.vop (.perm op arr d n m)) := by
  apply simd_refines (d := d) (value := fun s => op.eval arr (s.v n) (s.v m))
    (perm_word op arr d n m) (by cases op <;> rfl) (fun _ => rfl)
  intro s a h
  rw [permute_eq, ← h.low, ← h.low]
  cases op <;> simp only [execute, run, permFields, vec_nat,
    decode_trn1_advsimd_aarch64_instrs_vector_transfer_vector_permute_transpose,
    decode_zip1_advsimd_aarch64_instrs_vector_transfer_vector_permute_zip,
    decode_uzp1_advsimd_aarch64_instrs_vector_transfer_vector_permute_unzip]
  all_goals cases arr <;> rfl

end ArmPilot
