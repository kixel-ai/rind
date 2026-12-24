module
public import ArmPilot.Forward
import Std.Tactic.BVDecide
public import ArmPilot.Generated.Execute

public section
namespace ArmPilot
open VG.AArch64

-- Compare the published Sail table with the GF(2⁸) computation, for all bytes.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem sbox_eq : ∀ b : BitVec 8, sbox b = aesSbox b := by decide +kernel

private theorem shift_rows (x : BitVec 128) : AESShiftRows x = aesShiftRows x := by
  simp only [AESShiftRows, aesShiftRows, ofVBytes, vbyte, BitVec.append_assoc]

private theorem inv_sbox_eq : ∀ b : BitVec 8, invSbox b = aesInvSbox b := by decide +kernel

private theorem inv_shift_rows (x : BitVec 128) : AESInvShiftRows x = aesInvShiftRows x := by
  simp only [AESInvShiftRows, aesInvShiftRows, ofVBytes, vbyte, BitVec.append_assoc]

set_option maxRecDepth 4096 in
private theorem sub_bytes (x : BitVec 128) :
    lanes (fun i => sbox (x.extractLsb' (i * 8) 8)) 15 = aesMapBytes aesSbox x := by
  rw [funext sbox_eq]
  generalize aesSbox = f
  simp [lanes, aesMapBytes, ofVBytes, vbyte, Nat.mul_comm]
  bv_decide

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem inv_sub_bytes (x : BitVec 128) :
    lanes (fun i => invSbox (x.extractLsb' (i * 8) 8)) 15 = aesMapBytes aesInvSbox x := by
  rw [funext inv_sbox_eq]
  generalize aesInvSbox = f
  simp [lanes, aesMapBytes, ofVBytes, vbyte, Nat.mul_comm]
  bv_decide

theorem aese_refines (d n : VReg) :
    Refines execute (.vop (.aese d n)) := by
  apply (aese_word d n).refines rfl
  intro s a t h _ ok
  simp only [exec, VOp.eval, Option.map_some, Option.some.injEq] at ok
  subst t
  let x := AESShiftRows ((a.z d.index).setWidth 128 ^^^ (a.z n.index).setWidth 128)
  let z := (lanes (fun i => sbox (x.extractLsb' (i * 8) 8)) 15).setWidth 2048
  refine ⟨a.writeZ d.index z, ?_, ?_⟩
  · simp only [execute, run, decode_aese_advsimd_aarch64_instrs_vector_crypto_aes_round, vec_nat]
    rfl
  · have hv := h.setV d z
    have hz : z.setWidth 128 = aesMapBytes aesSbox (aesShiftRows (s.v d ^^^ s.v n)) := by
      unfold z x
      rw [sub_bytes, shift_rows, h.low, h.low, BitVec.setWidth_setWidth_of_le _ (by decide),
        BitVec.setWidth_eq]
    rw [hz] at hv
    exact hv

theorem aesd_refines (d n : VReg) :
    Refines execute (.vop (.aesd d n)) := by
  apply (aesd_word d n).refines rfl
  intro s a t h _ ok
  simp only [exec, VOp.eval, Option.map_some, Option.some.injEq] at ok
  subst t
  let x := AESInvShiftRows ((a.z d.index).setWidth 128 ^^^ (a.z n.index).setWidth 128)
  let z := (lanes (fun i => invSbox (x.extractLsb' (i * 8) 8)) 15).setWidth 2048
  refine ⟨a.writeZ d.index z, ?_, ?_⟩
  · simp only [execute, run, decode_aesd_advsimd_aarch64_instrs_vector_crypto_aes_round, vec_nat]
    rfl
  · have hv := h.setV d z
    have hz : z.setWidth 128 = aesMapBytes aesInvSbox (aesInvShiftRows (s.v d ^^^ s.v n)) := by
      unfold z x
      rw [inv_sub_bytes, inv_shift_rows, h.low, h.low,
        BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_eq]
    rw [hz] at hv
    exact hv

private theorem decode_xar (mid : BitVec 2) (lo : BitVec 3) (m d : BitVec 5) (a : Machine) :
    execute (.xar 1 mid lo m d) a =
      ((execute_XAR_Z_ZZI__ a.vl.bits d.toNat 32 m.toNat
        (64 - (1#2 ++ mid ++ lo).toNat)).run a).map Prod.snd := by
  have h : ∀ b : BitVec 2, b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by decide +kernel
  rcases h mid with rfl | rfl | rfl | rfl <;> rfl

private theorem rotation (r : Nat) (h : 1 ≤ r ∧ r ≤ 32) :
    64 - (1#2 ++ BitVec.ofNat 2 ((64 - r) / 8 % 4) ++ BitVec.ofNat 3 ((64 - r) % 8)).toNat = r := by
  simp only [BitVec.toNat_append_eq_mul_add, BitVec.toNat_ofNat]
  omega

private theorem low_lanes (f : Nat → BitVec 32) (n : Nat) (hn : 3 ≤ n) :
    (lanes f n).setWidth 128 = ofVWords (f 0) (f 1) (f 2) (f 3) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n = 2
    · subst n
      simp [lanes, ofVWords]
      bv_decide
    rw [lanes, BitVec.setWidth_cast, BitVec.setWidth_append, dite_eq_left (by omega), ih (by omega)]

theorem rotate {w} (x : BitVec w) (r : Nat) : ROR x r = x.rotateRight r := by
  by_cases h : r = 0
  · simp [ROR, h, BitVec.rotateRight_def]
  · simp only [ROR, beq_iff_eq, ite_eq_right h, BitVec.rotateRight_def]
    rfl

private def resultZ (a : Machine) (d m : VReg) (rot : Nat) :=
  let w := a.vl.bits
  let x := (a.z d.index).setWidth w
  let y := (a.z m.index).setWidth w
  ((lanes (fun i => ROR (x.extractLsb' (i*32) 32 ^^^ y.extractLsb' (i*32) 32) rot)
    (w / 32 - 1)).setWidth w).setWidth 2048

private theorem low_result {s a} (h : Related s a) (d m : VReg) (rot : Nat) :
    (resultZ a d m rot).setWidth 128 =
      VArr.s4.map2 (fun _ x y => (x ^^^ y).rotateRight rot) (s.v d) (s.v m) := by
  have width : 128 ≤ a.vl.bits := by cases a.vl <;> decide
  unfold resultZ
  dsimp only
  rw [BitVec.setWidth_setWidth_of_le _ (by decide), BitVec.setWidth_setWidth_of_le _ width,
    low_lanes _ _ (by omega), ← h.low, ← h.low]
  simp (disch := omega) only [VArr.map2, vword, rotate, BitVec.extractLsb'_setWidth_of_le]

theorem xar_refines (d m : VReg) (rot : Nat) (hl : 1 ≤ rot ∧ rot ≤ 32) :
    Refines execute (.vop (.xarS d m rot)) := by
  apply (xar_word d m rot hl).refines rfl
  intro s a t h _ ok
  simp only [exec, VOp.eval, ite_eq_left hl, Option.map_some, Option.some.injEq] at ok
  subst t
  refine ⟨a.writeZ d.index (resultZ a d m rot), ?_, ?_⟩
  · rw [decode_xar, rotation rot hl, vec_nat, vec_nat]
    rfl
  · have hv := h.setV d (resultZ a d m rot)
    rw [low_result h] at hv
    exact hv

end ArmPilot
