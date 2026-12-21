module
public import Rind.Aarch64.AesGcm8x192Setup
@[expose] public section

open VG VG.AArch64 VG.VectorCrypto Rind.AArch64 rind.aarch64.asm rind.vale rind.simd rind.s2n

namespace rind.aarch64.gcm8x192

set_option maxHeartbeats 20000000
set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false

set_option pp.maxSteps 300

private theorem movi_zero : ofVBytes (fun _ => 0) = 0 := by decide

/-- The enc prologue computes the entry condition and the first keystream. -/
theorem encPrologue_ok {s : S} {n c : Nat} {nonce : BitVec 96} {k : Nat → BitVec 128} {tag : BitVec 128}
    (pre : Initial s n nonce c k tag) :
    ∃ s' t, execBlock I AesGcm8x192.encPrologue s = some (s', t) ∧
      Streams s' nonce c k ∧ s'.vg.v .v19 = tag ∧
      s'.vg.gpr .x4 = s.vg.gpr .x0 + BitVec.ofNat 64 (16 * n) ∧
      s'.vg.gpr .x5 = s.vg.gpr .x0 + BitVec.ofNat 64 (128 * groups n) ∧
      atTail s' ∧ s'.vg.mem = s.vg.mem ∧ Frame s s' vectors [.x4, .x5, .x15] := by
  have k0 := pre.rkeys 0 (by decide); have k1 := pre.rkeys 1 (by decide); have k2 := pre.rkeys 2 (by decide)
  have k3 := pre.rkeys 3 (by decide); have k4 := pre.rkeys 4 (by decide); have k5 := pre.rkeys 5 (by decide)
  have k6 := pre.rkeys 6 (by decide); have k7 := pre.rkeys 7 (by decide); have k8 := pre.rkeys 8 (by decide)
  have k9 := pre.rkeys 9 (by decide); have k10 := pre.rkeys 10 (by decide)
  have k11 := pre.rkeys 11 (by decide); have k12 := pre.rkeys 12 (by decide)
  simp only [Nat.reduceMul] at k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12
  have K0 := pre.keys 0 (by decide); have K1 := pre.keys 1 (by decide); have K2 := pre.keys 2 (by decide)
  have K3 := pre.keys 3 (by decide); have K4 := pre.keys 4 (by decide); have K5 := pre.keys 5 (by decide)
  have K6 := pre.keys 6 (by decide); have K7 := pre.keys 7 (by decide); have K8 := pre.keys 8 (by decide)
  have K9 := pre.keys 9 (by decide); have K10 := pre.keys 10 (by decide)
  have K11 := pre.keys 11 (by decide); have K12 := pre.keys 12 (by decide)
  simp only [Nat.reduceMul] at K0 K1 K2 K3 K4 K5 K6 K7 K8 K9 K10 K11 K12
  simp only [add_zero64] at K0
  have hc := pre.rctr
  have ht := pre.rxi
  have inc : setLane 0 64 1 ((1 : BitVec 16).setWidth 64 <<< 32) = ctrInc := by decide
  apply ex2_of_eq
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.encPrologue, AesGcm8x192.vop, VG.AArch64.addr, Rind.AArch64.ldQ,
      Int.reduceAdd, Int.reduceMod, Int.reduceLE, Int.reduceLT, BitVec.ofInt_ofNat, Rind.AArch64.ldVecs, Rind.AArch64.advance,
      Nat.reduceLeDiff, eq_self_iff_true, ite_true, pre.bytes, pre.bits,
      show (3 : Fin 64).val = 3 by rfl, bytes_of_bits pre.bound, group_bytes pre.pos pre.bound, pre.ctr, pre.xi, movi_zero, inc]
    rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    interval_cases i <;>
    · simp only [ctrReg, List.getElem!_cons_zero, List.getElem!_cons_succ, v_setV, v_write, v_flagsAdd,
        reduceCtorEq, ↓reduceIte]
      simp only [aesRounds192, aesRound, add_zero64, K0, K1, K2, K3, K4, K5, K6, K7, K8, K9, K10, K11,
        inc, rev32b_rev32b, add_ctr, Nat.add_assoc, Nat.reduceAdd, Nat.add_zero]
  · simp only [v_setV, v_write, v_flagsAdd, reduceCtorEq, ↓reduceIte, K12]
  · simp only [v_setV, v_write, v_flagsAdd, reduceCtorEq, ↓reduceIte, inc, add_ctr, Nat.add_assoc, Nat.reduceAdd]
  · simp only [v_setV, v_write, v_flagsAdd, reduceCtorEq, ↓reduceIte, inc]
  · simp only [v_setV, v_write, v_flagsAdd, reduceCtorEq, ↓reduceIte, ext_swap, rev64b_swap,
      reverseBytesQuad32_involutive]
  · simp only [gpr_setV, gpr_flagsAdd, gpr_write, reduceCtorEq, ↓reduceIte]
  · simp only [gpr_setV, gpr_flagsAdd, gpr_write, reduceCtorEq, ↓reduceIte]
    exact BitVec.add_comm _ _
  · simp only [atTail, gpr_setV, gpr_flagsAdd, gpr_write, reduceCtorEq, ↓reduceIte, c_setV, c_flagsAdd,
      c_write, carry_cmp]
  · rfl
  · unfold vectors clobbered
    a64_out

/-- The dec prologue computes the entry condition and the first keystream. -/
theorem decPrologue_ok {s : S} {n c : Nat} {nonce : BitVec 96} {k : Nat → BitVec 128} {tag : BitVec 128}
    (pre : Initial s n nonce c k tag) :
    ∃ s' t, execBlock I AesGcm8x192.decPrologue s = some (s', t) ∧
      Streams s' nonce c k ∧ s'.vg.v .v19 = tag ∧
      s'.vg.gpr .x4 = s.vg.gpr .x0 + BitVec.ofNat 64 (16 * n) ∧
      s'.vg.gpr .x5 = s.vg.gpr .x0 + BitVec.ofNat 64 (128 * groups n) ∧
      atTail s' ∧ s'.vg.mem = s.vg.mem ∧ Frame s s' vectors [.x4, .x5, .x15] := by
  have k0 := pre.rkeys 0 (by decide); have k1 := pre.rkeys 1 (by decide); have k2 := pre.rkeys 2 (by decide)
  have k3 := pre.rkeys 3 (by decide); have k4 := pre.rkeys 4 (by decide); have k5 := pre.rkeys 5 (by decide)
  have k6 := pre.rkeys 6 (by decide); have k7 := pre.rkeys 7 (by decide); have k8 := pre.rkeys 8 (by decide)
  have k9 := pre.rkeys 9 (by decide); have k10 := pre.rkeys 10 (by decide)
  have k11 := pre.rkeys 11 (by decide); have k12 := pre.rkeys 12 (by decide)
  simp only [Nat.reduceMul] at k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12
  have K0 := pre.keys 0 (by decide); have K1 := pre.keys 1 (by decide); have K2 := pre.keys 2 (by decide)
  have K3 := pre.keys 3 (by decide); have K4 := pre.keys 4 (by decide); have K5 := pre.keys 5 (by decide)
  have K6 := pre.keys 6 (by decide); have K7 := pre.keys 7 (by decide); have K8 := pre.keys 8 (by decide)
  have K9 := pre.keys 9 (by decide); have K10 := pre.keys 10 (by decide)
  have K11 := pre.keys 11 (by decide); have K12 := pre.keys 12 (by decide)
  simp only [Nat.reduceMul] at K0 K1 K2 K3 K4 K5 K6 K7 K8 K9 K10 K11 K12
  simp only [add_zero64] at K0
  have hc := pre.rctr
  have ht := pre.rxi
  have inc : setLane 0 64 1 ((1 : BitVec 16).setWidth 64 <<< 32) = ctrInc := by decide
  apply ex2_of_eq
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.decPrologue, AesGcm8x192.vop, VG.AArch64.addr, Rind.AArch64.ldQ,
      Int.reduceAdd, Int.reduceMod, Int.reduceLE, Int.reduceLT, BitVec.ofInt_ofNat, Rind.AArch64.ldVecs, Rind.AArch64.advance,
      Nat.reduceLeDiff, eq_self_iff_true, ite_true, pre.bytes, pre.bits,
      show (3 : Fin 64).val = 3 by rfl, bytes_of_bits pre.bound, group_bytes pre.pos pre.bound, pre.ctr, pre.xi, movi_zero, inc]
    rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    interval_cases i <;>
    · simp only [ctrReg, List.getElem!_cons_zero, List.getElem!_cons_succ, v_setV, v_write, v_flagsAdd,
        reduceCtorEq, ↓reduceIte]
      simp only [aesRounds192, aesRound, add_zero64, K0, K1, K2, K3, K4, K5, K6, K7, K8, K9, K10, K11,
        inc, rev32b_rev32b, add_ctr, Nat.add_assoc, Nat.reduceAdd, Nat.add_zero]
  · simp only [v_setV, v_write, v_flagsAdd, reduceCtorEq, ↓reduceIte, K12]
  · simp only [v_setV, v_write, v_flagsAdd, reduceCtorEq, ↓reduceIte, inc, add_ctr, Nat.add_assoc, Nat.reduceAdd]
  · simp only [v_setV, v_write, v_flagsAdd, reduceCtorEq, ↓reduceIte, inc]
  · simp only [v_setV, v_write, v_flagsAdd, reduceCtorEq, ↓reduceIte, ext_swap, rev64b_swap,
      reverseBytesQuad32_involutive]
  · simp only [gpr_setV, gpr_flagsAdd, gpr_write, reduceCtorEq, ↓reduceIte]
  · simp only [gpr_setV, gpr_flagsAdd, gpr_write, reduceCtorEq, ↓reduceIte]
    exact BitVec.add_comm _ _
  · simp only [atTail, gpr_setV, gpr_flagsAdd, gpr_write, reduceCtorEq, ↓reduceIte, c_setV, c_flagsAdd,
      c_write, carry_cmp]
  · rfl
  · unfold vectors clobbered
    a64_out

end rind.aarch64.gcm8x192

/-- info: 'rind.aarch64.gcm8x192.encPrologue_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.gcm8x192.encPrologue_ok

/-- info: 'rind.aarch64.gcm8x192.decPrologue_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.gcm8x192.decPrologue_ok
