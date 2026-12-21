module
public import Rind.Aarch64.AesGcm8x192Setup
@[expose] public section

open VG VG.AArch64 VG.VectorCrypto Rind.AArch64 rind.aarch64.asm rind.vale rind.simd rind.s2n

namespace rind.aarch64.gcm8x192

/-!
# The first eight AES-192-GCM blocks

The prologue has prepared eight streams. Both kernels consume them and
retain the ciphertext for GHASH, stepping the pointers and setting up the
first five counters and the reversed sixth that the main loop and the
prepretail share. Decrypt loads the last pair after two stores.
-/

private theorem last_pair (m : Mem) (a : Addr) (v w x y : BitVec 128) {i : Nat}
    (h : i = 96 ∨ i = 112) :
    ((((m.write a 16 v).write (a + 16#64) 16 w).write (a + 32#64) 16 x).write
      (a + 48#64) 16 y).read (a + BitVec.ofNat 64 i) 16 = m.read (a + BitVec.ofNat 64 i) 16 := by
  apply read_congr; intro q hq
  repeat rw [write_other _ _ _ _ _ (by bv_omega)]

/-- The input, output and counter state the first eight blocks leave. -/
structure First (enc : Bool) (s s' : S) (nonce : BitVec 96) (c : Nat) (k : Nat → BitVec 128) : Prop where
  blocks : ∀ i < 8, s'.vg.v (blockReg i) =
    if enc then outs s nonce c k 0 i else ins s 0 i
  ctr : ∀ i < 5, s'.vg.v (ctrReg i) = ctrLane nonce (c + 8 + i)
  ctr30 : s'.vg.v .v30 = VRevOp.rev32b.eval (ctrLane nonce (c + 8 + 5))
  x0 : s'.vg.gpr .x0 = s.vg.gpr .x0 + 128#64
  x2 : s'.vg.gpr .x2 = s.vg.gpr .x0 + 128#64
  mem : s'.vg.mem = write8 s.vg.mem (s.vg.gpr .x0) (outs s nonce c k 0)
  cond : atTail s'
  frame : Frame s s' [.v0, .v1, .v2, .v3, .v4, .v5, .v6, .v7, .v8, .v9, .v10, .v11, .v12, .v13,
    .v14, .v15, .v30] [.x0, .x2]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 100000 in
/-- Execute the first full group in place, leaving its hash pending. -/
theorem first_ok (enc : Bool) {s : S} {nonce : BitVec 96} {c : Nat} {k : Nat → BitVec 128}
    (pre : Streams s nonce c k) (hp : s.vg.gpr .x2 = s.vg.gpr .x0)
    (hw : ∀ i < 8, InRegions s.vg.wr (s.vg.gpr .x0 + BitVec.ofNat 64 (16 * i)) 16) :
    ∃ s' t, execBlock I (if enc then AesGcm8x192.encFirst else AesGcm8x192.decFirst) s =
      some (s', t) ∧ First enc s s' nonce c k := by
  have hr : ∀ i < 8, InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x0 + BitVec.ofNat 64 (16 * i)) 16 :=
    fun i hi => inRegions_append (hw i hi)
  have i0 := hr 0 (by decide); have i1 := hr 1 (by decide); have i2 := hr 2 (by decide)
  have i3 := hr 3 (by decide); have i4 := hr 4 (by decide); have i5 := hr 5 (by decide)
  have i6 := hr 6 (by decide); have i7 := hr 7 (by decide)
  have o0 := hw 0 (by decide); have o1 := hw 1 (by decide); have o2 := hw 2 (by decide)
  have o3 := hw 3 (by decide); have o4 := hw 4 (by decide); have o5 := hw 5 (by decide)
  have o6 := hw 6 (by decide); have o7 := hw 7 (by decide)
  simp only [Nat.reduceMul] at i0 i1 i2 i3 i4 i5 i6 i7 o0 o1 o2 o3 o4 o5 o6 o7
  simp only [add_zero64] at i0 o0
  have C0 := pre.lanes 0 (by decide); have C1 := pre.lanes 1 (by decide)
  have C2 := pre.lanes 2 (by decide); have C3 := pre.lanes 3 (by decide)
  have C4 := pre.lanes 4 (by decide); have C5 := pre.lanes 5 (by decide)
  have C6 := pre.lanes 6 (by decide); have C7 := pre.lanes 7 (by decide)
  simp only [ctrReg, List.getElem!_cons_zero, List.getElem!_cons_succ] at C0 C1 C2 C3 C4 C5 C6 C7
  cases enc <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> apply ex2_of_eq
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.decFirst, AesGcm8x192.vop, Rind.AArch64.ldQ, Rind.AArch64.stQ, add_ofNat, hp,
      last_pair _ _ _ _ _ _ (Or.inl rfl), last_pair _ _ _ _ _ _ (Or.inr rfl)]
    rfl
  rotate_left
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.encFirst, AesGcm8x192.vop, Rind.AArch64.ldQ, Rind.AArch64.stQ, add_ofNat, hp]
    rfl
  all_goals
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      interval_cases i <;>
        simp only [blockReg, List.getElem!_cons_zero, List.getElem!_cons_succ, v_setV, v_write, v_flagsAdd,
          v_setMem, reduceCtorEq, ↓reduceIte, Bool.false_eq_true, outs, ins, block, keystream, ← aesRounds192_eq,
          Nat.reduceMul, add_zero64, Nat.add_zero, C0, C1, C2, C3, C4, C5, C6, C7, pre.last, BitVec.xor_assoc]
    · intro i hi
      interval_cases i <;>
        simp only [ctrReg, List.getElem!_cons_zero, List.getElem!_cons_succ, v_setV, v_write, v_flagsAdd,
          v_setMem, reduceCtorEq, ↓reduceIte, pre.next, pre.inc, rev32b_rev32b, add_ctr, Nat.add_assoc,
          Nat.reduceAdd, Nat.add_zero]
    · simp only [v_setV, v_write, v_setMem, ↓reduceIte, pre.next, pre.inc, add_ctr,
        Nat.add_assoc, Nat.reduceAdd]
    · simp only [gpr_setV, gpr_write, gpr_flagsAdd, gpr_setMem, reduceCtorEq, ↓reduceIte]
    · simp only [gpr_setV, gpr_write, ↓reduceIte]
    · simp only [mem_setV, mem_write, mem_setMem, write8, outs, block, keystream, ← aesRounds192_eq,
        Nat.reduceMul, add_zero64, Nat.add_zero, C0, C1, C2, C3, C4, C5, C6, C7, pre.last, BitVec.xor_assoc]
    · simp only [atTail, c_setV, c_write, c_flagsAdd, c_setMem, carry_cmp, gpr_setV, gpr_write, gpr_flagsAdd,
        gpr_setMem, reduceCtorEq, ↓reduceIte]
    · a64_out

end rind.aarch64.gcm8x192

/-- info: 'rind.aarch64.gcm8x192.first_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.gcm8x192.first_ok
