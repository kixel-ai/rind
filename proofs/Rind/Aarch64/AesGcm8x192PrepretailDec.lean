module
public import Rind.Aarch64.AesGcm8x192Slices
@[expose] public section

open VG VG.AArch64 VG.VectorCrypto Rind.AArch64 rind.aarch64.asm rind.vale rind.simd rind.s2n

/-!
# The decrypting prepretail

`decPrepretail_ok`: the decrypting kernel's prepretail, from `RoundPre`,
leaves the eight streams of the tail (`Streams`) and hashes the eight
ciphertext blocks of the last full group into `v19`, changing only vector
registers. Each lane, the counter, and the hash are slices of their own
(`vrun_slice`); the hash's sums are `accum`'s by the table's powers, and its
reduction is `decReduce_ok`.
-/

namespace rind.aarch64.gcm8x192

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- The decrypting prepretail computes the tail's streams and the hash of the last full group. -/
theorem decPrepretail_ok {s : S} {nonce : BitVec 96} {c : Nat} {k : Nat → BitVec 128} {H : BitVec 128}
    (pre : RoundPre s nonce c k H) :
    ∃ s' t, execBlock I AesGcm8x192.decPrepretail s = some (s', t) ∧ Streams s' nonce c k ∧
      s'.vg.v .v19 = nistGhash H (s.vg.v .v19)
        ((List.range 8).map fun i => reverseBytesQuad32 (s.vg.v (blockReg i))) ∧
      s'.vg.mem = s.vg.mem ∧ flags s'.vg = flags s.vg ∧ Frame s s' clobbered [] := by
  obtain ⟨t, ht⟩ := execBlock_vrun _ s (vok_of pre dec_ok)
  have K0 := pre.keys 0 (by decide); have K1 := pre.keys 1 (by decide); have K2 := pre.keys 2 (by decide)
  have K3 := pre.keys 3 (by decide); have K4 := pre.keys 4 (by decide); have K5 := pre.keys 5 (by decide)
  have K6 := pre.keys 6 (by decide); have K7 := pre.keys 7 (by decide); have K8 := pre.keys 8 (by decide)
  have K9 := pre.keys 9 (by decide); have K10 := pre.keys 10 (by decide)
  have K11 := pre.keys 11 (by decide); have K12 := pre.keys 12 (by decide)
  simp only [Nat.reduceMul, add_zero64] at K0 K1 K2 K3 K4 K5 K6 K7 K8 K9 K10 K11 K12
  have C0 := pre.ctr 0 (by decide); have C1 := pre.ctr 1 (by decide); have C2 := pre.ctr 2 (by decide)
  have C3 := pre.ctr 3 (by decide); have C4 := pre.ctr 4 (by decide)
  simp only [ctrReg, List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.add_zero] at C0 C1 C2 C3 C4
  have C30 := pre.ctr30
  have C31 := pre.inc
  have T0 := pre.table 0 (by decide); have T1 := pre.table 1 (by decide); have T2 := pre.table 2 (by decide)
  have T3 := pre.table 3 (by decide); have T4 := pre.table 4 (by decide); have T5 := pre.table 5 (by decide)
  have T6 := pre.table 6 (by decide); have T7 := pre.table 7 (by decide); have T8 := pre.table 8 (by decide)
  have T9 := pre.table 9 (by decide); have T10 := pre.table 10 (by decide)
  have T11 := pre.table 11 (by decide)
  simp only [Nat.reduceMul, add_zero64, htable8, htable4, List.cons_append, List.nil_append,
    List.getElem!_cons_zero, List.getElem!_cons_succ, byteswap128_eq] at T0 T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11
  have M := pre.modc
  have frame : Frame s { s with vg := vrun AesGcm8x192.decPrepretail s.vg } clobbered [] :=
    ⟨fun r _ => by dsimp only; rw [vrun_gpr], fun r hr => vrun_ne _ _ fun i hi hd => hr (dec_dsts i hi r hd),
      vrun_sp _ _, vrun_others _ _, rfl⟩
  have slice (R : List VReg) (hc : AesGcm8x192.decPrepretail.all (closed R) = true) (r : VReg) (hr : r ∈ R) :=
    vrun_slice R _ hc s.vg s.vg rfl rfl (fun _ _ => rfl) r hr
  refine ⟨_, t, ht, ⟨fun i hi => ?_, ?_, ?_, ?_⟩, ?_, vrun_mem _ _, vrun_flags _ _, frame⟩
  · dsimp only
    rw [slice (laneRegs i) (dec_lane i hi) _ (List.mem_cons_self ..)]
    interval_cases i <;>
    · simp only [ctrReg, List.getElem!_cons_zero, List.getElem!_cons_succ]
      vslice
      simp only [aesRounds192, aesRound, K0, K1, K2,
        K3, K4, K5, K6, K7, K8, K9, K10, K11, C0, C1, C2, C3, C4, C30, C31, rev32b_rev32b, add_ctr,
        Nat.add_assoc, Nat.reduceAdd, Nat.add_zero]
  · dsimp only
    rw [slice (laneRegs 0) (dec_lane 0 (by decide)) .v26 (by decide)]
    vslice
    exact K12
  · dsimp only
    rw [slice (laneRegs 5) (dec_lane 5 (by decide)) .v30 (by decide)]
    vslice
    simp only [C30, C31, add_ctr, Nat.add_assoc, Nat.reduceAdd]
  · exact (frame.v .v31 (by decide)).trans C31
  · dsimp only
    rw [slice ghashRegs dec_ghash .v19 (by decide), ← List.take_append_drop 71 (List.filter _ _), dec_split,
      vrun_append, decReduce_ok _ (by vslice; rw [M])]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil]
    rw [nistGhash_reduceAll]
    simp only [blockReg, List.getElem!_cons_zero, List.getElem!_cons_succ, pows, List.length_cons, List.length_nil,
      Nat.reduceAdd, reduceAll, accum]
    vslice
    congr 1 <;>
    · simp only [M, rev64b_eq, ext_swap, vdword_zero, vdword_one, polyMul_eq, lo_setWidth, karaTerms, T0, T1, T2,
        T3, T4, T5, T6, T7, T8, T9, T10, T11, karatsubaMid_eq, trn1_d2, trn2_d2, lo_xor, hi_xor, lo_swap,
        hi_swap, lo_append, hi_append]
      ac_rfl

end rind.aarch64.gcm8x192

/-- info: 'rind.aarch64.gcm8x192.decPrepretail_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.gcm8x192.decPrepretail_ok
