module
public import Rind.Aarch64.AesGcm8x192Chain
@[expose] public section

open VG VG.AArch64 VG.VectorCrypto Rind.AArch64 rind.aarch64.asm rind.vale rind.simd rind.s2n

namespace rind.aarch64.gcm8x192

/-!
# Entering the tail

`encTail` and `decTail` load the table's last six entries, compute the
first tail block's output, and compare the length for the chain. From
`Entry`, the state both paths reach after their full groups, they leave
`TailPre`.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- The state before the tail: `m` blocks left in place at `x0`, ending at
`x4`, the streams from counter `c`, and `acc` the hash so far. -/
structure Entry (enc : Bool) (s : S) (m : Nat) (nonce : BitVec 96) (c : Nat) (k : Nat → BitVec 128)
    (H acc : BitVec 128) : Prop where
  pos : 0 < m
  le : m ≤ 8
  streams : Streams s nonce c k
  acc : s.vg.v .v19 = acc
  inPlace : s.vg.gpr .x2 = s.vg.gpr .x0
  x4 : s.vg.gpr .x4 = s.vg.gpr .x0 + BitVec.ofNat 64 (16 * m)
  table : ∀ i < 12, s.vg.mem.read (s.vg.gpr .x6 + BitVec.ofNat 64 (16 * i)) 16 = tab H i
  rtable : ∀ i < 12, InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x6 + BitVec.ofNat 64 (16 * i)) 16
  dtable : ∀ b < 192, 16 * m ≤ (s.vg.gpr .x6 + BitVec.ofNat 64 b - s.vg.gpr .x0).toNat
  rbuf : ∀ i < m, InRegions s.vg.wr (s.vg.gpr .x0 + BitVec.ofNat 64 (16 * i)) 16

/-- `TailPre` of any state the tail block can leave. -/
theorem tailPre_of {enc : Bool} {m : Nat} {nonce : BitVec 96} {c : Nat} {k : Nat → BitVec 128}
    {H acc : BitVec 128} {s s' : S} (h : Entry enc s m nonce c k H acc)
    (mem : s'.vg.mem = s.vg.mem) (rd : s'.vg.rd = s.vg.rd) (wr : s'.vg.wr = s.vg.wr)
    (x2 : s'.vg.gpr .x2 = s.vg.gpr .x2) (x6 : s'.vg.gpr .x6 = s.vg.gpr .x6)
    (x0 : s'.vg.gpr .x0 = s.vg.gpr .x0 + 16#64) (x5 : s'.vg.gpr .x5 = BitVec.ofNat 64 (16 * m))
    (ct : s'.vg.v .v9 = if enc then s.vg.mem.read (s.vg.gpr .x0) 16 ^^^ s.vg.v .v0 ^^^ s.vg.v .v26
      else s.vg.mem.read (s.vg.gpr .x0) 16)
    (out : enc = false → s'.vg.v .v12 = s.vg.mem.read (s.vg.gpr .x0) 16 ^^^ s.vg.v .v0 ^^^ s.vg.v .v26)
    (pend : s'.vg.v .v16 = swap (s.vg.v .v19)) (key : s'.vg.v .v29 = s.vg.v .v26)
    (lanes : ∀ i < 8, s'.vg.v (ctrReg i) = s.vg.v (ctrReg i))
    (v30 : s'.vg.v .v30 = s.vg.v .v30) (v31 : s'.vg.v .v31 = s.vg.v .v31)
    (high : ∀ i < 6, s'.vg.v (tableReg i) = tab H (6 + i))
    (gt : CondCode.gt.holds s'.vg = decide (7 < m)) :
    TailPre ⟨enc, m, s', nonce, c, k, acc, H⟩ := by
  have hq : (⟨enc, m, s', nonce, c, k, acc, H⟩ : Tail).q = s.vg.gpr .x0 := by
    simp only [Tail.q, x2, h.inPlace]
  have inp0 : (⟨enc, m, s', nonce, c, k, acc, H⟩ : Tail).inp 0 = s.vg.mem.read (s.vg.gpr .x0) 16 := by
    rw [Tail.inp, hq, block, mem, Nat.mul_zero, add_zero64]
  have ks0 : keystream nonce c k 0 = s.vg.v .v0 ^^^ s.vg.v .v26 := by
    have l0 := h.streams.lanes 0 (by decide)
    simp only [ctrReg, List.getElem!_cons_zero] at l0
    rw [keystream, ← aesRounds192_eq, h.streams.last, l0]
  refine ⟨h.pos, h.le, fun i hi => ?_, fun i hi => ?_, fun b hb => ?_, fun i hi => ?_, ?_, x5, ?_, ?_, ?_, ?_,
    fun i hi => ?_, ?_, ?_, high, gt⟩
  · simp only [mem, x6]; exact h.table i hi
  · simp only [rd, wr, x6]; exact h.rtable i hi
  · rw [hq]; simp only [x6]; exact h.dtable b hb
  · rw [hq]; simp only [wr]; exact h.rbuf i hi
  · rw [hq]; exact x0
  · simp only [ct, Tail.ct, Tail.out, inp0, ks0, BitVec.xor_assoc]
  · intro he
    simp only [out he, Tail.out, inp0, ks0, BitVec.xor_assoc]
  · simp only [pend, h.acc]
  · simp only [key, h.streams.last]
  · simp only [lanes i hi, h.streams.lanes i hi, Tail.lane]
  · simp only [v30, h.streams.next]
  · simp only [v31, h.streams.inc]

/-- The tail's block, from `Entry`, leaves `TailPre` with memory unchanged. -/
theorem tail_ok {enc : Bool} {m : Nat} {nonce : BitVec 96} {c : Nat} {k : Nat → BitVec 128}
    {H acc : BitVec 128} {s : S} (h : Entry enc s m nonce c k H acc) :
    ∃ s' t, execBlock I (if enc then AesGcm8x192.encTail else AesGcm8x192.decTail) s = some (s', t) ∧
      TailPre ⟨enc, m, s', nonce, c, k, acc, H⟩ ∧ s'.vg.mem = s.vg.mem ∧ Frame s s' vectors [.x0, .x5] := by
  have hm := h.le
  have hp := h.pos
  have x5v : s.vg.gpr .x4 - s.vg.gpr .x0 = BitVec.ofNat 64 (16 * m) := by
    rw [h.x4, BitVec.add_comm, BitVec.add_sub_cancel]
  have r0 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x0) 16 := by
    have := inRegions_append (rs := s.vg.rd) (h.rbuf 0 hp)
    simpa [add_zero64] using this
  have t6 := h.rtable 6 (by decide); have t7 := h.rtable 7 (by decide); have t8 := h.rtable 8 (by decide)
  have t9 := h.rtable 9 (by decide); have t10 := h.rtable 10 (by decide); have t11 := h.rtable 11 (by decide)
  have T6 := h.table 6 (by decide); have T7 := h.table 7 (by decide); have T8 := h.table 8 (by decide)
  have T9 := h.table 9 (by decide); have T10 := h.table 10 (by decide); have T11 := h.table 11 (by decide)
  simp only [Nat.reduceMul] at t6 t7 t8 t9 t10 t11 T6 T7 T8 T9 T10 T11
  cases enc <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> apply ex2_of_eq
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.decTail, AesGcm8x192.vop, Rind.AArch64.ldVecs, Rind.AArch64.advance, VG.AArch64.addr,
      Rind.AArch64.ldQ, Int.reduceAdd, Int.reduceMod, Int.reduceLE, Int.reduceLT, BitVec.ofInt_ofNat, VArr.esize, Nat.reduceLeDiff, eq_self_iff_true, add_zero64, post_16, x5v, T6, T7, T8, T9, T10, T11]
    rfl
  rotate_left
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.encTail, AesGcm8x192.vop, Rind.AArch64.ldVecs, Rind.AArch64.advance, VG.AArch64.addr,
      Rind.AArch64.ldQ, Int.reduceAdd, Int.reduceMod, Int.reduceLE, Int.reduceLT, BitVec.ofInt_ofNat, VArr.esize, Nat.reduceLeDiff, eq_self_iff_true, add_zero64, post_16, x5v, T6, T7, T8, T9, T10, T11]
    rfl
  all_goals
    refine ⟨tailPre_of h ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, ?_, ?_⟩
    all_goals try simp only [v_setV', v_flagsAdd', v_write, mem_setV', mem_flagsAdd', mem_write, gpr_setV',
      gpr_flagsAdd', gpr_write, rd_setV', rd_flagsAdd', rd_write, wr_setV', wr_flagsAdd', wr_write, gt_setV',
      reduceCtorEq, ↓reduceIte, Bool.false_eq_true, ne_eq, not_false_eq_true]
  iterate 2
    · first | exact fun h => h.elim | exact fun _ => True.intro
    · exact ext_swap _
    · intro i hi
      interval_cases i <;> simp only [ctrReg, List.getElem!_cons_zero, List.getElem!_cons_succ, reduceCtorEq,
        ↓reduceIte]
    · intro i hi
      interval_cases i <;> simp only [tableReg, List.getElem!_cons_zero, List.getElem!_cons_succ, reduceCtorEq,
        ↓reduceIte, Nat.reduceAdd]
    · rw [gt_cmp _ (16 * m) 112 (by omega) (by decide), decide_eq_decide]; omega
    · refine ⟨fun r hr => ?_, fun r hr => ?_, by simp only [sp_setV', sp_flagsAdd', sp_write],
        by simp only [others_setV', others_flagsAdd', others_write], x29_mk' _ _⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp only [gpr_setV', gpr_flagsAdd', gpr_write, hr, ↓reduceIte]
      · exact absurd (by cases r <;> simp [vectors, clobbered]) hr

/-- info: 'rind.aarch64.gcm8x192.tail_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tail_ok

end rind.aarch64.gcm8x192
