module
public import Rind.Aarch64.AesGcm8x192Tail
@[expose] public section

open VG VG.AArch64 VG.VectorCrypto Rind.AArch64 rind.aarch64.asm rind.vale rind.simd rind.s2n

namespace rind.aarch64.gcm8x192

/-!
# The tail's shifts

Each shift for at most `l` blocks keeps `ShiftInv`: it moves the streams
up a register, backs the counter up by one, and compares the length for
the next branch.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-! The shifts compare without writing a general register, so a state
after the comparison differs from the one before it only in its flags and
vector registers. These copies of the projection lemmas carry proofs, so
the kernel never checks a step by comparing such states, which would
evaluate the carry of a symbolic sum. -/

section
variable (g : VG.AArch64.State) (a b : BitVec 64) (c : Bool) (r r' : VReg) (x : BitVec 128)
theorem v_setV' : (g.setV r x).v r' = if r' = r then x else g.v r' := by cases g; rfl
theorem gpr_setV' : (g.setV r x).gpr = g.gpr := by cases g; rfl
theorem mem_setV' : (g.setV r x).mem = g.mem := by cases g; rfl
theorem sp_setV' : (g.setV r x).sp = g.sp := by cases g; rfl
theorem others_setV' : others (g.setV r x) = others g := by cases g; rfl
theorem v_flagsAdd' : (g.flagsAdd a b c).v = g.v := by cases g; rfl
theorem gpr_flagsAdd' : (g.flagsAdd a b c).gpr = g.gpr := by cases g; rfl
theorem mem_flagsAdd' : (g.flagsAdd a b c).mem = g.mem := by cases g; rfl
theorem sp_flagsAdd' : (g.flagsAdd a b c).sp = g.sp := by cases g; rfl
theorem others_flagsAdd' : others (g.flagsAdd a b c) = others g := by cases g; rfl
theorem gt_setV' : CondCode.gt.holds (g.setV r x) = CondCode.gt.holds g := by cases g; rfl
theorem x29_mk' (y : BitVec 64) : ({ vg := g, x29 := y } : S).x29 = y := by cases g; rfl
theorem rd_setV' : (g.setV r x).rd = g.rd := by cases g; rfl
theorem wr_setV' : (g.setV r x).wr = g.wr := by cases g; rfl
theorem rd_flagsAdd' : (g.flagsAdd a b c).rd = g.rd := by cases g; rfl
theorem wr_flagsAdd' : (g.flagsAdd a b c).wr = g.wr := by cases g; rfl
end

/-- `decShift3` loads after its comparison, so its run splits there: the
load's region and value are stated of the state after the comparison, which
the caller rewrites by proof instead of by the kernel comparing states. -/
theorem decShift3_split {s s1 : S} {t1 : List Leak} {y : BitVec 128}
    (h1 : execBlock I (AesGcm8x192.decShift3.take 3) s = some (s1, t1))
    (hr : InRegions (s1.vg.rd ++ s1.vg.wr) (s1.vg.gpr .x6 + 64#64) 16)
    (hm : s1.vg.mem.read (s1.vg.gpr .x6 + 64#64) 16 = y) :
    ∃ t, execBlock I AesGcm8x192.decShift3 s =
      some ({ vg := (s1.vg.setV .v6 (s1.vg.v .v1)).setV .v24 y, x29 := s1.x29 }, t) := by
  rw [← List.take_append_drop 3 AesGcm8x192.decShift3]
  exact ⟨_, execBlock_append_of h1 (by
    rw [execBlock_acc]
    a64_run [AesGcm8x192.decShift3, List.drop_succ_cons, List.drop_zero, AesGcm8x192.vop, VG.AArch64.addr,
      VArr.esize, Nat.reduceLeDiff, eq_self_iff_true, add_zero64, hm]
    rfl)⟩

theorem shift7_ok {T : Tail} {s : S} (pre : TailPre T) (h : ShiftInv T 8 s) (hm : T.m ≤ 7) :
    ∃ s' t, execBlock I (if T.enc then AesGcm8x192.encShift7 else AesGcm8x192.decShift7) s = some (s', t) ∧
      ShiftInv T 7 s' := by
  have hp := pre.pos
  have x5 : s.vg.gpr .x5 = BitVec.ofNat 64 (16 * T.m) := by rw [h.frame.gpr .x5 (by simp)]; exact pre.x5
  cases henc : T.enc <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> apply ex2_of_eq
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.decShift7, AesGcm8x192.vop, x5]
    rfl
  rotate_left
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.encShift7, AesGcm8x192.vop, x5]
    rfl
  all_goals
    apply h.shift pre (by decide) hm
    · refine ⟨fun r _ => by simp only [gpr_setV', gpr_flagsAdd'], fun r hr => ?_,
        by simp only [sp_setV', sp_flagsAdd'], by simp only [others_setV', others_flagsAdd'], x29_mk' _ _⟩
      simp only [shiftRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [v_setV', v_flagsAdd', hr, ↓reduceIte]
    · simp only [mem_setV', mem_flagsAdd']
    · intro i h0 hi
      interval_cases i <;> simp only [ctrReg, List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.reduceSub,
        Nat.reduceAdd, v_setV', v_flagsAdd', reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    · simp only [v_setV', v_flagsAdd', reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    · simp only [v_setV', v_flagsAdd', reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    · simp only [v_setV', v_flagsAdd', reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    · simp only [v_setV', v_flagsAdd', reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    · intro _
      simp only [gt_setV']
      rw [gt_cmp _ (16 * T.m) 96 (by omega) (by decide), decide_eq_decide]
      omega

theorem shift6_ok {T : Tail} {s : S} (pre : TailPre T) (h : ShiftInv T 7 s) (hm : T.m ≤ 6) :
    ∃ s' t, execBlock I (if T.enc then AesGcm8x192.encShift6 else AesGcm8x192.decShift6) s = some (s', t) ∧
      ShiftInv T 6 s' := by
  have hp := pre.pos
  have x5 : s.vg.gpr .x5 = BitVec.ofNat 64 (16 * T.m) := by rw [h.frame.gpr .x5 (by simp)]; exact pre.x5
  cases henc : T.enc <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> apply ex2_of_eq
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.decShift6, AesGcm8x192.vop, x5]
    rfl
  rotate_left
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.encShift6, AesGcm8x192.vop, x5]
    rfl
  all_goals
    apply h.shift pre (by decide) hm
    · refine ⟨fun r _ => by simp only [gpr_setV', gpr_flagsAdd'], fun r hr => ?_,
        by simp only [sp_setV', sp_flagsAdd'], by simp only [others_setV', others_flagsAdd'], x29_mk' _ _⟩
      simp only [shiftRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [v_setV', v_flagsAdd', hr, ↓reduceIte]
    · simp only [mem_setV', mem_flagsAdd']
    · intro i h0 hi
      interval_cases i <;> simp only [ctrReg, List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.reduceSub,
        Nat.reduceAdd, v_setV', v_flagsAdd', reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    · simp only [v_setV', v_flagsAdd', reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    · simp only [v_setV', v_flagsAdd', reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    · simp only [v_setV', v_flagsAdd', reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    · simp only [v_setV', v_flagsAdd', reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    · intro _
      simp only [gt_setV']
      rw [gt_cmp _ (16 * T.m) 80 (by omega) (by decide), decide_eq_decide]
      omega

theorem shift5_ok {T : Tail} {s : S} (pre : TailPre T) (h : ShiftInv T 6 s) (hm : T.m ≤ 5) :
    ∃ s' t, execBlock I (if T.enc then AesGcm8x192.encShift5 else AesGcm8x192.decShift5) s = some (s', t) ∧
      ShiftInv T 5 s' := by
  have hp := pre.pos
  have x5 : s.vg.gpr .x5 = BitVec.ofNat 64 (16 * T.m) := by rw [h.frame.gpr .x5 (by simp)]; exact pre.x5
  cases henc : T.enc <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> apply ex2_of_eq
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.decShift5, AesGcm8x192.vop, x5]
    rfl
  rotate_left
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.encShift5, AesGcm8x192.vop, x5]
    rfl
  all_goals
    apply h.shift pre (by decide) hm
    · refine ⟨fun r _ => by simp only [gpr_setV', gpr_flagsAdd'], fun r hr => ?_,
        by simp only [sp_setV', sp_flagsAdd'], by simp only [others_setV', others_flagsAdd'], x29_mk' _ _⟩
      simp only [shiftRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [v_setV', v_flagsAdd', hr, ↓reduceIte]
    · simp only [mem_setV', mem_flagsAdd']
    · intro i h0 hi
      interval_cases i <;> simp only [ctrReg, List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.reduceSub,
        Nat.reduceAdd, v_setV', v_flagsAdd', reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    · simp only [v_setV', v_flagsAdd', reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    · simp only [v_setV', v_flagsAdd', reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    · simp only [v_setV', v_flagsAdd', reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    · simp only [v_setV', v_flagsAdd', reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    · intro _
      simp only [gt_setV']
      rw [gt_cmp _ (16 * T.m) 64 (by omega) (by decide), decide_eq_decide]
      omega

theorem shift4_ok {T : Tail} {s : S} (pre : TailPre T) (h : ShiftInv T 5 s) (hm : T.m ≤ 4) :
    ∃ s' t, execBlock I (if T.enc then AesGcm8x192.encShift4 else AesGcm8x192.decShift4) s = some (s', t) ∧
      ShiftInv T 4 s' := by
  have hp := pre.pos
  have x5 : s.vg.gpr .x5 = BitVec.ofNat 64 (16 * T.m) := by rw [h.frame.gpr .x5 (by simp)]; exact pre.x5
  cases henc : T.enc <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> apply ex2_of_eq
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.decShift4, AesGcm8x192.vop, x5]
    rfl
  rotate_left
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.encShift4, AesGcm8x192.vop, x5]
    rfl
  all_goals
    apply h.shift pre (by decide) hm
    · refine ⟨fun r _ => by simp only [gpr_setV', gpr_flagsAdd'], fun r hr => ?_,
        by simp only [sp_setV', sp_flagsAdd'], by simp only [others_setV', others_flagsAdd'], x29_mk' _ _⟩
      simp only [shiftRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [v_setV', v_flagsAdd', hr, ↓reduceIte]
    · simp only [mem_setV', mem_flagsAdd']
    · intro i h0 hi
      interval_cases i <;> simp only [ctrReg, List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.reduceSub,
        Nat.reduceAdd, v_setV', v_flagsAdd', reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    · simp only [v_setV', v_flagsAdd', reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    · simp only [v_setV', v_flagsAdd', reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    · simp only [v_setV', v_flagsAdd', reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    · simp only [v_setV', v_flagsAdd', reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    · intro _
      simp only [gt_setV']
      rw [gt_cmp _ (16 * T.m) 48 (by omega) (by decide), decide_eq_decide]
      omega

theorem shift3_ok {T : Tail} {s : S} (pre : TailPre T) (h : ShiftInv T 4 s) (hm : T.m ≤ 3) :
    ∃ s' t, execBlock I (if T.enc then AesGcm8x192.encShift3 else AesGcm8x192.decShift3) s = some (s', t) ∧
      ShiftInv T 3 s' := by
  have hp := pre.pos
  have x5 : s.vg.gpr .x5 = BitVec.ofNat 64 (16 * T.m) := by rw [h.frame.gpr .x5 (by simp)]; exact pre.x5
  have t4 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x6 + 64#64) 16 := by
    rw [h.frame.rd, h.frame.wr, h.frame.gpr .x6 (by simp)]; exact pre.rtable 4 (by decide)
  have T4 : s.vg.mem.read (s.vg.gpr .x6 + 64#64) 16 = tab T.H 4 := by
    rw [h.mem, h.frame.gpr .x6 (by simp)]; exact pre.table 4 (by decide)
  cases henc : T.enc <;> simp only [Bool.false_eq_true, ↓reduceIte]
  on_goal 2 =>
    apply ex2_of_eq
    · rw [execBlock_acc]
      a64_run [AesGcm8x192.encShift3, AesGcm8x192.vop, VG.AArch64.addr, VArr.esize, Nat.reduceLeDiff,
        eq_self_iff_true, add_zero64, x5, T4]
      rfl
  on_goal 1 =>
    obtain ⟨t, ht⟩ := decShift3_split (s := s) (y := tab T.H 4)
      (by
        rw [execBlock_acc]
        a64_run [AesGcm8x192.decShift3, List.take_succ_cons, List.take_zero, AesGcm8x192.vop, x5]
        rfl)
      (by simp only [rd_flagsAdd', wr_flagsAdd', rd_setV', wr_setV', gpr_flagsAdd', gpr_setV']; exact t4)
      (by simp only [mem_flagsAdd', mem_setV', gpr_flagsAdd', gpr_setV']; exact T4)
    refine ⟨_, t, ht, ?_⟩
  all_goals
    apply h.shift pre (by decide) hm
    · refine ⟨fun r _ => by simp only [gpr_setV', gpr_flagsAdd'], fun r hr => ?_,
        by simp only [sp_setV', sp_flagsAdd'], by simp only [others_setV', others_flagsAdd'], x29_mk' _ _⟩
      simp only [shiftRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [v_setV', v_flagsAdd', hr, ↓reduceIte]
    · simp only [mem_setV', mem_flagsAdd']
    · intro i h0 hi
      interval_cases i <;> simp only [ctrReg, List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.reduceSub,
        Nat.reduceAdd, v_setV', v_flagsAdd', reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    · simp only [v_setV', v_flagsAdd', reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    · simp only [v_setV', v_flagsAdd', reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    · simp only [v_setV', v_flagsAdd', reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    · simp only [v_setV', v_flagsAdd', reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    · intro _
      simp only [gt_setV']
      rw [gt_cmp _ (16 * T.m) 32 (by omega) (by decide), decide_eq_decide]
      omega

theorem shift2_ok {T : Tail} {s : S} (pre : TailPre T) (h : ShiftInv T 3 s) (hm : T.m ≤ 2) :
    ∃ s' t, execBlock I (if T.enc then AesGcm8x192.encShift2 else AesGcm8x192.decShift2) s = some (s', t) ∧
      ShiftInv T 2 s' := by
  have hp := pre.pos
  have x5 : s.vg.gpr .x5 = BitVec.ofNat 64 (16 * T.m) := by rw [h.frame.gpr .x5 (by simp)]; exact pre.x5
  cases henc : T.enc <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> apply ex2_of_eq
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.decShift2, AesGcm8x192.vop, x5]
    rfl
  rotate_left
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.encShift2, AesGcm8x192.vop, x5]
    rfl
  all_goals
    apply h.shift pre (by decide) hm
    · refine ⟨fun r _ => by simp only [gpr_setV', gpr_flagsAdd'], fun r hr => ?_,
        by simp only [sp_setV', sp_flagsAdd'], by simp only [others_setV', others_flagsAdd'], x29_mk' _ _⟩
      simp only [shiftRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [v_setV', v_flagsAdd', hr, ↓reduceIte]
    · simp only [mem_setV', mem_flagsAdd']
    · intro i h0 hi
      obtain rfl : i = 1 := by omega
      simp only [ctrReg, List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.reduceSub, Nat.reduceAdd, v_setV',
        v_flagsAdd', reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    · simp only [v_setV', v_flagsAdd', reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    · simp only [v_setV', v_flagsAdd', reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    · simp only [v_setV', v_flagsAdd', reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    · simp only [v_setV', v_flagsAdd', reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    · intro _
      simp only [gt_setV']
      rw [gt_cmp _ (16 * T.m) 16 (by omega) (by decide), decide_eq_decide]
      omega

theorem shift1_ok {T : Tail} {s : S} (pre : TailPre T) (h : ShiftInv T 2 s) (hm : T.m ≤ 1) :
    ∃ s' t, execBlock I (if T.enc then AesGcm8x192.encShift1 else AesGcm8x192.decShift1) s = some (s', t) ∧
      ShiftInv T 1 s' := by
  have hp := pre.pos
  have x5 : s.vg.gpr .x5 = BitVec.ofNat 64 (16 * T.m) := by rw [h.frame.gpr .x5 (by simp)]; exact pre.x5
  have t1 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x6 + 16#64) 16 := by
    rw [h.frame.rd, h.frame.wr, h.frame.gpr .x6 (by simp)]; exact pre.rtable 1 (by decide)
  have T1 : s.vg.mem.read (s.vg.gpr .x6 + 16#64) 16 = tab T.H 1 := by
    rw [h.mem, h.frame.gpr .x6 (by simp)]; exact pre.table 1 (by decide)
  cases henc : T.enc <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> apply ex2_of_eq
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.decShift1, AesGcm8x192.vop, VG.AArch64.addr, VArr.esize, Nat.reduceLeDiff,
      eq_self_iff_true, add_zero64, x5, T1]
    rfl
  rotate_left
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.encShift1, AesGcm8x192.vop, VG.AArch64.addr, VArr.esize, Nat.reduceLeDiff,
      eq_self_iff_true, add_zero64, x5, T1]
    rfl
  all_goals
    apply h.shift pre (by decide) hm
    · refine ⟨fun r _ => by simp only [gpr_setV', gpr_flagsAdd'], fun r hr => ?_,
        by simp only [sp_setV', sp_flagsAdd'], by simp only [others_setV', others_flagsAdd'], x29_mk' _ _⟩
      simp only [shiftRegs, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp only [v_setV', v_flagsAdd', hr, ↓reduceIte]
    · simp only [mem_setV', mem_flagsAdd']
    · intro i h0 hi
      omega
    · simp only [v_setV', v_flagsAdd', reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    · simp only [v_setV', v_flagsAdd', reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    · simp only [v_setV', v_flagsAdd', reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    · simp only [v_setV', v_flagsAdd', reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff]
    · intro h1; omega

end rind.aarch64.gcm8x192

/-- info: 'rind.aarch64.gcm8x192.shift7_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.gcm8x192.shift7_ok

/-- info: 'rind.aarch64.gcm8x192.shift6_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.gcm8x192.shift6_ok

/-- info: 'rind.aarch64.gcm8x192.shift5_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.gcm8x192.shift5_ok

/-- info: 'rind.aarch64.gcm8x192.shift4_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.gcm8x192.shift4_ok

/-- info: 'rind.aarch64.gcm8x192.shift3_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.gcm8x192.shift3_ok

/-- info: 'rind.aarch64.gcm8x192.shift2_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.gcm8x192.shift2_ok

/-- info: 'rind.aarch64.gcm8x192.shift1_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.gcm8x192.shift1_ok
