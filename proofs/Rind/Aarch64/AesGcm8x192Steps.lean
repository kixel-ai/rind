module
public import Rind.Aarch64.AesGcm8x192Tail
@[expose] public section

open VG VG.AArch64 VG.VectorCrypto Rind.AArch64 rind.aarch64.asm rind.vale rind.simd rind.s2n

namespace rind.aarch64.gcm8x192

/-!
# The tail's steps

Each step keeps `TailInv` (`TailInv.step`): it stores block `j`, hashes it
with its power of the key, and loads and encrypts or decrypts the next.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

theorem step1_ok {T : Tail} {j : Nat} {s : S} (pre : TailPre T) (h : TailInv T j s) (hK : T.m - 1 - j = 1) :
    ∃ s' t, execBlock I (if T.enc then AesGcm8x192.encStep1 else AesGcm8x192.decStep1) s = some (s', t) ∧
      TailInv T (j + 1) s' := by
  have hm := pre.le
  have hl := h.lt
  obtain ⟨r2, r0, rt⟩ := h.regions pre
  have r0 := r0 (by omega)
  have nw : ∀ v, (s.vg.mem.write (s.vg.gpr .x2) 16 v).read (s.vg.gpr .x0) 16 = T.inp (j + 1) :=
    fun v => (h.next pre (by omega) v).1
  have nr := (h.next pre (by omega) 0).2
  have t1 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x6 + 16#64) 16 := rt 1 (by decide)
  have T1w : ∀ v, (s.vg.mem.write (s.vg.gpr .x2) 16 v).read (s.vg.gpr .x6 + 16#64) 16 = tab T.H 1 :=
    fun v => (h.table pre 1 (by decide) v).1
  have T1r : s.vg.mem.read (s.vg.gpr .x6 + 16#64) 16 = tab T.H 1 := (h.table pre 1 (by decide) 0).2
  have t2 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x6 + 32#64) 16 := rt 2 (by decide)
  have T2w : ∀ v, (s.vg.mem.write (s.vg.gpr .x2) 16 v).read (s.vg.gpr .x6 + 32#64) 16 = tab T.H 2 :=
    fun v => (h.table pre 2 (by decide) v).1
  have T2r : s.vg.mem.read (s.vg.gpr .x6 + 32#64) 16 = tab T.H 2 := (h.table pre 2 (by decide) 0).2
  obtain ⟨E0, E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11⟩ := tab_eq T.H
  have ct := h.ct
  have pd := h.pend
  cases henc : T.enc <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> apply ex2_of_eq
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.decStep1, AesGcm8x192.vop, Rind.AArch64.ldVecs, Rind.AArch64.stVecs,
      Rind.AArch64.advance, VG.AArch64.addr, VArr.esize, Nat.reduceLeDiff, eq_self_iff_true, add_zero64,
      List.range_one, post_16, nw, nr, T1w, T1r, T2w, T2r]
    rfl
  rotate_left
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.encStep1, AesGcm8x192.vop, Rind.AArch64.ldVecs, Rind.AArch64.stVecs,
      Rind.AArch64.advance, VG.AArch64.addr, VArr.esize, Nat.reduceLeDiff, eq_self_iff_true, add_zero64,
      List.range_one, post_16, nw, nr, T1w, T1r, T2w, T2r]
    rfl
  all_goals
    apply h.step pre hK (by decide)
      (regs := [.v8, .v9, .v12, .v16, .v17, .v18, .v19, .v21, .v22, .v26, .v27, .v28]) (by decide)
    · a64_out
    · a64_out
    · a64_out
    · simp only [mem_setV, mem_write, mem_setMem, henc, Bool.false_eq_true, ↓reduceIte]
    · simp only [v_setV, v_write, v_setMem, reduceCtorEq, ↓reduceIte, henc, Bool.false_eq_true, ctrReg,
        Nat.reduceSub, List.getElem!_cons_succ, List.getElem!_cons_zero, BitVec.xor_assoc]
    · intro he
      first | exact absurd (henc.symm.trans he) (by decide) | simp only [v_setV, v_write, v_setMem,
        reduceCtorEq, ↓reduceIte, ctrReg, Nat.reduceSub, List.getElem!_cons_succ, List.getElem!_cons_zero,
        BitVec.xor_assoc]
    · simp only [v_setV, v_write, v_setMem, reduceCtorEq, ↓reduceIte]
    · simp only [v_setV, v_write, v_setMem, reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff, eq_self_iff_true,
        ite_true, accum, Prod.mk.injEq, BitVec.xor_zero, E0, E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11]
      refine ⟨?_, ?_, ?_⟩ <;>
      · simp only [karaTerms, rev64b_eq, polyMul_eq, vdword_zero, vdword_one, lo_xor, hi_xor, lo_swap, hi_swap,
          lo_append, hi_append, lo_setWidth, low_lane, high_lane, extract_lo, extract_hi, narrow_lo,
          karatsubaMid_eq]
        ac_rfl
    · intro hk; omega
    · intro hk; omega
    · intro _
      simp only [v_setV, v_write, v_setMem, reduceCtorEq, ↓reduceIte]

theorem step2_ok {T : Tail} {j : Nat} {s : S} (pre : TailPre T) (h : TailInv T j s) (hK : T.m - 1 - j = 2) :
    ∃ s' t, execBlock I (if T.enc then AesGcm8x192.encStep2 else AesGcm8x192.decStep2) s = some (s', t) ∧
      TailInv T (j + 1) s' := by
  have hm := pre.le
  have hl := h.lt
  obtain ⟨r2, r0, rt⟩ := h.regions pre
  have r0 := r0 (by omega)
  have nw : ∀ v, (s.vg.mem.write (s.vg.gpr .x2) 16 v).read (s.vg.gpr .x0) 16 = T.inp (j + 1) :=
    fun v => (h.next pre (by omega) v).1
  have nr := (h.next pre (by omega) 0).2
  have t3 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x6 + 48#64) 16 := rt 3 (by decide)
  have T3w : ∀ v, (s.vg.mem.write (s.vg.gpr .x2) 16 v).read (s.vg.gpr .x6 + 48#64) 16 = tab T.H 3 :=
    fun v => (h.table pre 3 (by decide) v).1
  have T3r : s.vg.mem.read (s.vg.gpr .x6 + 48#64) 16 = tab T.H 3 := (h.table pre 3 (by decide) 0).2
  have H24 := h.t2 (by omega)
  obtain ⟨E0, E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11⟩ := tab_eq T.H
  have ct := h.ct
  have pd := h.pend
  cases henc : T.enc <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> apply ex2_of_eq
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.decStep2, AesGcm8x192.vop, Rind.AArch64.ldVecs, Rind.AArch64.stVecs,
      Rind.AArch64.advance, VG.AArch64.addr, VArr.esize, Nat.reduceLeDiff, eq_self_iff_true, add_zero64,
      List.range_one, post_16, nw, nr, T3w, T3r]
    rfl
  rotate_left
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.encStep2, AesGcm8x192.vop, Rind.AArch64.ldVecs, Rind.AArch64.stVecs,
      Rind.AArch64.advance, VG.AArch64.addr, VArr.esize, Nat.reduceLeDiff, eq_self_iff_true, add_zero64,
      List.range_one, post_16, nw, nr, T3w, T3r]
    rfl
  all_goals
    apply h.step pre hK (by decide)
      (regs := [.v8, .v9, .v12, .v16, .v17, .v18, .v19, .v23, .v26, .v27, .v28]) (by decide)
    · a64_out
    · a64_out
    · a64_out
    · simp only [mem_setV, mem_write, mem_setMem, henc, Bool.false_eq_true, ↓reduceIte]
    · simp only [v_setV, v_write, v_setMem, reduceCtorEq, ↓reduceIte, henc, Bool.false_eq_true, ctrReg,
        Nat.reduceSub, List.getElem!_cons_succ, List.getElem!_cons_zero, BitVec.xor_assoc]
    · intro he
      first | exact absurd (henc.symm.trans he) (by decide) | simp only [v_setV, v_write, v_setMem,
        reduceCtorEq, ↓reduceIte, ctrReg, Nat.reduceSub, List.getElem!_cons_succ, List.getElem!_cons_zero,
        BitVec.xor_assoc]
    · simp only [v_setV, v_write, v_setMem, reduceCtorEq, ↓reduceIte]
    · simp only [v_setV, v_write, v_setMem, reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff, eq_self_iff_true,
        ite_true, accum, Prod.mk.injEq, BitVec.xor_zero, H24, E0, E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11]
      refine ⟨?_, ?_, ?_⟩ <;>
      · simp only [karaTerms, rev64b_eq, polyMul_eq, vdword_zero, vdword_one, lo_xor, hi_xor, lo_swap, hi_swap,
          lo_append, hi_append, lo_setWidth, low_lane, high_lane, extract_lo, extract_hi, narrow_lo,
          karatsubaMid_eq]
        ac_rfl
    · intro hk; omega
    · intro hk; omega
    · intro hk; omega

theorem step3_ok {T : Tail} {j : Nat} {s : S} (pre : TailPre T) (h : TailInv T j s) (hK : T.m - 1 - j = 3) :
    ∃ s' t, execBlock I (if T.enc then AesGcm8x192.encStep3 else AesGcm8x192.decStep3) s = some (s', t) ∧
      TailInv T (j + 1) s' := by
  have hm := pre.le
  have hl := h.lt
  obtain ⟨r2, r0, rt⟩ := h.regions pre
  have r0 := r0 (by omega)
  have nw : ∀ v, (s.vg.mem.write (s.vg.gpr .x2) 16 v).read (s.vg.gpr .x0) 16 = T.inp (j + 1) :=
    fun v => (h.next pre (by omega) v).1
  have nr := (h.next pre (by omega) 0).2
  have t4 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x6 + 64#64) 16 := rt 4 (by decide)
  have T4w : ∀ v, (s.vg.mem.write (s.vg.gpr .x2) 16 v).read (s.vg.gpr .x6 + 64#64) 16 = tab T.H 4 :=
    fun v => (h.table pre 4 (by decide) v).1
  have T4r : s.vg.mem.read (s.vg.gpr .x6 + 64#64) 16 = tab T.H 4 := (h.table pre 4 (by decide) 0).2
  have t5 : InRegions (s.vg.rd ++ s.vg.wr) (s.vg.gpr .x6 + 80#64) 16 := rt 5 (by decide)
  have T5w : ∀ v, (s.vg.mem.write (s.vg.gpr .x2) 16 v).read (s.vg.gpr .x6 + 80#64) 16 = tab T.H 5 :=
    fun v => (h.table pre 5 (by decide) v).1
  have T5r : s.vg.mem.read (s.vg.gpr .x6 + 80#64) 16 = tab T.H 5 := (h.table pre 5 (by decide) 0).2
  obtain ⟨E0, E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11⟩ := tab_eq T.H
  have ct := h.ct
  have pd := h.pend
  cases henc : T.enc <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> apply ex2_of_eq
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.decStep3, AesGcm8x192.vop, Rind.AArch64.ldVecs, Rind.AArch64.stVecs,
      Rind.AArch64.advance, VG.AArch64.addr, VArr.esize, Nat.reduceLeDiff, eq_self_iff_true, add_zero64,
      List.range_one, post_16, nw, nr, T4w, T4r, T5w, T5r]
    rfl
  rotate_left
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.encStep3, AesGcm8x192.vop, Rind.AArch64.ldVecs, Rind.AArch64.stVecs,
      Rind.AArch64.advance, VG.AArch64.addr, VArr.esize, Nat.reduceLeDiff, eq_self_iff_true, add_zero64,
      List.range_one, post_16, nw, nr, T4w, T4r, T5w, T5r]
    rfl
  all_goals
    apply h.step pre hK (by decide)
      (regs := [.v8, .v9, .v12, .v16, .v17, .v18, .v19, .v24, .v25, .v26, .v27, .v28]) (by decide)
    · a64_out
    · a64_out
    · a64_out
    · simp only [mem_setV, mem_write, mem_setMem, henc, Bool.false_eq_true, ↓reduceIte]
    · simp only [v_setV, v_write, v_setMem, reduceCtorEq, ↓reduceIte, henc, Bool.false_eq_true, ctrReg,
        Nat.reduceSub, List.getElem!_cons_succ, List.getElem!_cons_zero, BitVec.xor_assoc]
    · intro he
      first | exact absurd (henc.symm.trans he) (by decide) | simp only [v_setV, v_write, v_setMem,
        reduceCtorEq, ↓reduceIte, ctrReg, Nat.reduceSub, List.getElem!_cons_succ, List.getElem!_cons_zero,
        BitVec.xor_assoc]
    · simp only [v_setV, v_write, v_setMem, reduceCtorEq, ↓reduceIte]
    · simp only [v_setV, v_write, v_setMem, reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff, eq_self_iff_true,
        ite_true, accum, Prod.mk.injEq, BitVec.xor_zero, E0, E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11]
      refine ⟨?_, ?_, ?_⟩ <;>
      · simp only [karaTerms, rev64b_eq, polyMul_eq, vdword_zero, vdword_one, lo_xor, hi_xor, lo_swap, hi_swap,
          lo_append, hi_append, lo_setWidth, low_lane, high_lane, extract_lo, extract_hi, narrow_lo,
          karatsubaMid_eq]
        ac_rfl
    · intro hk; omega
    · intro _
      simp only [v_setV, v_write, v_setMem, reduceCtorEq, ↓reduceIte]
    · intro hk; omega

theorem step4_ok {T : Tail} {j : Nat} {s : S} (pre : TailPre T) (h : TailInv T j s) (hK : T.m - 1 - j = 4) :
    ∃ s' t, execBlock I (if T.enc then AesGcm8x192.encStep4 else AesGcm8x192.decStep4) s = some (s', t) ∧
      TailInv T (j + 1) s' := by
  have hm := pre.le
  have hl := h.lt
  obtain ⟨r2, r0, rt⟩ := h.regions pre
  have r0 := r0 (by omega)
  have nw : ∀ v, (s.vg.mem.write (s.vg.gpr .x2) 16 v).read (s.vg.gpr .x0) 16 = T.inp (j + 1) :=
    fun v => (h.next pre (by omega) v).1
  have nr := (h.next pre (by omega) 0).2
  have hh := h.high (by omega)
  have H0 := hh 0 (by decide)
  have H1 := hh 1 (by decide)
  have H2 := hh 2 (by decide)
  have H3 := hh 3 (by decide)
  have H4 := hh 4 (by decide)
  have H5 := hh 5 (by decide)
  simp only [tableReg, List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.reduceAdd] at H0 H1 H2 H3 H4 H5
  obtain ⟨E0, E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11⟩ := tab_eq T.H
  have ct := h.ct
  have pd := h.pend
  cases henc : T.enc <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> apply ex2_of_eq
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.decStep4, AesGcm8x192.vop, Rind.AArch64.ldVecs, Rind.AArch64.stVecs,
      Rind.AArch64.advance, VG.AArch64.addr, VArr.esize, Nat.reduceLeDiff, eq_self_iff_true, add_zero64,
      List.range_one, post_16, nw, nr]
    rfl
  rotate_left
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.encStep4, AesGcm8x192.vop, Rind.AArch64.ldVecs, Rind.AArch64.stVecs,
      Rind.AArch64.advance, VG.AArch64.addr, VArr.esize, Nat.reduceLeDiff, eq_self_iff_true, add_zero64,
      List.range_one, post_16, nw, nr]
    rfl
  all_goals
    apply h.step pre hK (by decide)
      (regs := [.v8, .v9, .v12, .v16, .v17, .v18, .v19, .v26, .v27, .v28]) (by decide)
    · a64_out
    · a64_out
    · a64_out
    · simp only [mem_setV, mem_write, mem_setMem, henc, Bool.false_eq_true, ↓reduceIte]
    · simp only [v_setV, v_write, v_setMem, reduceCtorEq, ↓reduceIte, henc, Bool.false_eq_true, ctrReg,
        Nat.reduceSub, List.getElem!_cons_succ, List.getElem!_cons_zero, BitVec.xor_assoc]
    · intro he
      first | exact absurd (henc.symm.trans he) (by decide) | simp only [v_setV, v_write, v_setMem,
        reduceCtorEq, ↓reduceIte, ctrReg, Nat.reduceSub, List.getElem!_cons_succ, List.getElem!_cons_zero,
        BitVec.xor_assoc]
    · simp only [v_setV, v_write, v_setMem, reduceCtorEq, ↓reduceIte]
    · simp only [v_setV, v_write, v_setMem, reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff, eq_self_iff_true,
        ite_true, accum, Prod.mk.injEq, BitVec.xor_zero, H0, H1, H2, H3, H4, H5, E0, E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11]
      refine ⟨?_, ?_, ?_⟩ <;>
      · simp only [karaTerms, rev64b_eq, polyMul_eq, vdword_zero, vdword_one, lo_xor, hi_xor, lo_swap, hi_swap,
          lo_append, hi_append, lo_setWidth, low_lane, high_lane, extract_lo, extract_hi, narrow_lo,
          karatsubaMid_eq]
        ac_rfl
    · intro hk; omega
    · intro hk; omega
    · intro hk; omega

theorem step5_ok {T : Tail} {j : Nat} {s : S} (pre : TailPre T) (h : TailInv T j s) (hK : T.m - 1 - j = 5) :
    ∃ s' t, execBlock I (if T.enc then AesGcm8x192.encStep5 else AesGcm8x192.decStep5) s = some (s', t) ∧
      TailInv T (j + 1) s' := by
  have hm := pre.le
  have hl := h.lt
  obtain ⟨r2, r0, rt⟩ := h.regions pre
  have r0 := r0 (by omega)
  have nw : ∀ v, (s.vg.mem.write (s.vg.gpr .x2) 16 v).read (s.vg.gpr .x0) 16 = T.inp (j + 1) :=
    fun v => (h.next pre (by omega) v).1
  have nr := (h.next pre (by omega) 0).2
  have hh := h.high (by omega)
  have H0 := hh 0 (by decide)
  have H1 := hh 1 (by decide)
  have H2 := hh 2 (by decide)
  have H3 := hh 3 (by decide)
  have H4 := hh 4 (by decide)
  have H5 := hh 5 (by decide)
  simp only [tableReg, List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.reduceAdd] at H0 H1 H2 H3 H4 H5
  obtain ⟨E0, E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11⟩ := tab_eq T.H
  have ct := h.ct
  have pd := h.pend
  cases henc : T.enc <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> apply ex2_of_eq
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.decStep5, AesGcm8x192.vop, Rind.AArch64.ldVecs, Rind.AArch64.stVecs,
      Rind.AArch64.advance, VG.AArch64.addr, VArr.esize, Nat.reduceLeDiff, eq_self_iff_true, add_zero64,
      List.range_one, post_16, nw, nr]
    rfl
  rotate_left
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.encStep5, AesGcm8x192.vop, Rind.AArch64.ldVecs, Rind.AArch64.stVecs,
      Rind.AArch64.advance, VG.AArch64.addr, VArr.esize, Nat.reduceLeDiff, eq_self_iff_true, add_zero64,
      List.range_one, post_16, nw, nr]
    rfl
  all_goals
    apply h.step pre hK (by decide)
      (regs := [.v8, .v9, .v12, .v16, .v17, .v18, .v19, .v26, .v27, .v28]) (by decide)
    · a64_out
    · a64_out
    · a64_out
    · simp only [mem_setV, mem_write, mem_setMem, henc, Bool.false_eq_true, ↓reduceIte]
    · simp only [v_setV, v_write, v_setMem, reduceCtorEq, ↓reduceIte, henc, Bool.false_eq_true, ctrReg,
        Nat.reduceSub, List.getElem!_cons_succ, List.getElem!_cons_zero, BitVec.xor_assoc]
    · intro he
      first | exact absurd (henc.symm.trans he) (by decide) | simp only [v_setV, v_write, v_setMem,
        reduceCtorEq, ↓reduceIte, ctrReg, Nat.reduceSub, List.getElem!_cons_succ, List.getElem!_cons_zero,
        BitVec.xor_assoc]
    · simp only [v_setV, v_write, v_setMem, reduceCtorEq, ↓reduceIte]
    · simp only [v_setV, v_write, v_setMem, reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff, eq_self_iff_true,
        ite_true, accum, Prod.mk.injEq, BitVec.xor_zero, H0, H1, H2, H3, H4, H5, E0, E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11]
      refine ⟨?_, ?_, ?_⟩ <;>
      · simp only [karaTerms, rev64b_eq, polyMul_eq, vdword_zero, vdword_one, lo_xor, hi_xor, lo_swap, hi_swap,
          lo_append, hi_append, lo_setWidth, low_lane, high_lane, extract_lo, extract_hi, narrow_lo,
          karatsubaMid_eq]
        ac_rfl
    · intro _ i hi
      interval_cases i <;> simp only [tableReg, List.getElem!_cons_zero, List.getElem!_cons_succ, v_setV,
        v_write, v_setMem, reduceCtorEq, ↓reduceIte]
    · intro hk; omega
    · intro hk; omega

theorem step6_ok {T : Tail} {j : Nat} {s : S} (pre : TailPre T) (h : TailInv T j s) (hK : T.m - 1 - j = 6) :
    ∃ s' t, execBlock I (if T.enc then AesGcm8x192.encStep6 else AesGcm8x192.decStep6) s = some (s', t) ∧
      TailInv T (j + 1) s' := by
  have hm := pre.le
  have hl := h.lt
  obtain ⟨r2, r0, rt⟩ := h.regions pre
  have r0 := r0 (by omega)
  have nw : ∀ v, (s.vg.mem.write (s.vg.gpr .x2) 16 v).read (s.vg.gpr .x0) 16 = T.inp (j + 1) :=
    fun v => (h.next pre (by omega) v).1
  have nr := (h.next pre (by omega) 0).2
  have hh := h.high (by omega)
  have H0 := hh 0 (by decide)
  have H1 := hh 1 (by decide)
  have H2 := hh 2 (by decide)
  have H3 := hh 3 (by decide)
  have H4 := hh 4 (by decide)
  have H5 := hh 5 (by decide)
  simp only [tableReg, List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.reduceAdd] at H0 H1 H2 H3 H4 H5
  obtain ⟨E0, E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11⟩ := tab_eq T.H
  have ct := h.ct
  have pd := h.pend
  cases henc : T.enc <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> apply ex2_of_eq
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.decStep6, AesGcm8x192.vop, Rind.AArch64.ldVecs, Rind.AArch64.stVecs,
      Rind.AArch64.advance, VG.AArch64.addr, VArr.esize, Nat.reduceLeDiff, eq_self_iff_true, add_zero64,
      List.range_one, post_16, nw, nr]
    rfl
  rotate_left
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.encStep6, AesGcm8x192.vop, Rind.AArch64.ldVecs, Rind.AArch64.stVecs,
      Rind.AArch64.advance, VG.AArch64.addr, VArr.esize, Nat.reduceLeDiff, eq_self_iff_true, add_zero64,
      List.range_one, post_16, nw, nr]
    rfl
  all_goals
    apply h.step pre hK (by decide)
      (regs := [.v8, .v9, .v12, .v16, .v17, .v18, .v19, .v26, .v27, .v28]) (by decide)
    · a64_out
    · a64_out
    · a64_out
    · simp only [mem_setV, mem_write, mem_setMem, henc, Bool.false_eq_true, ↓reduceIte]
    · simp only [v_setV, v_write, v_setMem, reduceCtorEq, ↓reduceIte, henc, Bool.false_eq_true, ctrReg,
        Nat.reduceSub, List.getElem!_cons_succ, List.getElem!_cons_zero, BitVec.xor_assoc]
    · intro he
      first | exact absurd (henc.symm.trans he) (by decide) | simp only [v_setV, v_write, v_setMem,
        reduceCtorEq, ↓reduceIte, ctrReg, Nat.reduceSub, List.getElem!_cons_succ, List.getElem!_cons_zero,
        BitVec.xor_assoc]
    · simp only [v_setV, v_write, v_setMem, reduceCtorEq, ↓reduceIte]
    · simp only [v_setV, v_write, v_setMem, reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff, eq_self_iff_true,
        ite_true, accum, Prod.mk.injEq, BitVec.xor_zero, H0, H1, H2, H3, H4, H5, E0, E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11]
      refine ⟨?_, ?_, ?_⟩ <;>
      · simp only [karaTerms, rev64b_eq, polyMul_eq, vdword_zero, vdword_one, lo_xor, hi_xor, lo_swap, hi_swap,
          lo_append, hi_append, lo_setWidth, low_lane, high_lane, extract_lo, extract_hi, narrow_lo,
          karatsubaMid_eq]
        ac_rfl
    · intro _ i hi
      interval_cases i <;> simp only [tableReg, List.getElem!_cons_zero, List.getElem!_cons_succ, v_setV,
        v_write, v_setMem, reduceCtorEq, ↓reduceIte]
    · intro hk; omega
    · intro hk; omega

theorem step7_ok {T : Tail} {j : Nat} {s : S} (pre : TailPre T) (h : TailInv T j s) (hK : T.m - 1 - j = 7) :
    ∃ s' t, execBlock I (if T.enc then AesGcm8x192.encStep7 else AesGcm8x192.decStep7) s = some (s', t) ∧
      TailInv T (j + 1) s' := by
  have hm := pre.le
  have hl := h.lt
  obtain ⟨r2, r0, rt⟩ := h.regions pre
  have r0 := r0 (by omega)
  have nw : ∀ v, (s.vg.mem.write (s.vg.gpr .x2) 16 v).read (s.vg.gpr .x0) 16 = T.inp (j + 1) :=
    fun v => (h.next pre (by omega) v).1
  have nr := (h.next pre (by omega) 0).2
  have hh := h.high (by omega)
  have H0 := hh 0 (by decide)
  have H1 := hh 1 (by decide)
  have H2 := hh 2 (by decide)
  have H3 := hh 3 (by decide)
  have H4 := hh 4 (by decide)
  have H5 := hh 5 (by decide)
  simp only [tableReg, List.getElem!_cons_zero, List.getElem!_cons_succ, Nat.reduceAdd] at H0 H1 H2 H3 H4 H5
  obtain ⟨E0, E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11⟩ := tab_eq T.H
  have ct := h.ct
  have pd := h.pend
  cases henc : T.enc <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> apply ex2_of_eq
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.decStep7, AesGcm8x192.vop, Rind.AArch64.ldVecs, Rind.AArch64.stVecs,
      Rind.AArch64.advance, VG.AArch64.addr, VArr.esize, Nat.reduceLeDiff, eq_self_iff_true, add_zero64,
      List.range_one, post_16, nw, nr]
    rfl
  rotate_left
  · rw [execBlock_acc]
    a64_run [AesGcm8x192.encStep7, AesGcm8x192.vop, Rind.AArch64.ldVecs, Rind.AArch64.stVecs,
      Rind.AArch64.advance, VG.AArch64.addr, VArr.esize, Nat.reduceLeDiff, eq_self_iff_true, add_zero64,
      List.range_one, post_16, nw, nr]
    rfl
  all_goals
    apply h.step pre hK (by decide)
      (regs := [.v8, .v9, .v12, .v16, .v17, .v18, .v19, .v26, .v27, .v28]) (by decide)
    · a64_out
    · a64_out
    · a64_out
    · simp only [mem_setV, mem_write, mem_setMem, henc, Bool.false_eq_true, ↓reduceIte]
    · simp only [v_setV, v_write, v_setMem, reduceCtorEq, ↓reduceIte, henc, Bool.false_eq_true, ctrReg,
        Nat.reduceSub, List.getElem!_cons_succ, List.getElem!_cons_zero, BitVec.xor_assoc]
    · intro he
      first | exact absurd (henc.symm.trans he) (by decide) | simp only [v_setV, v_write, v_setMem,
        reduceCtorEq, ↓reduceIte, ctrReg, Nat.reduceSub, List.getElem!_cons_succ, List.getElem!_cons_zero,
        BitVec.xor_assoc]
    · simp only [v_setV, v_write, v_setMem, reduceCtorEq, ↓reduceIte]
    · simp only [v_setV, v_write, v_setMem, reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff, eq_self_iff_true,
        ite_true, accum, Prod.mk.injEq, BitVec.xor_zero, H0, H1, H2, H3, H4, H5, E0, E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11]
      refine ⟨?_, ?_, ?_⟩ <;>
      · simp only [karaTerms, rev64b_eq, polyMul_eq, vdword_zero, vdword_one, lo_xor, hi_xor, lo_swap, hi_swap,
          lo_append, hi_append, lo_setWidth, low_lane, high_lane, extract_lo, extract_hi, narrow_lo,
          karatsubaMid_eq]
        ac_rfl
    · intro _ i hi
      interval_cases i <;> simp only [tableReg, List.getElem!_cons_zero, List.getElem!_cons_succ, v_setV,
        v_write, v_setMem, reduceCtorEq, ↓reduceIte]
    · intro hk; omega
    · intro hk; omega

end rind.aarch64.gcm8x192

/-- info: 'rind.aarch64.gcm8x192.step1_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.gcm8x192.step1_ok

/-- info: 'rind.aarch64.gcm8x192.step2_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.gcm8x192.step2_ok

/-- info: 'rind.aarch64.gcm8x192.step3_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.gcm8x192.step3_ok

/-- info: 'rind.aarch64.gcm8x192.step4_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.gcm8x192.step4_ok

/-- info: 'rind.aarch64.gcm8x192.step5_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.gcm8x192.step5_ok

/-- info: 'rind.aarch64.gcm8x192.step6_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.gcm8x192.step6_ok

/-- info: 'rind.aarch64.gcm8x192.step7_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.aarch64.gcm8x192.step7_ok
