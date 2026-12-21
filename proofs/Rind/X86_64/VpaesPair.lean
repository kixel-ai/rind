module
public import Rind.X86_64.VpaesCore
@[expose] public section

/-!
# Two vpaes encryptions in parallel

The pair core shares the key loads and rotating permutation masks.
It reloads the other tables to free the registers the second lane
needs. Both CTR counters survive in XMM14 and XMM15.
-/

namespace Rind.X86_64.Vpaes
open VG Rind.X86_64.Ssse3
open VG.X86_64 hiding byte ofBytes
open rind.vale

def Core.second (c : Core) (i : Nat) :=
  encryptState (encKey c.alg c.key) (c.start.vg.xmm .xmm6) i

structure Core.PairReady (c : Core) : Prop extends c.Schedule (encKey c.alg c.key) where
  mask : c.start.vg.xmm .xmm9 = row 2
  inv : c.start.vg.xmm .xmm10 = row 0

private structure PairInverted (c : Core) (i : Nat) (s : State) : Prop extends Phase c i s true where
  a : s.vg.xmm .xmm2 = (indices (c.value (i - 1))).1
  b : s.vg.xmm .xmm3 = (indices (c.value (i - 1))).2
  c' : s.vg.xmm .xmm8 = (indices (c.second (i - 1))).1
  d : s.vg.xmm .xmm11 = (indices (c.second (i - 1))).2
  key : s.vg.xmm .xmm5 = encKey c.alg c.key i

private theorem tables {s : State} {c : Core} {i : Nat} (hc : c.PairReady)
    (hp : Phase c i s true) : Constants s := by
  have he : s.vg.syms = c.start.vg.syms := congrArg (fun t => t.vg.syms) hp.keep
  intro j hj
  rw [ReadRow, he, core_load hp.keep]
  exact hc.constants j hj

private theorem pair_entry {c : Core} {i : Nat} {s : State}
    (hc : c.PairReady) (hp : Phase c i s true) (hi : i ≤ nr c.alg)
    (hv : s.vg.xmm .xmm0 = c.value (i - 1)) (hw : s.vg.xmm .xmm6 = c.second (i - 1)) :
    WP isa (.block encryptCore2xEntry) s (PairInverted c i) := by
  have h9 : s.vg.xmm .xmm9 = row 2 :=
    Eq.trans (congrArg (fun t => t.vg.xmm .xmm9) hp.keep) hc.mask
  have h10 : s.vg.xmm .xmm10 = row 0 :=
    Eq.trans (congrArg (fun t => t.vg.xmm .xmm10) hp.keep) hc.inv
  have hk : s.vg.load128 (s.vg.gpr .r9) = some (encKey c.alg c.key i) := by
    rw [hp.ptr, core_load hp.keep, hc.keysAt i hi]
  unfold encryptCore2xEntry x
  apply WP.of_runBlock
  rw [run_vector, run_vector, run_static (disp := 16) (i := 1) (by decide) rfl]
  rotate_left
  · simpa only [Constants, ReadRow, XOp.exec, syms_set, load_set] using tables hc hp
  simp only [run_vector]
  rw [run_key (v := encKey c.alg c.key i)]
  rotate_left
  · simpa only [XOp.exec, gpr_set, load_set] using hk
  simp only [run_vector, run_nil, XOp.exec, xmm_set, ite_true, reduceCtorEq, ite_false,
    move_eq, xor_eq, and_eq, andn_eq, h9, h10, hv, hw, high_nibbles]
  refine ⟨_, rfl, ⟨⟨Eq.trans ?_ hp.keep, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp only [coreFrame, VG.X86_64.State.setXmm]
    congr 2
    funext r
    cases r <;> rfl
  all_goals simp only [gpr_set, zf_set, xmm_set, ite_true, reduceCtorEq, ite_false,
    hp.ptr, hp.base, hp.idx, hp.count, hp.zero]
  all_goals rfl

private theorem pair_middle {c : Core} {i : Nat} {s : State}
    (hc : c.PairReady) (hp : PairInverted c i s) (hi : i < nr c.alg) (hpos : 0 < i) :
    WP isa (.block encryptCore2xRound) s fun t =>
      Phase c (i + 1) t true ∧ t.vg.xmm .xmm0 = c.value i ∧ t.vg.xmm .xmm6 = c.second i := by
  have hf := indexed_row hc.constants hp.toPhase (-64) 11 (by decide) rfl
  have hg := indexed_row hc.constants hp.toPhase 0 15 (by decide) rfl
  have hs := tables hc hp.toPhase
  obtain ⟨hcnt, hz⟩ := count_step (c := c) hi
  have step (v : Quad32) : encryptState (encKey c.alg c.key) v i =
      forwardMix (row (11 + i % 4)) (row (15 + i % 4))
        (encryptState (encKey c.alg c.key) v (i - 1)) (encKey c.alg c.key i) := by
    cases i with
    | zero => omega
    | succ i => rfl
  unfold encryptCore2xRound x
  refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  apply WP.of_runBlock
  simp (disch := first
    | (simpa only [Constants, ReadRow, XOp.exec, syms_set, load_set] using hs)
    | (simpa only [ReadRow, XOp.exec, ea_set, load_set] using hf)
    | (simpa only [ReadRow, XOp.exec, ea_set, load_set] using hg)) only
    [run_vector, run_static (disp := 80) (i := 5) (by decide) rfl,
     run_static (disp := 96) (i := 6) (by decide) rfl,
     run_static (disp := 112) (i := 7) (by decide) rfl,
     run_static (disp := 128) (i := 8) (by decide) rfl,
     run_row (v := row (11 + i % 4)) (a := indexed .r11 .r10 (-64)),
     run_row (v := row (15 + i % 4)) (a := indexed .r11 .r10 0)]
  simp only [run_vector, run_inc16, run_mask, run_dec1, run_nil, XOp.exec, xmm_set, gpr_set,
    VG.X86_64.State.setReg, arithFlags, VG.X86_64.State.setFlags, ite_true, reduceCtorEq, ite_false,
    move_eq, xor_eq, hp.a, hp.b, hp.c', hp.d, hp.key, hp.ptr, hp.idx, hp.count, shift_next, addr_next, hcnt]
  refine ⟨_, rfl, ⟨Eq.trans ?_ hp.keep, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [coreFrame, VG.X86_64.State.setXmm]
    congr 2 <;> funext r <;> cases r <;> rfl
  all_goals simp only [xmm_set, gpr_set, zf_set, ite_true, reduceCtorEq, ite_false, hp.base, hz,
    Core.value, Core.second, step, forwardMix, substitute, selectRow, BitVec.xor_assoc]

private theorem pair_loop {c : Core} {s : State}
    (hc : c.PairReady) (hs : Phase c 1 s true) (hv : s.vg.xmm .xmm0 = c.value 0)
    (hw : s.vg.xmm .xmm6 = c.second 0) :
    WP isa (.seq (.block encryptCore2xEntry) (.ite (.vg .ne)
      (.loop (.seq (.block encryptCore2xRound) (.block encryptCore2xEntry)) (.vg .ne)) (.block [])))
      s (PairInverted c (nr c.alg)) := by
  have hn : 1 < nr c.alg := by cases c.alg <;> decide
  apply WP.seq
  refine WP.mono (pair_entry hc hs (by omega) hv hw) ?_
  intro t ht
  refine WP.ite true ?_ ?_ (by simp)
  · change t.vg.zf.map (!·) = _
    rw [ht.zero, decide_eq_false (by omega)]; rfl
  · intro _
    refine core_loop (PairInverted c) ?_ (fun _ _ h => h.zero) ht hn (by decide)
    intro j u hj hr hu
    apply WP.seq
    exact WP.mono (pair_middle hc hu hr hj) fun _ h => pair_entry hc h.1 (by omega) h.2.1 h.2.2

/-- The two-block encryption core used by CTR. The two inputs are arbitrary. -/
theorem encrypt_core_2x_spec (c : Core) (hc : c.PairReady) :
    WP isa encryptCore2x c.start fun t =>
      coreFrame t true = coreFrame c.start true ∧
      t.vg.xmm .xmm0 = aesEncrypt c.alg c.key (c.start.vg.xmm .xmm0) ∧
      t.vg.xmm .xmm6 = aesEncrypt c.alg c.key (c.start.vg.xmm .xmm6) := by
  have hk : c.start.vg.load128 (c.start.vg.gpr .rdx) = some (encKey c.alg c.key 0) := by
    simpa [Core.addr] using hc.keysAt 0 (Nat.zero_le _)
  have hz : (c.start.vg.gpr .rdx + 16 == 0) = decide (1 = nr c.alg) := by
    have hn : 1 ≠ nr c.alg := by cases c.alg <;> decide
    rw [decide_eq_false hn, beq_eq_false_iff_ne]
    exact hc.first
  unfold encryptCore2x loadRounds x
  apply WP.seq
  iterate 2 refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, count_load (n := BitVec.ofNat 32 (nr c.alg - 1)) ?_, WP.block_nil ?_⟩
  · exact hc.rounds
  apply WP.seq
  apply WP.of_runBlock
  simp only [run_vector]
  rw [run_static (disp := 48) (i := 3) (by decide) rfl]
  rotate_left
  · simp only [Constants, ReadRow, XOp.exec, syms_set, load_set]
    exact hc.constants
  simp only [run_vector]
  rw [run_key (v := encKey c.alg c.key 0)]
  rotate_left
  · simp only [XOp.exec, gpr_set, load_set]
    exact hk
  simp only [run_vector]
  rw [run_static (disp := 64) (i := 4) (by decide) rfl]
  rotate_left
  · simp only [Constants, ReadRow, XOp.exec, syms_set, load_set]
    exact hc.constants
  have base (s : State) :
      runBlock isa ([.leaSym .r10 ⟨constsName, 240⟩] : List Instr) s =
        some { s with vg := s.vg.setReg .r10 (s.vg.syms constsName + 240) } := rfl
  simp only [run_vector, run_inc16, base, XOp.exec, xmm_set, gpr_set, syms_set,
    VG.X86_64.State.setReg, arithFlags, VG.X86_64.State.setFlags, ite_true, reduceCtorEq, ite_false,
    move_eq, xor_eq, and_eq, andn_eq, hc.mask, high_nibbles, lookup_eq]
  refine ⟨_, rfl, WP.seq ?_⟩
  refine WP.mono (pair_loop hc ?_ ?_ ?_) ?_
  · refine ⟨?_, rfl, rfl, rfl, ?_, ?_⟩
    · simp only [coreFrame, VG.X86_64.State.setXmm]
      congr 2 <;> funext r <;> cases r <;> rfl
    · change (BitVec.ofNat 32 (nr c.alg - 1)).setWidth 64 = c.count 1
      unfold Core.count
      cases c.alg <;> decide
    · exact congrArg some hz
  · change lookup (row 4) (c.start.vg.xmm .xmm0 >>> 4) ^^^
      (lookup (row 3) (c.start.vg.xmm .xmm0) ^^^ encKey c.alg c.key 0) = _
    rw [← BitVec.xor_assoc, transform_encode]; rfl
  · change lookup (row 4) (c.start.vg.xmm .xmm6 >>> 4) ^^^
      (lookup (row 3) (c.start.vg.xmm .xmm6) ^^^ encKey c.alg c.key 0) = _
    rw [← BitVec.xor_assoc, transform_encode]; rfl
  intro t hp
  have hf := final_row hc.constants hp.toPhase (-96) 9 (by decide) rfl
  have hg := final_row hc.constants hp.toPhase (-80) 10 (by decide) rfl
  have hm := indexed_row hc.constants hp.toPhase 64 19 (by decide) rfl
  apply WP.of_runBlock
  rw [run_row hf, run_row (v := row 10)]
  rotate_left
  · exact hg
  simp only [run_vector]
  rw [run_row (v := row (19 + nr c.alg % 4))]
  rotate_left
  · simpa only [ReadRow, XOp.exec, ea_set, load_set] using hm
  simp only [run_vector, run_nil, XOp.exec, xmm_set, ite_true, reduceCtorEq, ite_false,
    move_eq, xor_eq, hp.a, hp.b, hp.c', hp.d, hp.key]
  refine ⟨_, rfl, Eq.trans ?_ hp.keep, ?_, ?_⟩
  · simp only [coreFrame, VG.X86_64.State.setXmm]
    congr 2
    funext r
    cases r <;> rfl
  all_goals
    rw [← encrypt_result]
    simp only [xmm_set, reduceCtorEq, ite_true, ite_false, Core.value, Core.second, permute, substitute,
      selectRow, BitVec.xor_assoc]

end Rind.X86_64.Vpaes
