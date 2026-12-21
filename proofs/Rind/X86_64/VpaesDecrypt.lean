module
public import Rind.X86_64.VpaesCore
import Std.Tactic.BVDecide
@[expose] public section

/-!
# Single-block vpaes decryption

The inverse core rotates XMM5 instead of cycling an index in R11.
R11 holds the address used for the last permutation, offset by 352.
The first branch sees the flags from the addition forming that address.
-/

namespace Rind.X86_64.Vpaes
open VG Rind.X86_64.Ssse3
open VG.X86_64 hiding byte ofBytes
open rind.vale

def Core.inverse (c : Core) (i : Nat) :=
  decryptState (decKey c.alg c.key) (c.start.vg.xmm .xmm0) i

def Core.finalPtr (c : Core) :=
  shiftIndex (opposite (nr c.alg % 4)) + (c.start.vg.syms constsName + 656)

private structure DecPhase (c : Core) (i : Nat) (s : State) : Prop where
  keep : coreFrame s = coreFrame c.start
  ptr : s.vg.gpr .r9 = c.addr i
  base : s.vg.gpr .r10 = c.start.vg.syms constsName + 656
  idx : s.vg.gpr .r11 = c.finalPtr
  count : s.vg.gpr .rax = c.count i
  zero : s.vg.zf = some (decide (i = nr c.alg))
  mask : s.vg.xmm .xmm5 = row (11 + opposite (i % 4))

private structure DecInverted (c : Core) (i : Nat) (s : State) : Prop extends DecPhase c i s where
  a : s.vg.xmm .xmm2 = (indices (c.inverse (i - 1))).1
  b : s.vg.xmm .xmm3 = (indices (c.inverse (i - 1))).2
  key : s.vg.xmm .xmm0 = decKey c.alg c.key i

private theorem dec_entry {c : Core} {i : Nat} {s : State}
    (hc : c.Ready (decKey c.alg c.key)) (hp : DecPhase c i s) (hi : i ≤ nr c.alg)
    (hv : s.vg.xmm .xmm0 = c.inverse (i - 1)) :
    WP isa (.block decryptCoreEntry) s (DecInverted c i) := by
  obtain ⟨h9, h10, h11, _⟩ := core_xmm hp.keep
  have hk : s.vg.load128 (s.vg.gpr .r9) = some (decKey c.alg c.key i) := by
    rw [hp.ptr, core_load hp.keep, hc.keysAt i hi]
  unfold decryptCoreEntry x
  apply WP.of_runBlock
  simp only [run_vector]
  rw [run_key (v := decKey c.alg c.key i)]
  rotate_left
  · simpa only [XOp.exec, gpr_set, load_set] using hk
  simp only [run_vector, run_nil, XOp.exec, xmm_set, ite_true, reduceCtorEq, ite_false,
    move_eq, xor_eq, and_eq, andn_eq, h9, h10, h11, hc.hot.mask, hc.hot.inv, hc.hot.inva, hv, high_nibbles]
  refine ⟨_, rfl, ⟨⟨Eq.trans ?_ hp.keep, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩⟩
  · simp only [coreFrame, VG.X86_64.State.setXmm]
    congr 2
    funext r
    cases r <;> rfl
  all_goals simp only [gpr_set, zf_set, xmm_set, ite_true, reduceCtorEq, ite_false,
    hp.ptr, hp.base, hp.idx, hp.count, hp.zero, hp.mask]
  all_goals rfl

private theorem dec_row {c : Core} {s : State} {i : Nat} (hc : Constants c.start)
    (hp : DecPhase c i s) (d : Int) (k : Nat) (hk : k < 52)
    (hd : (656 : Addr) + BitVec.ofInt 64 d = BitVec.ofNat 64 (16 * k)) :
    ReadRow s (s.vg.ea (m .r10 d)) (row k) := by
  change ReadRow s (s.vg.gpr .r10 + BitVec.ofInt 64 d) _
  rw [hp.base, BitVec.add_assoc, hd, ReadRow, core_load hp.keep]
  exact hc _ hk

private theorem dec_middle {c : Core} {i : Nat} {s : State}
    (hc : c.Ready (decKey c.alg c.key)) (hp : DecInverted c i s) (hi : i < nr c.alg) (hpos : 0 < i) :
    WP isa (.block decryptCoreRound) s fun t =>
      DecPhase c (i + 1) t ∧ t.vg.xmm .xmm0 = c.inverse i := by
  obtain ⟨hcnt, hz⟩ := count_step (c := c) hi
  unfold decryptCoreRound x
  refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  apply WP.of_runBlock
  have hr := dec_row hc.constants hp.toDecPhase
  simp (disch := first
    | (simpa only [XOp.exec, ReadRow, ea_set, load_set] using hr (-32) 39 (by decide) rfl)
    | (simpa only [XOp.exec, ReadRow, ea_set, load_set] using hr (-16) 40 (by decide) rfl)
    | (simpa only [XOp.exec, ReadRow, ea_set, load_set] using hr 0 41 (by decide) rfl)
    | (simpa only [XOp.exec, ReadRow, ea_set, load_set] using hr 16 42 (by decide) rfl)
    | (simpa only [XOp.exec, ReadRow, ea_set, load_set] using hr 32 43 (by decide) rfl)
    | (simpa only [XOp.exec, ReadRow, ea_set, load_set] using hr 48 44 (by decide) rfl)
    | (simpa only [XOp.exec, ReadRow, ea_set, load_set] using hr 64 45 (by decide) rfl)
    | (simpa only [XOp.exec, ReadRow, ea_set, load_set] using hr 80 46 (by decide) rfl)) only
      [run_vector, run_row (v := row 39) (a := m .r10 (-32)), run_row (v := row 40) (a := m .r10 (-16)),
       run_row (v := row 41) (a := m .r10 0), run_row (v := row 42) (a := m .r10 16),
       run_row (v := row 43) (a := m .r10 32), run_row (v := row 44) (a := m .r10 48),
       run_row (v := row 45) (a := m .r10 64), run_row (v := row 46) (a := m .r10 80)]
  simp only [run_vector, run_inc16, run_dec1, run_nil, XOp.exec, xmm_set, gpr_set,
    VG.X86_64.State.setReg, arithFlags, VG.X86_64.State.setFlags, ite_true, reduceCtorEq, ite_false,
    xor_eq, hp.a, hp.b, hp.key, hp.mask, hp.ptr, hp.count, addr_next, hcnt]
  refine ⟨_, rfl, ⟨Eq.trans ?_ hp.keep, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [coreFrame, VG.X86_64.State.setXmm]
    congr 2 <;> funext r <;> cases r <;> rfl
  all_goals simp only [xmm_set, ite_true, reduceCtorEq, ite_false, hp.base, hp.idx, hz]
  · rw [show (i + 1) % 4 = (i % 4 + 1) % 4 by omega]
    exact inverse_mask (by omega)
  have he : c.inverse i = inverseMix (row (11 + opposite (i % 4)))
      (c.inverse (i - 1)) (decKey c.alg c.key i) := by
    cases i with
    | zero => omega
    | succ i => rfl
  have swap (a b c : Quad32) : a ^^^ b ^^^ c = a ^^^ (c ^^^ b) := by ac_rfl
  rw [he]
  simp only [inverseMix, substitute, selectRow, swap]

private theorem dec_last {c : Core} {s : State}
    (hc : c.Ready (decKey c.alg c.key)) (hp : DecInverted c (nr c.alg) s) :
    WP isa (.block [.movdqaLoad .xmm4 (m .r10 96), x .pshufb .xmm4 .xmm2,
      x .pxor .xmm4 .xmm0, .movdqaLoad .xmm0 (m .r10 112), .movdqaLoad .xmm2 (m .r11 (-352)),
      x .pshufb .xmm0 .xmm3, x .pxor .xmm0 .xmm4, x .pshufb .xmm0 .xmm2]) s
      fun t => coreFrame t = coreFrame c.start ∧
        t.vg.xmm .xmm0 = aesDecrypt c.alg c.key (c.start.vg.xmm .xmm0) := by
  have hf := dec_row hc.constants hp.toDecPhase 96 47 (by decide) rfl
  have hg := dec_row hc.constants hp.toDecPhase 112 48 (by decide) rfl
  have hm : ReadRow s (s.vg.ea (m .r11 (-352))) (row (19 + opposite (nr c.alg % 4))) := by
    change ReadRow s (s.vg.gpr .r11 + BitVec.ofInt 64 (-352)) _
    have hi := opposite_lt (nr c.alg % 4)
    rw [hp.idx, Core.finalPtr, BitVec.add_comm (shiftIndex _), BitVec.add_assoc,
      BitVec.add_comm (shiftIndex _), ← BitVec.add_assoc, BitVec.add_assoc _ 656, BitVec.add_assoc,
      ReadRow, core_load hp.keep]
    have e (j : Nat) (hj : j < 4) :
        (656 : Addr) + BitVec.ofInt 64 (-352) + shiftIndex j = BitVec.ofNat 64 (16 * (19 + j)) := by
      interval_cases j <;> decide
    rw [e _ hi]
    exact hc.constants _ (by omega)
  unfold x
  apply WP.of_runBlock
  rw [run_row hf, run_vector, run_vector, run_row (v := row 48)]
  rotate_left
  · exact hg
  rw [run_row (v := row (19 + opposite (nr c.alg % 4)))]
  rotate_left
  · exact hm
  simp only [run_vector, run_nil, XOp.exec, xmm_set, ite_true, reduceCtorEq, ite_false,
    xor_eq, hp.a, hp.b, hp.key]
  refine ⟨_, rfl, Eq.trans ?_ hp.keep, ?_⟩
  · simp only [coreFrame, VG.X86_64.State.setXmm]
    congr 2
    funext r
    cases r <;> rfl
  rw [← decrypt_result]
  simp only [xmm_set, ite_true, Core.inverse, permute, substitute, selectRow, BitVec.xor_assoc]

private theorem run_shift {s : State} {is : List Instr} :
    runBlock isa (.vg (.shift .shl .r11 4) :: is : List Instr) s =
      let a := s.vg.gpr .r11
      runBlock isa is { s with vg := (s.vg.setFlags (some (a.getLsbD 60)) none (some (a <<< 4 == 0))
        (some (a <<< 4).msb)).setReg .r11 (a <<< 4) } := by
  rw [runBlock]; rfl

private theorem run_xor48 {s : State} {is : List Instr} :
    runBlock isa (.vg (.alu .xor .r11 (.imm 48)) :: is : List Instr) s =
      let a := s.vg.gpr .r11 ^^^ 48
      runBlock isa is { s with vg := (arithFlags s.vg a false false).setReg .r11 a } := by
  rw [runBlock]; rfl

private theorem run_base {s : State} {is : List Instr} :
    runBlock isa (.leaSym .r10 ⟨constsName, 656⟩ :: is : List Instr) s =
      runBlock isa is { s with vg := s.vg.setReg .r10 (s.vg.syms constsName + 656) } := by
  rw [runBlock]; rfl

private theorem run_final_ptr {s : State} {is : List Instr} :
    runBlock isa (.vg (.alu .add .r11 (.reg .r10)) :: is : List Instr) s =
      let a := s.vg.gpr .r11
      let b := s.vg.gpr .r10
      runBlock isa is { s with vg := (arithFlags s.vg (a + b) (2 ^ 64 ≤ a.toNat + b.toNat)
        (addOverflow a b (a + b))).setReg .r11 (a + b) } := by
  rw [runBlock]; rfl

private theorem final_index (alg : Algorithm) :
    (((BitVec.ofNat 32 (nr alg - 1)).setWidth 64 <<< 4) ^^^ (48 : Addr)) &&&
      (48 : Addr) = shiftIndex (opposite (nr alg % 4)) := by
  cases alg <;> decide

/-- The inverse core uses the same return convention as encryption. The
last mask's adjusted address must not wrap to zero at the first branch. -/
theorem decrypt_core_spec (c : Core) (hc : c.Ready (decKey c.alg c.key)) (hnz : c.finalPtr ≠ 0) :
    WP isa decryptCore c.start fun t =>
      coreFrame t = coreFrame c.start ∧ t.vg.xmm .xmm0 = aesDecrypt c.alg c.key (c.start.vg.xmm .xmm0) := by
  have hn : 1 < nr c.alg := by cases c.alg <;> decide
  have hk : c.start.vg.load128 (c.start.vg.gpr .rdx) = some (decKey c.alg c.key 0) := by
    simpa [Core.addr] using hc.keysAt 0 (Nat.zero_le _)
  have init (s : State) (hs : DecPhase c 1 s) (hv : s.vg.xmm .xmm0 = c.inverse 0) :
      WP isa (.seq (.block decryptCoreEntry) (.ite (.vg .ne)
        (.loop (.seq (.block decryptCoreRound) (.block decryptCoreEntry)) (.vg .ne)) (.block [])))
        s (DecInverted c (nr c.alg)) := by
    apply WP.seq
    refine WP.mono (dec_entry hc hs (by omega) hv) ?_
    intro t ht
    refine WP.ite true ?_ ?_ (by simp)
    · change t.vg.zf.map (!·) = _
      rw [ht.zero, decide_eq_false (by omega)]; rfl
    · intro _
      refine core_loop (DecInverted c) ?_ (fun _ _ h => h.zero) ht hn (by decide)
      intro j u hj hr hu
      apply WP.seq
      exact WP.mono (dec_middle hc hu hr hj) fun _ h => dec_entry hc h.1 (by omega) h.2
  unfold decryptCore loadRounds x
  apply WP.seq
  refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, count_load (n := BitVec.ofNat 32 (nr c.alg - 1)) ?_, WP.block_nil ?_⟩
  · exact hc.rounds
  apply WP.seq
  refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, load_static (i := 37) ?_ (by decide) rfl, ?_⟩
  · exact hc.constants
  iterate 3 refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  apply WP.of_runBlock
  rw [run_key (v := decKey c.alg c.key 0)]
  rotate_left
  · exact hk
  simp only [run_shift, run_vector]
  rw [run_static (disp := 608) (i := 38) (by decide) rfl]
  rotate_left
  · exact hc.constants
  simp only [run_xor48, run_base, run_mask, run_vector]
  rw [run_static (disp := 224) (i := 14) (by decide) rfl]
  rotate_left
  · exact hc.constants
  simp only [run_vector, run_inc16, run_final_ptr, run_nil, XOp.exec, xmm_set, gpr_set, syms_set,
    VG.X86_64.State.setReg, arithFlags, VG.X86_64.State.setFlags, ite_true, reduceCtorEq, ite_false,
    xor_eq, move_eq, and_eq, andn_eq, hc.hot.mask, high_nibbles, lookup_eq, final_index]
  refine ⟨_, rfl, WP.seq ?_⟩
  refine WP.mono (init _ ?_ ?_) (fun _ h => dec_last hc h)
  · refine ⟨?_, rfl, rfl, ?_, ?_, ?_, rfl⟩
    · simp only [coreFrame, VG.X86_64.State.setXmm]
      congr 2 <;> funext r <;> cases r <;> rfl
    · rfl
    · change (BitVec.ofNat 32 (nr c.alg - 1)).setWidth 64 = c.count 1
      unfold Core.count
      cases c.alg <;> decide
    · have he : (c.finalPtr == 0) = decide (1 = nr c.alg) := by
        rw [decide_eq_false (by omega), beq_eq_false_iff_ne]; exact hnz
      exact congrArg some he
  · rfl

end Rind.X86_64.Vpaes
