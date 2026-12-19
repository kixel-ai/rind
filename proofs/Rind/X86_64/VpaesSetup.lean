module
public import Rind.X86_64.VpaesStart
@[expose] public section

/-!
# The vpaes schedule core

The final expansion enters the output basis for encryption and the
inverse basis for decryption. Key i in the result is the ith vector
the corresponding cipher core will load.
-/

namespace Rind.X86_64.Vpaes
open VG Rind.X86_64.Ssse3
open VG.X86_64 hiding byte ofBytes
open rind.vale

variable {w : Writer} {a : Algorithm} {s : State}

private structure Final (w : Writer) (a : Algorithm) (s : State) : Prop where
  layout : w.Layout
  keep : saved s = saved w.start
  stack : w.stack.At s
  mem : Written w a (nr a) s.vg.mem
  hot : Hot s
  ptr : s.vg.gpr .rdx + (-16#64) = w.addr a (nr a)
  basis : ∃ i, i+1 < 52 ∧ s.vg.gpr .r11 = s.vg.syms constsName + shiftIndex i ∧
    transform i (s.vg.xmm .xmm0 ^^^ row 24) = w.value a (nr a)

private theorem final_basis (h : Last w a s) :
    WP isa (.seq (.block [.leaSym .r11 ⟨constsName, 432⟩, .vg (.alu .test .rcx (.reg .rcx))])
      (.ite (.vg .ne) (.block []) (.block [.movdqaLoad .xmm1 (indexed .r8 .r10 0),
        x .pshufb .xmm0 .xmm1, .leaSym .r11 ⟨constsName, 400⟩,
        .vg (.alu .add .rdx (.imm 32))]))) s (Final w a) := by
  obtain ⟨u, v⟩ := h
  have hn : 0 < nr a := by cases a <;> decide
  have e : nr a - 1 + 1 = nr a := by omega
  have hm := u.written
  rw [e] at hm
  have hp := w.advance_addr (show nr a - 1 < nr a by omega)
  rw [e, ← u.ptr] at hp
  apply WP.seq
  iterate 2 refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  refine WP.block_nil (WP.ite w.dec ?_ ?_ ?_)
  · change (some (s.vg.gpr .rcx &&& s.vg.gpr .rcx == 0)).map (!·) = _
    rw [u.dir]
    cases w.dec <;> rfl
  · intro hd
    rw [hd, advance, ite_eq_left rfl, BitVec.sub_eq_add_neg] at hp
    refine WP.block_nil ⟨u.layout, u.keep, ⟨u.stack.sp, u.stack.wr⟩, hm,
      ⟨u.hot.mask, u.hot.inv, u.hot.inva, u.hot.sbhi, u.hot.sblo⟩, hp, 27, by decide, rfl, ?_⟩
    change transform 27 (s.vg.xmm .xmm0 ^^^ row 24) = _
    simp only [v, Writer.value, Writer.keys, Writer.index,
      hd, ite_true, Nat.sub_self, decKey, Nat.sub_zero]
    exact transform_inverse _
  · intro hd
    rw [hd, advance, ite_eq_right (by decide)] at hp
    have idx := u.idx
    rw [e] at idx
    refine WP.block_cons_iff.mpr ⟨_, load (shift_mask _ _ (w.mask_lt a (nr a)) ?_ idx u.base), ?_⟩
    · exact u.tables.constants
    iterate 3 refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
    refine WP.block_nil ⟨u.layout, u.keep, ⟨u.stack.sp, u.stack.wr⟩, hm,
      ⟨u.hot.mask, u.hot.inv, u.hot.inva, u.hot.sbhi, u.hot.sblo⟩, ?_, 25, by decide, rfl, ?_⟩
    · change s.vg.gpr .rdx + 32#64 + (-16#64) = _
      rw [BitVec.add_assoc]
      exact hp
    · change transform 25 (permute (w.mask a (nr a)) (s.vg.xmm .xmm0) ^^^ row 24) = _
      simp only [v, Writer.mask, Writer.value, Writer.keys, Writer.index,
        hd, Bool.false_eq_true, ite_false, encKey, ite_eq_right (Nat.ne_of_gt hn), ite_true]
      rfl

structure Writer.Result (w : Writer) (a : Algorithm) (s : State) : Prop where
  keep : saved s = saved w.start
  stack : w.stack.At s
  frame : Frame w.changes w.start.vg.mem s.vg.mem
  keys : ∀ i ≤ nr a, s.vg.mem.readW (w.out + shiftIndex i) 128 = w.keys a i

private theorem clear (rs : List XReg) (h : w.Result a s) :
    WP isa (.block (rs.map fun r => x .pxor r r)) s (w.Result a) := by
  induction rs generalizing s with
  | nil => exact WP.block_nil h
  | cons r rs ih =>
    refine WP.block_cons_iff.mpr ⟨_, rfl, ih ?_⟩
    exact ⟨h.keep, ⟨h.stack.sp, h.stack.wr⟩, h.frame, h.keys⟩

private theorem schedule_last (h : Last w a s) :
    WP isa scheduleLast s (w.Result a) := by
  unfold scheduleLast
  refine bind_seq (final_basis h) ?_
  rintro t ⟨l, keep, sp, mem, hot, ptr, i, hi, base, val⟩
  have ht := l.tables.frame (t := t) (rd_saved keep) (syms_saved keep) mem.frame l.apart
  have hd : Apart (t.vg.syms constsName) w.stack.slot := by
    rw [syms_saved keep]; exact l.apart _ List.mem_cons_self
  apply WP.seq
  refine WP.block_cons_iff.mpr ⟨_, rfl, ?_⟩
  refine WP.block_cons_iff.mpr ⟨_, load_static (i := 24) ?_ (by decide) rfl, WP.block_nil (WP.seq ?_)⟩
  · exact ht.constants
  refine WP.mono (transform_call (p := w.stack) ?_ ?_ ?_ i hi base) ?_
  · exact ⟨⟨sp.sp, sp.wr⟩, show t.lo.toNat + 8 ≤ _ by rw [lo_saved keep]; exact l.stack.room⟩
  · exact ht.push hd
  · exact ⟨hot.mask, hot.inv, hot.inva, hot.sbhi, hot.sblo⟩
  rintro u ⟨ku, su, mu, reg, _, vu, _⟩
  have hm := (mem.scratch l (by omega) mu).put le_rfl
  refine WP.block_cons_iff.mpr ⟨_, store_u (b := w.addr a (nr a)) (v := w.value a (nr a))
    (l.write w.stack rfl su le_rfl) ?_ (vu.trans val), ?_⟩
  · change u.vg.gpr .rdx + 0#64 = _
    rw [reg, BitVec.add_zero]
    exact ptr
  refine clear [.xmm0, .xmm1, .xmm2, .xmm3, .xmm4, .xmm5, .xmm6, .xmm7] ⟨ku.trans keep, ⟨su.sp, su.wr⟩, hm.frame, ?_⟩
  intro j hj
  have he := hm.keys (w.index a j) (Nat.lt_succ_of_le (w.index_le hj))
  have ej : w.index a (w.index a j) = j := by unfold Writer.index; split <;> omega
  simp only [Writer.addr, Writer.value, ej] at he
  exact he

/-- Every size, both directions, including the pushes, returns and all key stores. -/
theorem schedule_core_spec (h : w.Start a) :
    WP isa scheduleCore w.start (w.Result a) := bind_seq (expand_schedule h) fun _ => schedule_last

end Rind.X86_64.Vpaes
