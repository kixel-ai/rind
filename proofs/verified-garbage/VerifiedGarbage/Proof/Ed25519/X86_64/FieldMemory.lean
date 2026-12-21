module

public import VerifiedGarbage.Impl.Ed25519.X86_64.Field
public import VerifiedGarbage.Proof.X25519.X86_64.Ops
import VerifiedGarbage.Proof.Framework.X86_64.RegUpd
import VerifiedGarbage.Proof.Framework.X86_64.Exec
import VerifiedGarbage.Proof.Framework.PlainSimp

/-! Field constants and copies, with the surrounding memory preserved. -/

@[expose] public section

namespace VG.Proof.Ed25519.X86_64

open VG VG.X86_64 VG.Impl.Ed25519.X86_64
open VG.Impl.X25519.X86_64 (loads store4)
open VG.Proof.X25519.X86_64 (Scr Outside Op clob F Keeps val4 fe ea_sc readSrc_sc store4_ok fe_st4 st4_outside)

theorem limbs_nat (x : Nat) (hx : x < 2 ^ 256) :
    val4 (BitVec.ofNat 64 x) (BitVec.ofNat 64 (x / 2 ^ 64))
      (BitVec.ofNat 64 (x / 2 ^ 128)) (BitVec.ofNat 64 (x / 2 ^ 192)) = x := by
  simp only [val4, BitVec.toNat_ofNat]
  omega_using [hx]

private theorem constWord_run (s : State) (r : Reg) (v : BitVec 64) (is : List Instr) :
    ∃ a : State, a.gpr = s.gpr ∧ a.mem = s.mem ∧ a.rd = s.rd ∧ a.wr = s.wr ∧
      runBlock isa (constWord r v :: is) s = runBlock isa is (a.setReg r v) := by
  unfold constWord
  split
  · rename_i h
    refine ⟨arithFlags s (0#32) false false, rfl, rfl, rfl, rfl, ?_⟩
    simp only [runBlock_cons, exec, RegUpd.execAlu32_xor_self, runStep_some, h]
    rfl
  · exact ⟨s, rfl, rfl, rfl, rfl, by simp only [runBlock_cons, exec, runStep_some]⟩

theorem constWords_ok (s : State) (v : Spec.X25519.Fe) :
    WP isa (.block (constWords v)) s fun t =>
      val4 (t.gpr .r8) (t.gpr .r9) (t.gpr .r10) (t.gpr .r11) = v.val ∧
      Keeps [.r8, .r9, .r10, .r11] s t := by
  apply WP.of_runBlock
  obtain ⟨a, ga, ma, ra, wa, ea⟩ := constWord_run s .r8 (BitVec.ofNat 64 v.val) _
  rw [constWords, ea]
  obtain ⟨b, gb, mb, rb, wb, eb⟩ := constWord_run _ .r9 (BitVec.ofNat 64 (v.val / 2 ^ 64)) _
  rw [eb]
  obtain ⟨c, gc, mc, rc, wc, ec⟩ := constWord_run _ .r10 (BitVec.ofNat 64 (v.val / 2 ^ 128)) _
  rw [ec]
  obtain ⟨d, gd, md, rd, wd, ed⟩ := constWord_run _ .r11 (BitVec.ofNat 64 (v.val / 2 ^ 192)) _
  rw [ed, runBlock_nil]
  refine ⟨_, rfl, ?_, fun r hr => ?_, (md.trans mc).trans (mb.trans ma), (rd.trans rc).trans (rb.trans ra),
    (wd.trans wc).trans (wb.trans wa)⟩
  · simp only [RegUpd.gpr_setReg, gd, gc, gb, ite_true, ite_false, reduceCtorEq]
    exact limbs_nat _ (by have := v.isLt; simp only [Spec.X25519.P] at this; omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [RegUpd.gpr_setReg, gd, gc, gb, ga, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, ite_false]

theorem constField_op {s : State} {base : Addr} (hs : Scr s base) (o : Slot) (v : Spec.X25519.Fe) :
    WP isa (.block (constField o v)) s fun t =>
      Op base (offset o) s t ∧ F t.mem base (offset o) = v ∧ fe t.mem base (offset o) = v.val := by
  rw [constField, WP.block_append_iff]
  refine WP.mono (constWords_ok s v) fun t ⟨hv, hk⟩ => ?_
  refine WP.mono (store4_ok (hs.of_keeps hk (by decide)) (o := offset o)
    (by simp only [offset]; omega_using [])) fun u ⟨hm, hg, hrd, hwr⟩ => ?_
  have op : Op base (offset o) s u :=
    ⟨fun r hr => (hg r).trans ((hk.mono (by decide)).1 r hr), hrd.trans hk.2.2.1,
      hwr.trans hk.2.2.2, by rw [hm, hk.2.1]; exact st4_outside _ _ (by simp only [offset]; omega_using []) _ _ _ _⟩
  refine ⟨op, ?_, by rw [hm, fe_st4 _ _ (by simp only [offset]; omega_using []), hv]⟩
  rw [F, hm, fe_st4 _ _ (by simp only [offset]; omega_using []), hv, Proof.X25519.toFe_self]

theorem loadsField_ok {s : State} {base : Addr} (hs : Scr s base) (a : Slot) :
    WP isa (.block (loads (offset a) .r8 .r9 .r10 .r11)) s fun t =>
      val4 (t.gpr .r8) (t.gpr .r9) (t.gpr .r10) (t.gpr .r11) = fe s.mem base (offset a) ∧
      Keeps [.r8, .r9, .r10, .r11] s t := by
  have hr (d : Nat) (hd : d + 8 ≤ 4096) : InRegions (s.rd ++ s.wr) (Proof.X25519.X86_64.off base d) 8 :=
    ⟨_, List.mem_append_right _ hs.wr, Proof.X25519.X86_64.contains_sc hd⟩
  apply WP.of_runBlock
  simp only [loads, runBlock_cons, runStep_some, runBlock_nil, exec, readSrc, State.load64,
    ea_sc, RegUpd.gpr_setReg, RegUpd.mem_setReg, RegUpd.rd_setReg, RegUpd.wr_setReg,
    hs.rdi, hr (offset a) (by simp only [offset]; omega_using []),
    hr (offset a + 8) (by simp only [offset]; omega_using []),
    hr (offset a + 16) (by simp only [offset]; omega_using []),
    hr (offset a + 24) (by simp only [offset]; omega_using []),
    ite_true, ite_false, reduceCtorEq, Option.map_some, Option.some.injEq, exists_eq_left']
  refine ⟨trivial, fun r h => ?_, rfl, rfl, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  simp only [RegUpd.gpr_setReg, h.1, h.2.1, h.2.2.1, h.2.2.2, ite_false]

theorem copyField_op {s : State} {base : Addr} (hs : Scr s base) (o a : Slot) :
    WP isa (.block (copyField o a)) s fun t =>
      Op base (offset o) s t ∧ F t.mem base (offset o) = F s.mem base (offset a) := by
  rw [copyField, WP.block_append_iff]
  refine WP.mono (loadsField_ok hs a) fun t ⟨hv, hk⟩ => ?_
  refine WP.mono (store4_ok (hs.of_keeps hk (by decide)) (o := offset o)
    (by simp only [offset]; omega_using [])) fun u ⟨hm, hg, hrd, hwr⟩ => ?_
  have op : Op base (offset o) s u :=
    ⟨fun r hr => (hg r).trans ((hk.mono (by decide)).1 r hr), hrd.trans hk.2.2.1,
      hwr.trans hk.2.2.2, by rw [hm, hk.2.1]; exact st4_outside _ _ (by simp only [offset]; omega_using []) _ _ _ _⟩
  refine ⟨op, ?_⟩
  rw [F, hm, fe_st4 _ _ (by simp only [offset]; omega_using []), hv]

theorem Outside_F {base : Addr} {o n : Nat} {m m' : Mem}
    (h : Outside base o n m m') {d : Nat} (hd : d + 32 < 2 ^ 64)
    (hsep : d + 32 ≤ o ∨ o + n ≤ d) : F m' base d = F m base d := by
  unfold F
  rw [h.fe hsep hd]

end VG.Proof.Ed25519.X86_64
