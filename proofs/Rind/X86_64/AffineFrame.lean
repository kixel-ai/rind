module
public import Rind.X86_64.AffineMasks
@[expose] public section

/-! The six callee saves and the allocation above the local return word. -/

namespace rind.x86_64.affine
open VG VG.X86_64 Rind.X86_64.Affine rind.x86_64.asm
open rind.x86_64.mul4x

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

def pushes (s : S) (sp : Addr) :=
  (((((s.vg.mem.writeW (sp - 8#64) (s.vg.gpr .rbp)).writeW (sp - 16#64) (s.vg.gpr .rbx)).writeW
    (sp - 24#64) (s.vg.gpr .r12)).writeW (sp - 32#64) (s.vg.gpr .r13)).writeW
    (sp - 40#64) (s.vg.gpr .r14)).writeW (sp - 48#64) (s.vg.gpr .r15)

set_option hygiene false in
macro "push_run" : tactic => `(tactic|
  simp (disch := head_disch) only [start, List.take_succ_cons, List.take_zero, hrsp, hwr,
    execAcc_cons, execAcc_nil, store64_of, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.addrs, srcAddrs,
    VG.X86_64.exec, execAlu, readSrc, Option.map_some, Option.bind_some, sub_sub_ofNat, sub_sub_8, sub8_sub8,
    show (488 : BitVec 32).signExtend 64 = BitVec.ofNat 64 488 by decide,
    Nat.reduceAdd, gpr_setReg, mem_setReg, wr_setReg, gpr_setFlags, wr_setFlags, mem_setFlags,
    gpr_arithFlags, mem_arithFlags, wr_arithFlags, gpr_setWr, mem_setWr, wr_setWr,
    gpr_setMem, mem_setMem, wr_setMem, List.headD_cons, List.tail_cons, reduceCtorEq, ↓reduceIte,
    or_true, true_or, List.map_nil, List.map_cons, List.append_nil, List.nil_append, List.cons_append])

theorem push_ok (adx : Bool) (s : S) (sp : Addr) (rest : List Region)
    (hlo : s.lo.toNat + 544 ≤ sp.toNat) (hrsp : s.vg.gpr .rsp = sp)
    (hwr : s.vg.wr = ⟨sp,8⟩ :: rest) :
    ∃ t, (∃ tr, execBlock I ((start adx).take 7) s = some (t,tr)) ∧
      t.vg.gpr .rsp = sp - 536 ∧ t.vg.wr = ⟨sp - 536,544⟩ :: rest ∧
      t.vg.mem = pushes s sp ∧ (∀ r, r ≠ .rsp → t.vg.gpr r = s.vg.gpr r) ∧
      others t.vg = others s.vg ∧ t.lo = s.lo := by
  apply block_of_run
  · rw [execBlock_acc]
    push_run
    iterate 6 (rw [moveSp_down]; push_run; all_goals (try head_disch))
    rw [moveSp_down]
    · push_run
      rfl
    all_goals simp only [wr_setFlags,gpr_setFlags]; head_disch
  · simp only [gpr_setReg, gpr_setWr, gpr_setMem, gpr_setFlags, wr_setReg, wr_setWr, wr_setMem, wr_setFlags,
      mem_setReg, mem_setWr, mem_setMem, mem_setFlags, others_setReg, others_setWr, others_setMem,
      others_setFlags, reduceCtorEq, ↓reduceIte, hrsp]
    repeat' apply And.intro
    all_goals first
      | trivial
      | (simp only [List.cons.injEq, Region.mk.injEq, true_and, and_true]; constructor <;> first | rfl | bv_omega)
      | (intro r hr; simp only [hr, ↓reduceIte])

theorem pushes_keep (s : S) (sp : Addr) : Keeps s.vg.mem (pushes s sp) (sp - 48) 48 := by
  intro a h
  unfold pushes
  repeat' rw [keeps_write _ _ _ a (by bv_omega)]

def Saved (s : S) (sp : Addr) (m : Mem) :=
  ∀ a, (a - (sp - 48)).toNat < 48 → m a = pushes s sp a

theorem restore (s t : S) (sp : Addr) (rest : List Region)
    (hlo : 544 ≤ sp.toNat) (hrsp : t.vg.gpr .rsp = sp - 536)
    (hwr : t.vg.wr = ⟨sp - 536,544⟩ :: rest) (saved : Saved s sp t.vg.mem) :
    ∃ u, (∃ tr, execBlock I (finish.drop 67) t = some (u,tr)) ∧
      u.vg.gpr .rsp = sp ∧ u.vg.gpr .r15 = s.vg.gpr .r15 ∧ u.vg.gpr .r14 = s.vg.gpr .r14 ∧
      u.vg.gpr .r13 = s.vg.gpr .r13 ∧ u.vg.gpr .r12 = s.vg.gpr .r12 ∧ u.vg.gpr .rbp = s.vg.gpr .rbp ∧
      u.vg.gpr .rbx = s.vg.gpr .rbx ∧ u.vg.wr = ⟨sp,8⟩ :: rest ∧ u.vg.rd = t.vg.rd ∧
      u.vg.mxcsr = t.vg.mxcsr ∧ Keeps t.vg.mem u.vg.mem (sp - 536) 536 := by
  have rS : (⟨sp - 536,544⟩ : Region) ∈ t.vg.wr := by rw [hwr]; exact List.mem_cons_self
  have eq : sp - 536 + BitVec.ofNat 64 536 = sp := BitVec.sub_add_cancel _ _
  have dist : sp.toNat - (sp - 536).toNat = 536 := by bv_omega
  have rd (a : Addr) (h : (a - (sp - 48)).toNat ≤ 40) :
      t.vg.mem.readW a 64 = (pushes s sp).readW a 64 := by
    apply same_read
    intro i hi
    apply saved
    bv_omega
  apply block_of_run
  · rw [execBlock_acc]
    simp (disch := epi_disch) only [finish, List.drop_succ_cons, List.drop_zero, hrsp, eq,
      execAcc_cons, execAcc_nil, load64_of, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.addrs,
      srcAddrs, VG.X86_64.exec, readSrc, Option.map_some, Option.bind_some, State.ea, Rind.X86_64.Mul4x.m,
      ofInt_lit, Int.reduceNeg, Int.reduceMod, Int.reduceToNat, Int.reducePow, disp_neg,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, Nat.reducePow, ofNat_zero, add_zero',
      gpr_setReg, mem_setReg, rd_setReg, wr_setReg, reduceCtorEq, ↓reduceIte, List.map_nil, List.map_cons,
      List.append_nil, List.nil_append, List.cons_append]
    rw [moveSp_up _ _ 544 rest (by simp only [wr_setReg, gpr_setReg, reduceCtorEq, ↓reduceIte, hrsp, hwr])
      (by simp only [gpr_setReg, reduceCtorEq, ↓reduceIte, hrsp]; omega)
      (by simp only [gpr_setReg, reduceCtorEq, ↓reduceIte, hrsp]; omega)]
    rfl
  · simp (disch := (no_recover first | bv_omega | (unfold Apart; constructor <;> bv_omega))) only
      [gpr_setReg, reduceCtorEq, ↓reduceIte, hrsp, dist, rd, pushes, readW_writeW_self, readW_writeW_sep]
    repeat' apply And.intro
    all_goals first | trivial | (intro a h; exact lose_byte _ _ a _ _ h)

end rind.x86_64.affine
