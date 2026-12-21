module
public import RindIsa.X86_64.RsazMul
public import Rind.X86_64.RsazProd
@[expose] public section
open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz

set_option linter.unusedSimpArgs false

namespace rind.x86_64.rsaz_mul

/-- The state with writable regions `w`. -/
def setWr (g : VG.X86_64.State) (w : List Region) : VG.X86_64.State := { g with wr := w }

section
variable (g : VG.X86_64.State) (w : List Region)
@[simp] theorem gpr_setWr : (setWr g w).gpr = g.gpr := rfl
@[simp] theorem mem_setWr : (setWr g w).mem = g.mem := rfl
@[simp] theorem rd_setWr : (setWr g w).rd = g.rd := rfl
@[simp] theorem wr_setWr : (setWr g w).wr = w := rfl
@[simp] theorem xmm_setWr : (setWr g w).xmm = g.xmm := rfl
@[simp] theorem ymmHi_setWr : (setWr g w).ymmHi = g.ymmHi := rfl
@[simp] theorem zf_setWr : (setWr g w).zf = g.zf := rfl
end

/-- `moveSp` lowering the stack pointer, no lower than `lo`, within the head region. -/
theorem moveSp_dn (s : S) (v : Addr) (hb : (s.vg.wr.headD ⟨0, 0⟩).base = s.vg.gpr .rsp)
    (hne : s.vg.wr ≠ []) (h1 : s.lo.toNat ≤ v.toNat) (h2 : v.toNat ≤ (s.vg.gpr .rsp).toNat) :
    Rind.X86_64.moveSp s v = some { s with vg := (setWr (s.vg.setReg .rsp v)
      (⟨v, (s.vg.wr.headD ⟨0, 0⟩).len + ((s.vg.gpr .rsp).toNat - v.toNat)⟩ :: s.vg.wr.tail)) } := by
  obtain ⟨r, rs, hw⟩ : ∃ r rs, s.vg.wr = r :: rs := by
    cases h : s.vg.wr with
    | nil => exact absurd h hne
    | cons r rs => exact ⟨r, rs, rfl⟩
  rw [hw] at hb
  have hc : Rind.X86_64.claimed s.vg = some r.len := by
    simp only [Rind.X86_64.claimed, hw]; simp only [List.headD_cons] at hb; simp [hb]
  simp only [Rind.X86_64.moveSp, hc, Option.bind_some, hw, List.headD_cons, List.tail_cons]
  simp only [h1, h2, and_self, ↓reduceIte]
  rfl

/-- The state `vzeroall` leaves: every vector register zero. -/
def zeroAll (g : VG.X86_64.State) : VG.X86_64.State :=
  { g with xmm := fun _ => 0, ymmHi := fun _ => 0, zmmHi := fun _ => 0 }

theorem vzeroall_eq (s : S) : Rind.X86_64.exec .vzeroall s = some { s with vg := zeroAll s.vg } := rfl

section
variable (g : VG.X86_64.State)
@[simp] theorem gpr_zeroAll : (zeroAll g).gpr = g.gpr := rfl
@[simp] theorem mem_zeroAll : (zeroAll g).mem = g.mem := rfl
@[simp] theorem rd_zeroAll : (zeroAll g).rd = g.rd := rfl
@[simp] theorem wr_zeroAll : (zeroAll g).wr = g.wr := rfl
@[simp] theorem zf_zeroAll : (zeroAll g).zf = g.zf := rfl
@[simp] theorem xmm_zeroAll : (zeroAll g).xmm = fun _ => 0 := rfl
@[simp] theorem ymmHi_zeroAll : (zeroAll g).ymmHi = fun _ => 0 := rfl
end

theorem sx4095 : BitVec.signExtend 64 (4095 : BitVec 32) = 4095#64 := by decide
theorem sx320 : BitVec.signExtend 64 (320 : BitVec 32) = 320#64 := by decide
theorem sx64 : BitVec.signExtend 64 (64 : BitVec 32) = 64#64 := by decide
theorem sxm128 : BitVec.signExtend 64 (-128 : BitVec 32) = 18446744073709551488#64 := by decide

/-- Whether `p`'s 320 bytes cross a page: `((p & 4095) + 320) >> 12`, nonzero if so. -/
def pageOf (p : Addr) : Addr := ((p &&& 4095#64) + 320#64) >>> 12

theorem pageOf_eq (p : Addr) : ((p &&& 4095#64) + 320#64) >>> 12 = pageOf p := rfl

set_option hygiene false in
macro "pro_disch" : tactic => `(tactic| no_recover first
  | decide
  | (simp only [hrsp, hwr, gpr_setReg, mem_setReg, rd_setReg, wr_setReg, gpr_arithFlags, mem_arithFlags,
      rd_arithFlags, wr_arithFlags, gpr_setFlags, mem_setFlags, rd_setFlags, wr_setFlags, gpr_setWr, mem_setWr,
      rd_setWr, wr_setWr, gpr_setMem, mem_setMem, rd_setMem, wr_setMem, gpr_zeroAll, wr_zeroAll, rd_zeroAll, sx64,
      List.headD_cons, List.tail_cons, List.cons_ne_nil, ne_eq, not_false_eq_true, reduceCtorEq, ↓reduceIte]; done)
  | (try simp only [hrsp, hwr, gpr_setReg, mem_setReg, rd_setReg, wr_setReg, gpr_arithFlags, mem_arithFlags,
      rd_arithFlags, wr_arithFlags, gpr_setFlags, mem_setFlags, rd_setFlags, wr_setFlags, gpr_setWr, mem_setWr,
      rd_setWr, wr_setWr, gpr_setMem, mem_setMem, rd_setMem, wr_setMem, gpr_zeroAll, wr_zeroAll, rd_zeroAll, sx64,
      List.headD_cons, List.tail_cons, BitVec.sub_sub, BitVec.reduceAdd, reduceCtorEq, ↓reduceIte]) <;>
     first
      | (refine inR List.mem_cons_self ?_; simp only [BitVec.sub_sub, BitVec.reduceAdd]; bv_omega)
      | bv_omega)

/-- Keep the conditional move inside the destination register so the two
page cases share the execution proof, including the stack pushes. -/
theorem cmov_ne (s : S) (d r : Reg) :
    Rind.X86_64.exec (.cmov (.vg .ne) d r) s = s.vg.zf.map fun z =>
      { s with vg := s.vg.setReg d (if z then s.vg.gpr d else s.vg.gpr r) } := by
  have same : s.vg.setReg d (s.vg.gpr d) = s.vg := by
    have h : (fun a => if a = d then s.vg.gpr d else s.vg.gpr a) = s.vg.gpr := by
      funext a; split <;> simp_all
    unfold VG.X86_64.State.setReg
    rw [h]
  cases hz : s.vg.zf with
  | none => simp [Rind.X86_64.exec, Rind.X86_64.eval, VG.X86_64.eval, hz]
  | some z => cases z <;> simp [Rind.X86_64.exec, Rind.X86_64.eval, VG.X86_64.eval, hz, same]

set_option hygiene false in
macro "pro_run" : tactic => `(tactic| simp (config := { maxSteps := 4000000 }) (disch := pro_disch) only [hrsp, hwr,
      execAcc_cons, execAcc_nil, vzeroall_eq, gpr_zeroAll, mem_zeroAll, rd_zeroAll, wr_zeroAll, zf_zeroAll,
      Rind.X86_64.eval, VG.X86_64.eval, sx4095, sx320, sx64, pageOf_eq, ↓cmov_ne, beq_iff_eq, Bool.not_eq_true', Bool.not_true, Bool.not_false,
      beq_self_eq_true, beq_eq_false_iff_ne, ne_eq, not_false_eq_true, decide_false, decide_true, Option.map_some, Bool.false_eq_true, ite_true, ite_false, zf_setReg, zf_arithFlags, zf_setFlags, zf_setWr, zf_setMem, store64_of, load64_of, Rind.X86_64.exec, Rind.X86_64.addrs,
      VG.X86_64.addrs, srcAddrs, VG.X86_64.exec, execAlu, execShift, readSrc, Option.map_some, Option.bind_some,
      State.ea, Rind.X86_64.RsazMul.m, ofInt_lit, Int.reduceNeg, Int.reduceMod, Int.reduceToNat, Int.reducePow,
      ofNat_zero, add_zero', Nat.reduceAdd, Nat.reduceSub, Nat.reducePow, gpr_setReg, mem_setReg, rd_setReg,
      wr_setReg, gpr_arithFlags, mem_arithFlags, rd_arithFlags, wr_arithFlags, gpr_setFlags, mem_setFlags,
      rd_setFlags, wr_setFlags, gpr_setWr, mem_setWr, rd_setWr, wr_setWr, xmm_setWr, ymmHi_setWr, zf_setWr,
      gpr_setMem, mem_setMem, rd_setMem, wr_setMem, false_or, or_false, true_or, or_true, Nat.reduceLeDiff, and_self, BitVec.reduceOfNat,
      List.headD_cons, List.tail_cons, reduceCtorEq, ↓reduceIte, List.map_nil, List.map_cons, List.append_nil,
      List.nil_append, List.cons_append])

/-- The pushes of the callee-saved registers `g` below `sp0`. -/
def pushes (M : Mem) (sp0 : Addr) (g : Reg → BitVec 64) : Mem :=
  (((((M.writeW (sp0 - 8) (g .rbx)).writeW (sp0 - 8 - 8) (g .rbp)).writeW (sp0 - 8 - 8 - 8) (g .r12)).writeW
    (sp0 - 8 - 8 - 8 - 8) (g .r13)).writeW (sp0 - 8 - 8 - 8 - 8 - 8) (g .r14)).writeW
    (sp0 - 8 - 8 - 8 - 8 - 8 - 8) (g .r15)

/-- The prologue's trace: its pushes. -/
def proTrace (sp0 : Addr) : List Leak :=
  [.addr (sp0 - 8), .addr (sp0 - 8 - 8), .addr (sp0 - 8 - 8 - 8), .addr (sp0 - 8 - 8 - 8 - 8),
   .addr (sp0 - 8 - 8 - 8 - 8 - 8), .addr (sp0 - 8 - 8 - 8 - 8 - 8 - 8)]

/-- The prologue's result: the pushes below `sp0` and the stack 112 bytes down, `rbp` at `sp0`, the vector
registers clear, `a` and `b` swapped if `a` crosses a page, the pointers 128 bytes in, and `ZF` whether `m`
does not cross one. -/
structure Pro (s s' : S) (sp0 : Addr) (n : Nat) (rest : List Region) : Prop where
  rsp : s'.vg.gpr .rsp = sp0 - 112#64
  rbp : s'.vg.gpr .rbp = sp0
  rsi : s'.vg.gpr .rsi = (if pageOf (s.vg.gpr .rsi) = 0 then s.vg.gpr .rsi else s.vg.gpr .rdx) + 128#64
  r13 : s'.vg.gpr .r13 = if pageOf (s.vg.gpr .rsi) = 0 then s.vg.gpr .rdx else s.vg.gpr .rsi
  rcx : s'.vg.gpr .rcx = s.vg.gpr .rcx + 128#64
  rdi : s'.vg.gpr .rdi = s.vg.gpr .rdi + 128#64
  zf : s'.vg.zf = some (pageOf (s.vg.gpr .rcx) == 0)
  xmm : ∀ x, s'.vg.xmm x = 0
  ymmHi : ∀ x, s'.vg.ymmHi x = 0
  wr : s'.vg.wr = ⟨sp0 - 112#64, n + 112⟩ :: rest
  mem : s'.vg.mem = pushes s.vg.mem sp0 s.vg.gpr
  rd : s'.vg.rd = s.vg.rd
  lo : s'.lo = s.lo
  gpr : ∀ g, g ∉ [.rax, .rbp, .rsp, .rsi, .rdi, .rcx, .r13, .r15] → s'.vg.gpr g = s.vg.gpr g

set_option maxHeartbeats 4000000 in
theorem prologue_case (s : S) (sp0 : Addr) (n : Nat) (rest : List Region)
    (hrsp : s.vg.gpr .rsp = sp0) (hwr : s.vg.wr = ⟨sp0, n⟩ :: rest) (hlo : s.lo.toNat + 112 ≤ sp0.toNat)
    (hsp : 112 ≤ sp0.toNat) :
    ∃ s', execBlock I Rind.X86_64.RsazMul.prologue s = some (s', proTrace sp0) ∧ Pro s s' sp0 n rest := by
  apply ex_of_eq
  · rw [execBlock_acc]
    simp only [Rind.X86_64.RsazMul.prologue]
    pro_run
    iterate 7 (rw [moveSp_dn]; pro_run; all_goals try pro_disch)
    rfl
  · rfl
  · constructor
    all_goals simp only [gpr_setReg, mem_setReg, rd_setReg, wr_setReg, gpr_arithFlags, mem_arithFlags,
      rd_arithFlags, wr_arithFlags, gpr_setFlags, mem_setFlags, rd_setFlags, wr_setFlags, gpr_setWr, mem_setWr,
      rd_setWr, wr_setWr, gpr_setMem, mem_setMem, rd_setMem, wr_setMem, gpr_zeroAll, wr_zeroAll, rd_zeroAll,
      mem_zeroAll, zf_setReg, zf_arithFlags, zf_setFlags, zf_setWr, zf_setMem, zf_zeroAll, xmm_setReg,
      xmm_arithFlags, xmm_setFlags, xmm_setWr, xmm_setMem, xmm_zeroAll, ymmHi_setReg, ymmHi_setWr, ymmHi_zeroAll,
      ymmHi_arithFlags, ymmHi_setFlags, ymmHi_setMem, reduceCtorEq, ↓reduceIte, beq_iff_eq, hrsp, pageOf_eq, sx4095, sx320,
      sx64, sxm128]
    all_goals first
      | rfl
      | (intro; trivial)
      | bv_omega
      | (simp only [List.cons.injEq, Region.mk.injEq, and_true]; constructor <;> bv_omega)
      | (intro g hg
         simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
         obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hg
         simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte])

end rind.x86_64.rsaz_mul
