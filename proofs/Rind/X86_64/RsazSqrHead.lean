module
public import Rind.X86_64.RsazSqrAsm
public import Rind.X86_64.RsazMulEpilogue
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz
open rind.x86_64.rsaz_mul

set_option linter.unusedSimpArgs false

namespace rind.x86_64.rsaz_sqr

theorem sign832 : BitVec.signExtend 64 (832 : BitVec 32) = 832#64 := by decide

/-- Six saves and the 832-byte scratch area, before either alignment.
Only ymm9 must be zero for the optional copy. -/
structure Saved (s s' : S) (sp0 : Addr) (n : Nat) (rest : List Region) : Prop where
  rsp : s'.vg.gpr .rsp = sp0 - 880#64
  rbp : s'.vg.gpr .rbp = sp0
  rsi : s'.vg.gpr .rsi = s.vg.gpr .rsi + 128#64
  r13 : s'.vg.gpr .r13 = s.vg.gpr .rdx + 128#64
  rcx : s'.vg.gpr .rcx = s.vg.gpr .rcx
  rdi : s'.vg.gpr .rdi = s.vg.gpr .rdi + 128#64
  r8 : s'.vg.gpr .r8 = s.vg.gpr .r8
  zf : s'.vg.zf = some (pageOf (s.vg.gpr .rdx) == 0)
  xmm : s'.vg.xmm .xmm9 = 0
  ymmHi : s'.vg.ymmHi .xmm9 = 0
  wr : s'.vg.wr = ⟨sp0 - 880#64, n + 880⟩ :: rest
  mem : s'.vg.mem = pushes s.vg.mem sp0 s.vg.gpr
  rd : s'.vg.rd = s.vg.rd
  lo : s'.lo = s.lo

set_option maxHeartbeats 4000000 in
theorem prologue_case (s : S) (sp0 : Addr) (n : Nat) (rest : List Region)
    (hrsp : s.vg.gpr .rsp = sp0) (hwr : s.vg.wr = ⟨sp0, n⟩ :: rest) (hlo : s.lo.toNat + 880 ≤ sp0.toNat)
    (hsp : 880 ≤ sp0.toNat) :
    ∃ s', execBlock I Rind.X86_64.RsazSqr.prologue s = some (s', proTrace sp0) ∧ Saved s s' sp0 n rest := by
  apply ex_of_eq
  · rw [execBlock_acc]
    simp only [Rind.X86_64.RsazSqr.prologue, Rind.X86_64.RsazSqr.m, Rind.X86_64.RsazSqr.vop, VOp.exec, vzeroupper_eq]
    pro_run
    iterate 6 (rw [moveSp_dn]; pro_run; all_goals try pro_disch)
    rw [moveSp_dn]
    · pro_run
      rfl
    all_goals simp only [vzeroupper_eq, sign832, gpr_upper0, rd_upper0, wr_upper0, gpr_setReg,
      rd_setReg, wr_setReg, gpr_setFlags, rd_setFlags, wr_setFlags, gpr_arithFlags, rd_arithFlags, wr_arithFlags,
      reduceCtorEq, ↓reduceIte]; pro_disch
  · rfl
  · constructor
    all_goals simp only [VOp.exec, vzeroupper_eq, List.headD_cons, List.tail_cons, gpr_setReg, mem_setReg, rd_setReg, wr_setReg, gpr_arithFlags, mem_arithFlags,
      rd_arithFlags, wr_arithFlags, gpr_setFlags, mem_setFlags, rd_setFlags, wr_setFlags, gpr_setWr, mem_setWr,
      rd_setWr, wr_setWr, gpr_setMem, mem_setMem, rd_setMem, wr_setMem, gpr_zeroAll, wr_zeroAll, rd_zeroAll,
      mem_zeroAll, zf_setReg, zf_arithFlags, zf_setFlags, zf_setWr, zf_setMem, zf_zeroAll, xmm_setReg,
      xmm_arithFlags, xmm_setFlags, xmm_setWr, xmm_setMem, xmm_zeroAll, ymmHi_setReg, ymmHi_setWr, ymmHi_zeroAll,
      ymmHi_arithFlags, ymmHi_setFlags, ymmHi_setMem, reduceCtorEq, ↓reduceIte, beq_iff_eq, hrsp, pageOf_eq, sx4095, sx320,
      sx64, sxm128, sign832, gpr_upper0, mem_upper0, rd_upper0, wr_upper0, gpr_setV, mem_setV,
      rd_setV, wr_setV, xmm_setV, ymmHi_setV_256, VG.X86_64.State.lane, VBinOp.sse, XBinOp.eval,
      Nat.reduceEqDiff, BitVec.xor_self, zf_setV]
    all_goals first
      | rfl
      | bv_omega
      | (simp only [List.cons.injEq, Region.mk.injEq, and_true]; constructor <;> bv_omega)
end rind.x86_64.rsaz_sqr
