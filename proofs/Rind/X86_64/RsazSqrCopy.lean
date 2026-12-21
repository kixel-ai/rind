module
public import Rind.X86_64.RsazSqrHead
public import Rind.X86_64.RsazMulCopy
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz
open rind.x86_64.rsaz_mul

set_option linter.unusedSimpArgs false

namespace rind.x86_64.rsaz_sqr

theorem sign2048 : BitVec.signExtend 64 (-2048 : BitVec 32) = 18446744073709549568#64 := by decide

/-- The copy's frame: `rsp` less 320, rounded down to 2048 bytes. -/
def copyFrame (sp1 : Addr) : Addr := (sp1 - 320#64) &&& 18446744073709549568#64

theorem copyFrame_eq (sp1 : Addr) : (sp1 - 320#64 &&& 18446744073709549568#64) = copyFrame sp1 := rfl

theorem copyFrame_toNat {sp1 : Addr} (h : 320 ≤ sp1.toNat) : (copyFrame sp1).toNat = (sp1.toNat - 320) / 2048 * 2048 := by
  rw [copyFrame, show (18446744073709549568#64 : BitVec 64) = BitVec.allOnes 64 <<< 11 by decide, and_align _ 11 (by omega),
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simpa using h)]
  rfl

set_option hygiene false in
macro "sqr_copy_disch" : tactic => `(tactic| no_recover first
  | decide
  | (simp only [hrsp, hwr, gpr_setReg, wr_setReg, rd_setReg, gpr_arithFlags, wr_arithFlags, rd_arithFlags,
      gpr_setFlags, wr_setFlags, rd_setFlags, gpr_setWr, wr_setWr, rd_setWr, gpr_setV, wr_setV, rd_setV,
      gpr_storeW, wr_storeW, rd_storeW, sign2048, sx320', List.headD_cons, List.tail_cons, List.cons_ne_nil, ne_eq,
      not_false_eq_true, reduceCtorEq, ↓reduceIte]; done)
  | (try simp only [hrsp, hwr, gpr_setReg, wr_setReg, rd_setReg, gpr_arithFlags, wr_arithFlags, rd_arithFlags,
      gpr_setFlags, wr_setFlags, rd_setFlags, gpr_setWr, wr_setWr, rd_setWr, gpr_setV, wr_setV, rd_setV,
      gpr_storeW, wr_storeW, rd_storeW, sign2048, sx320', copyFrame_eq, List.headD_cons, List.tail_cons, reduceCtorEq,
      ↓reduceIte]) <;>
     first
      | assumption
      | (refine inR (mem_wr rM) ?_; simp only; bv_omega)
      | (refine inR List.mem_cons_self ?_; simp only; bv_omega)
      | bv_omega)

set_option hygiene false in
macro "sqr_copy_run" : tactic => `(tactic| simp (config := { maxSteps := 4000000 }) (disch := sqr_copy_disch) only [hrsp,
      hwr, hr13, execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.addrs, srcAddrs,
      VG.X86_64.exec, execAlu, readSrc, Option.map_some, Option.bind_some, State.ea, Rind.X86_64.RsazSqr.m,
      Rind.X86_64.RsazSqr.vop, VOp.exec, XBinOp.eval, VBinOp.sse, ofInt_lit, Int.reduceNeg, Int.reduceMod,
      Int.reduceToNat, Int.reducePow, ofNat_zero, add_zero', off_off, BitVec.reduceOfNat, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow,
      load256_of, store256W_of, extract_append_lanes, BitVec.xor_self, gpr_setReg, mem_setReg, rd_setReg,
      wr_setReg, gpr_arithFlags, mem_arithFlags, rd_arithFlags, wr_arithFlags, gpr_setFlags, mem_setFlags,
      rd_setFlags, wr_setFlags, gpr_setWr, mem_setWr, rd_setWr, wr_setWr, gpr_setV, mem_setV, rd_setV, wr_setV,
      xmm_setV, ymmHi_setV_256, xmm_setReg, ymmHi_setReg, xmm_setWr, ymmHi_setWr, xmm_arithFlags, ymmHi_arithFlags,
      xmm_setFlags', ymmHi_setFlags, gpr_storeW, mem_storeW, rd_storeW, wr_storeW, xmm_storeW, ymmHi_storeW,
      VG.X86_64.State.ymm, VG.X86_64.State.lane, Nat.reduceEqDiff, hx9, hh9, zero_app, copyFrame_eq, false_or, or_false, true_or, or_true, sign2048, sx320',
      List.headD_cons, List.tail_cons, reduceCtorEq, ↓reduceIte, List.map_nil, List.map_cons, List.append_nil,
      List.nil_append, List.cons_append])

/-- The read of the nine modulus vectors and the ten scratch stores. -/
def copyLeaks (M F : Addr) : List Leak :=
  [.addr M, .addr (M + 32#64), .addr (M + 64#64), .addr (M + 96#64), .addr (M + 128#64), .addr (M + 160#64), .addr (M + 192#64), .addr (M + 224#64), .addr (M + 256#64), .addr (F + 832#64), .addr (F + 864#64), .addr (F + 896#64), .addr (F + 928#64), .addr (F + 960#64), .addr (F + 992#64), .addr (F + 1024#64), .addr (F + 1056#64), .addr (F + 1088#64), .addr (F + 1120#64)]

set_option maxHeartbeats 4000000 in
theorem sqr_copy_ok (s : S) (sp1 M : Addr) (n : Nat) (rest : List Region)
    (hrsp : s.vg.gpr .rsp = sp1) (hwr : s.vg.wr = ⟨sp1, n⟩ :: rest) (hlo : s.lo.toNat + 2367 ≤ sp1.toNat)
    (hn : 832 ≤ n) (hr13 : s.vg.gpr .r13 = M + 128#64) (hx9 : s.vg.xmm .xmm9 = 0) (hh9 : s.vg.ymmHi .xmm9 = 0)
    (rM : ⟨M, 320⟩ ∈ s.vg.rd ++ rest) (hM : M.toNat + 320 ≤ 2 ^ 64) :
    ∃ s', execBlock I Rind.X86_64.RsazSqr.copy s = some (s', copyLeaks M (copyFrame sp1)) ∧
      s'.vg.gpr .rsp = copyFrame sp1 ∧ s'.vg.gpr .r13 = copyFrame sp1 + 960#64 ∧
      s'.vg.wr = ⟨copyFrame sp1, n + (sp1.toNat - (copyFrame sp1).toNat)⟩ :: rest ∧
      s'.vg.mem = writesRev s.vg.mem (copyFrame sp1 + 832#64)
        [0#256, mrow s M 8, mrow s M 7, mrow s M 6, mrow s M 5, mrow s M 4, mrow s M 3, mrow s M 2, mrow s M 1,
         mrow s M 0] ∧
      s'.vg.rd = s.vg.rd ∧ s'.lo = s.lo ∧
      (∀ g, g ≠ .rsp → g ≠ .r13 → s'.vg.gpr g = s.vg.gpr g) := by
  have hF := copyFrame_toNat (sp1 := sp1) (by omega)
  apply ex_of_eq
  · rw [execBlock_acc]
    simp only [Rind.X86_64.RsazSqr.copy]
    sqr_copy_run
    iterate 2 (rw [moveSp_dn]; sqr_copy_run; all_goals try sqr_copy_disch)
    rfl
  · rfl
  · simp only [gpr_storeW, mem_storeW, rd_storeW, wr_storeW, xmm_storeW, ymmHi_storeW, gpr_setV, mem_setV, rd_setV,
      wr_setV, xmm_setV, ymmHi_setV_256, gpr_setReg, mem_setReg, rd_setReg, wr_setReg, xmm_setReg, ymmHi_setReg,
      gpr_setWr, mem_setWr, rd_setWr, wr_setWr, xmm_setWr, ymmHi_setWr, gpr_setFlags, mem_setFlags, rd_setFlags,
      wr_setFlags, xmm_setFlags', ymmHi_setFlags, gpr_arithFlags, mem_arithFlags, rd_arithFlags, wr_arithFlags,
      xmm_arithFlags, ymmHi_arithFlags, VG.X86_64.State.lane, Nat.reduceEqDiff, reduceCtorEq, ↓reduceIte]
    refine ⟨trivial, trivial, ?_, ?_, trivial, trivial, ?_⟩
    · simp only [List.cons.injEq, Region.mk.injEq, and_true, true_and]; bv_omega
    · simp only [writesRev, mrow, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul, off_off,
        ofNat_zero, add_zero']
    · intro g h1 h2; simp [h1, h2]

end rind.x86_64.rsaz_sqr
