module
public import Rind.X86_64.RsazSqrCopy
public import Rind.X86_64.RsazMulSetup
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz
open rind.x86_64.rsaz_mul

set_option linter.unusedSimpArgs false

namespace rind.x86_64.rsaz_sqr

theorem sign1024 : BitVec.signExtend 64 (-1024 : BitVec 32) = BitVec.allOnes 64 <<< 10 := by decide

/-- Alignment after either arm of the modulus copy. -/
def sqrFrame (sp : Addr) : Addr := sp &&& BitVec.allOnes 64 <<< 10

theorem sqrFrame_eq (sp : Addr) : (sp &&& BitVec.allOnes 64 <<< 10) = sqrFrame sp := rfl

theorem sqrFrame_toNat (sp : Addr) : (sqrFrame sp).toNat = sp.toNat / 1024 * 1024 :=
  and_align sp 10 (by omega)

theorem sqr_static_mask : Rind.X86_64.static256 Rind.X86_64.RsazSqr.andMask = some maskV := rfl

def setupLeaks (A : Addr) : List Leak :=
  [.addr (A + 32#64), .addr (A + 64#64), .addr (A + 96#64), .addr (A + 128#64),
   .addr (A + 160#64), .addr (A + 192#64), .addr (A + 224#64), .addr (A + 256#64), .addr 0]

set_option hygiene false in
macro "sqr_setup_disch" : tactic => `(tactic| no_recover first
  | decide
  | (simp only [hrsp, hwr, gpr_setReg, wr_setReg, rd_setReg, gpr_arithFlags, wr_arithFlags, rd_arithFlags,
      gpr_setFlags, wr_setFlags, rd_setFlags, gpr_setWr, wr_setWr, rd_setWr, gpr_setV, wr_setV, rd_setV,
      gpr_storeW, wr_storeW, rd_storeW, sign1024, sqrFrame_eq, List.headD_cons, List.tail_cons, List.cons_ne_nil,
      ne_eq, not_false_eq_true, reduceCtorEq, ↓reduceIte]; done)
  | (try simp only [hrsp, hwr, gpr_setReg, wr_setReg, rd_setReg, gpr_arithFlags, wr_arithFlags, rd_arithFlags,
      gpr_setFlags, wr_setFlags, rd_setFlags, gpr_setWr, wr_setWr, rd_setWr, gpr_setV, wr_setV, rd_setV,
      gpr_storeW, wr_storeW, rd_storeW, sign1024, sqrFrame_eq, List.headD_cons, List.tail_cons, reduceCtorEq,
      ↓reduceIte]) <;>
     first
      | assumption
      | (refine inR (mem_wr rA) ?_; simp only; bv_omega)
      | bv_omega)

set_option hygiene false in
macro "sqr_setup_run" : tactic => `(tactic| simp (config := { maxSteps := 4000000 }) (disch := sqr_setup_disch) only [hrsp,
      hwr, hrsi, execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.addrs, srcAddrs,
      VG.X86_64.exec, execAlu, execAlu32, readSrc, readSrc32, VG.X86_64.State.setReg32, Option.map_some, Option.bind_some, State.ea, Rind.X86_64.RsazSqr.m,
      Rind.X86_64.RsazSqr.vop, VOp.exec, ofInt_lit, Int.reduceNeg, Int.reduceMod, Int.reduceToNat, Int.reducePow,
      ofNat_zero, add_zero', off_off, BitVec.reduceOfNat, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow, load256_of,
      store256W_of, BitVec.xor_self, gpr_setReg, mem_setReg, rd_setReg, wr_setReg, gpr_arithFlags, mem_arithFlags,
      rd_arithFlags, wr_arithFlags, gpr_setFlags, mem_setFlags, rd_setFlags, wr_setFlags, gpr_setWr, mem_setWr,
      rd_setWr, wr_setWr, gpr_setV, mem_setV, rd_setV, wr_setV, xmm_setV, ymmHi_setV_256, xmm_setReg, ymmHi_setReg,
      xmm_setWr, ymmHi_setWr, xmm_arithFlags, ymmHi_arithFlags, xmm_setFlags', ymmHi_setFlags, gpr_storeW,
      mem_storeW, rd_storeW, wr_storeW, xmm_storeW, ymmHi_storeW, VG.X86_64.State.ymm, sqr_static_mask,
      false_or, or_false, true_or, or_true, sign1024, sqrFrame_eq, List.headD_cons, List.tail_cons, reduceCtorEq,
      ↓reduceIte, List.map_nil, List.map_cons, List.append_nil, List.nil_append, List.cons_append])

/-- Eight input vectors persist between squares. The first four limbs are read
from memory each time, so subsequent iterations can use the output in place. -/
def rows (s : S) (A : Addr) : Prop :=
  s.vg.ymm .xmm1 = mrow s A 1 ∧
  s.vg.ymm .xmm2 = mrow s A 2 ∧
  s.vg.ymm .xmm3 = mrow s A 3 ∧
  s.vg.ymm .xmm4 = mrow s A 4 ∧
  s.vg.ymm .xmm5 = mrow s A 5 ∧
  s.vg.ymm .xmm6 = mrow s A 6 ∧
  s.vg.ymm .xmm7 = mrow s A 7 ∧
  s.vg.ymm .xmm8 = mrow s A 8

structure Loaded (s u : S) (sp A : Addr) (n : Nat) (rest : List Region) : Prop where
  rsp : u.vg.gpr .rsp = sqrFrame sp
  wr : u.vg.wr = ⟨sqrFrame sp, n + (sp.toNat - (sqrFrame sp).toNat)⟩ :: rest
  mem : u.vg.mem = s.vg.mem
  rbx : u.vg.gpr .rbx = sqrFrame sp + 192#64
  mask : u.vg.ymm .xmm15 = maskV
  data : rows u A
  rd : u.vg.rd = s.vg.rd
  lo : u.lo = s.lo
  gpr : ∀ g, g ≠ .rsp → g ≠ .rbx → u.vg.gpr g = s.vg.gpr g

set_option maxHeartbeats 4000000 in
theorem sqr_setup_ok (s : S) (sp A : Addr) (n : Nat) (rest : List Region)
    (hrsp : s.vg.gpr .rsp = sp) (hwr : s.vg.wr = ⟨sp, n⟩ :: rest)
    (hlo : s.lo.toNat ≤ (sqrFrame sp).toNat) (hrsi : s.vg.gpr .rsi = A + 128#64)
    (rA : ⟨A, 320⟩ ∈ s.vg.rd ++ rest) (hA : A.toNat + 320 ≤ 2 ^ 64) :
    ∃ u, execBlock I Rind.X86_64.RsazSqr.setup s = some (u, setupLeaks A) ∧
      Loaded s u sp A n rest := by
  have hF := sqrFrame_toNat sp
  apply ex_of_eq
  · rw [execBlock_acc]
    simp only [Rind.X86_64.RsazSqr.setup]
    sqr_setup_run
    rw [moveSp_dn]
    sqr_setup_run
    rfl
    all_goals sqr_setup_disch
  · rfl
  · constructor
    all_goals simp only [rows, mrow, VG.X86_64.State.ymm, extract_append_lanes, Nat.reduceMul, gpr_setV, mem_setV,
      rd_setV, wr_setV, xmm_setV, ymmHi_setV_256, gpr_setReg, mem_setReg, rd_setReg, wr_setReg, xmm_setReg,
      ymmHi_setReg, gpr_setWr, mem_setWr, rd_setWr, wr_setWr, xmm_setWr, ymmHi_setWr, gpr_setFlags, mem_setFlags,
      rd_setFlags, wr_setFlags, xmm_setFlags', ymmHi_setFlags, gpr_arithFlags, mem_arithFlags, rd_arithFlags,
      wr_arithFlags, xmm_arithFlags, ymmHi_arithFlags, reduceCtorEq, ↓reduceIte, hrsp]
    all_goals first
      | (intro g h1 h2; simp [h1, h2])
      | (repeat' constructor)

end rind.x86_64.rsaz_sqr
