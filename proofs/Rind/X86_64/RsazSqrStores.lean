module
public import Rind.X86_64.RsazSqrNormalize
public import RindIsa.X86_64.RsazSqr
public import Rind.X86_64.RsazMulCopy
public import Rind.X86_64.RsazMulLanes
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz
open rind.x86_64.rsaz_mul

set_option linter.unusedSimpArgs false

namespace rind.x86_64.rsaz_sqr

/-- Four adjacent limbs in the order used by a 256-bit store. -/
def pack (a : Nat → BitVec 64) (i : Nat) : BitVec 256 :=
  (a (4*i+3) ++ a (4*i+2)) ++ (a (4*i+1) ++ a (4*i))

/-- The vector holds the indicated four lanes. -/
def Holds (s : S) (r : XReg) (w : Nat → BitVec 64) (i : Nat) : Prop :=
  s.vg.xmm r = w (4*i+1) ++ w (4*i) ∧ s.vg.ymmHi r = w (4*i+3) ++ w (4*i+2)

def Masked (s : S) : Prop :=
  Holds s .xmm9 (fun _ => 0) 0 ∧ Holds s .xmm15 (fun _ => 0x1fffffff) 0

set_option hygiene false in
macro "store_disch" : tactic =>
  `(tactic| ((try simp only [wr_setV, wr_storeW]) <;>
    first | assumption | exact Nat.le_of_ble_eq_true rfl | exact wR _ (Nat.le_of_ble_eq_true rfl)))

set_option hygiene false in
/-- Run the two groups with the same shift, permutation and blend rules. -/
macro "sqr_store_run" "[" inputs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  apply ex_of_eq
  · rw [execBlock_acc]
    simp (disch := store_disch) only [$inputs,*, Rind.X86_64.RsazSqr.reduceTail, List.take, List.drop,
      hrdi, add_zero', ofNat_zero, execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs,
      VG.X86_64.exec, VG.X86_64.addrs, Option.map_some, Option.bind_some, Rind.X86_64.RsazSqr.m,
      Rind.X86_64.RsazSqr.vop, State.ea, ofInt_lit, Int.reducePow, Int.reduceMod, Int.reduceNeg,
      Int.reduceToNat, off_off, BitVec.reduceOfNat, store256W_of, reduceCtorEq, ↓reduceIte,
      Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul, Nat.reduceEqDiff, List.map_nil, List.append_nil,
      gpr_setV, mem_setV, xmm_setV, ymmHi_setV_256, gpr_storeW, mem_storeW, xmm_storeW, ymmHi_storeW,
      VOp.exec, XBinOp.eval, VBinOp.sse, psrlq29, VG.X86_64.State.lane, VG.X86_64.State.ymm, qword,
      ext_lo, ext_hi, q256_0, q256_1, q256_2, q256_3, permQwords_93, ext4_lo, ext4_hi,
      and_app128, blend3, blend3_hi, Nat.reduceLeDiff, and_self, and_true, true_and]
    rfl
  · simp only [leaks, List.map_cons, List.map_nil, List.append_nil, List.nil_append, List.cons_append]
  · constructor
    all_goals simp only [Holds, Masked, VG.X86_64.State.ymm, xmm_setV, ymmHi_setV_256, gpr_setV,
      mem_setV, rd_setV, wr_setV, gpr_storeW, mem_storeW, xmm_storeW, ymmHi_storeW, rd_storeW,
      wr_storeW, reduceCtorEq, ↓reduceIte, Nat.reduceEqDiff, Nat.reduceAdd, y9.1, y9.2, y15.1, y15.2,
      Nat.reduceMul, pack, twice, sweep, carry, receive, add_zero', and_true, true_and]))

namespace storesLow

def code : List Ins := (Rind.X86_64.RsazSqr.reduceTail.drop 12).take 48

def leaks (R : Addr) : List Leak :=
  [.addr R, .addr (R + 32#64), .addr (R + 64#64), .addr (R + 96#64)]

structure Post (s u : S) (R : Addr) (w hi : Nat → BitVec 64) : Prop where
  mem : u.vg.mem =
    (((s.vg.mem.writeW R (pack (twice w) 0)).writeW
      (R + 32#64) (pack (twice w) 1)).writeW
      (R + 64#64) (pack (twice w) 2)).writeW
      (R + 96#64) (pack (twice w) 3)
  row1 : Holds u .xmm1 (twice w) 1
  row2 : Holds u .xmm2 (twice w) 2
  row3 : Holds u .xmm3 (twice w) 3
  next : Holds u .xmm4 (receive w hi 16) 0
  row5 : u.vg.ymm .xmm5 = s.vg.ymm .xmm5
  row6 : u.vg.ymm .xmm6 = s.vg.ymm .xmm6
  row7 : u.vg.ymm .xmm7 = s.vg.ymm .xmm7
  row8 : u.vg.ymm .xmm8 = s.vg.ymm .xmm8
  mask : Masked u
  gpr : u.vg.gpr = s.vg.gpr
  rd : u.vg.rd = s.vg.rd
  wr : u.vg.wr = s.vg.wr
  lo : u.lo = s.lo

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- Two parallel carry passes and the stores for this group. -/
theorem run (s : S) (R : Addr) (w hi : Nat → BitVec 64)
    (hrdi : s.vg.gpr .rdi = R + 128#64)
    (wR : ∀ c, c + 32 ≤ 288 → InRegions s.vg.wr (R + BitVec.ofNat 64 c) 32) (wR0 : InRegions s.vg.wr R 32)
    (hm : Masked s)
    (y0 : Holds s .xmm0 w 0)
    (y1 : Holds s .xmm1 w 1)
    (y2 : Holds s .xmm2 w 2)
    (y3 : Holds s .xmm3 w 3)
    (y4 : Holds s .xmm4 hi 0)
    : ∃ u, execBlock I code s = some (u, leaks R) ∧ Post s u R w hi := by
  obtain ⟨y9, y15⟩ := hm
  simp only [Holds, Nat.reduceMul, Nat.reduceAdd] at y0 y1 y2 y3 y4 y9 y15
  sqr_store_run [code, y0.1, y0.2, y1.1, y1.2, y2.1, y2.2, y3.1, y3.2, y4.1, y4.2, y9.1, y9.2, y15.1, y15.2]

end storesLow

end rind.x86_64.rsaz_sqr
