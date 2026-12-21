module
public import Rind.X86_64.RsazMulHead
@[expose] public section
open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz

set_option linter.unusedSimpArgs false

namespace rind.x86_64.rsaz_mul

/-- 32-byte rows written in turn at `p`, `p + 32`, and on, the list giving the last row first. -/
def writesRev (M : Mem) (p : Addr) : List (BitVec 256) → Mem
  | [] => M
  | w :: ws => (writesRev M p ws).writeW (p + BitVec.ofNat 64 (32 * ws.length)) w

theorem writesRev_other (M : Mem) (p y : Addr) (ws : List (BitVec 256)) (hp : 32 * ws.length < 2 ^ 64)
    (h : 32 * ws.length ≤ (y - p).toNat) : writesRev M p ws y = M y := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [writesRev, List.length_cons] at h hp ⊢
    have hl : (BitVec.ofNat 64 (32 * ws.length)).toNat = 32 * ws.length := by
      rw [BitVec.toNat_ofNat]; omega
    rw [writeW_other _ _ _ _ (by bv_omega),
      ih (by omega) (by omega)]

theorem writesRev_read (M : Mem) (p : Addr) (ws : List (BitVec 256)) (hp : 32 * ws.length < 2 ^ 64) (j : Nat)
    (hj : j < 4 * ws.length) :
    (writesRev M p ws).readW (p + BitVec.ofNat 64 (8 * j)) 64 = qword256 (ws.reverse.getD (j / 4) 0) (j % 4) := by
  induction ws with
  | nil => simp at hj
  | cons w ws ih =>
    simp only [writesRev, List.length_cons, List.reverse_cons] at hj hp ⊢
    by_cases hL : 4 * ws.length ≤ j
    · have e : p + BitVec.ofNat 64 (8 * j) = p + BitVec.ofNat 64 (32 * ws.length) + BitVec.ofNat 64 (8 * (j % 4)) := by
        rw [off_off]; congr 2; omega
      rw [e, readW_writeW256 _ _ _ _ (Nat.mod_lt _ (by omega))]
      congr 1
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
      simp [show j / 4 - ws.length = 0 by omega]
    · have hl : (BitVec.ofNat 64 (32 * ws.length)).toNat = 32 * ws.length := by rw [BitVec.toNat_ofNat]; omega
      have hj8 : (BitVec.ofNat 64 (8 * j)).toNat = 8 * j := by rw [BitVec.toNat_ofNat]; omega
      rw [readW_writeW_disj _ _ _ _ _ (by constructor <;> bv_omega), ih (by omega) (by omega)]
      congr 1
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)]

theorem sxFE00 : BitVec.signExtend 64 (0xFFFFFE00 : BitVec 32) = 18446744073709551104#64 := by decide
theorem sx320' : BitVec.signExtend 64 (0x140 : BitVec 32) = 320#64 := by decide
theorem zero_app : (0 : BitVec 128) ++ (0 : BitVec 128) = 0#256 := by decide

theorem mem_wr {rd rest : List Region} {r h : Region} (hr : r ∈ rd ++ rest) : r ∈ rd ++ h :: rest := by
  simp only [List.mem_append, List.mem_cons] at hr ⊢; tauto

set_option hygiene false in
macro "copy_disch" : tactic => `(tactic| no_recover first
  | decide
  | (simp only [hrsp, hwr, gpr_setReg, wr_setReg, rd_setReg, gpr_arithFlags, wr_arithFlags, rd_arithFlags,
      gpr_setFlags, wr_setFlags, rd_setFlags, gpr_setWr, wr_setWr, rd_setWr, gpr_setV, wr_setV, rd_setV,
      gpr_storeW, wr_storeW, rd_storeW, sxFE00, sx320', List.headD_cons, List.tail_cons, List.cons_ne_nil, ne_eq,
      not_false_eq_true, reduceCtorEq, ↓reduceIte]; done)
  | (try simp only [hrsp, hwr, gpr_setReg, wr_setReg, rd_setReg, gpr_arithFlags, wr_arithFlags, rd_arithFlags,
      gpr_setFlags, wr_setFlags, rd_setFlags, gpr_setWr, wr_setWr, rd_setWr, gpr_setV, wr_setV, rd_setV,
      gpr_storeW, wr_storeW, rd_storeW, sxFE00, sx320', frameC_eq, List.headD_cons, List.tail_cons, reduceCtorEq,
      ↓reduceIte]) <;>
     first
      | assumption
      | (refine inR (mem_wr rM) ?_; simp only; bv_omega)
      | (refine inR List.mem_cons_self ?_; simp only; bv_omega)
      | bv_omega)

set_option hygiene false in
macro "copy_run" : tactic => `(tactic| simp (config := { maxSteps := 4000000 }) (disch := copy_disch) only [hrsp,
      hwr, hrcx, execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.addrs, srcAddrs,
      VG.X86_64.exec, execAlu, readSrc, Option.map_some, Option.bind_some, State.ea, Rind.X86_64.RsazMul.m,
      Rind.X86_64.RsazMul.vop, VOp.exec, XBinOp.eval, VBinOp.sse, ofInt_lit, Int.reduceNeg, Int.reduceMod,
      Int.reduceToNat, Int.reducePow, ofNat_zero, add_zero', off_off, BitVec.reduceOfNat, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow,
      load256_of, store256W_of, extract_append_lanes, BitVec.xor_self, gpr_setReg, mem_setReg, rd_setReg,
      wr_setReg, gpr_arithFlags, mem_arithFlags, rd_arithFlags, wr_arithFlags, gpr_setFlags, mem_setFlags,
      rd_setFlags, wr_setFlags, gpr_setWr, mem_setWr, rd_setWr, wr_setWr, gpr_setV, mem_setV, rd_setV, wr_setV,
      xmm_setV, ymmHi_setV_256, xmm_setReg, ymmHi_setReg, xmm_setWr, ymmHi_setWr, xmm_arithFlags, ymmHi_arithFlags,
      xmm_setFlags', ymmHi_setFlags, gpr_storeW, mem_storeW, rd_storeW, wr_storeW, xmm_storeW, ymmHi_storeW,
      VG.X86_64.State.ymm, VG.X86_64.State.lane, Nat.reduceEqDiff, hx9, hh9, zero_app, frameC_eq, false_or, or_false, true_or, or_true, sxFE00, sx320',
      List.headD_cons, List.tail_cons, reduceCtorEq, ↓reduceIte, List.map_nil, List.map_cons, List.append_nil,
      List.nil_append, List.cons_append])

/-- `x` rounded down to `2^k` bytes. -/
theorem and_align (x : BitVec 64) (k : Nat) (hk : k < 64) :
    (x &&& BitVec.allOnes 64 <<< k).toNat = x.toNat / 2 ^ k * 2 ^ k := by
  have e2 : x &&& BitVec.allOnes 64 <<< k = (x >>> k) <<< k := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes, BitVec.getLsbD_ushiftRight, hi,
      decide_true, Bool.true_and]
    by_cases h : i < k
    · simp [h]
    · simp [h, show k + (i - k) = i by omega]; omega
  rw [e2, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  have : x.toNat / 2 ^ k * 2 ^ k ≤ x.toNat := Nat.div_mul_le_self _ _
  rw [Nat.mod_eq_of_lt (by omega)]

/-- The copy's frame: `rsp` less 320, rounded down to 512 bytes. -/
def frameC (sp1 : Addr) : Addr := (sp1 - 320#64) &&& 18446744073709551104#64

theorem frameC_eq (sp1 : Addr) : (sp1 - 320#64 &&& 18446744073709551104#64) = frameC sp1 := rfl

theorem frameC_toNat {sp1 : Addr} (h : 320 ≤ sp1.toNat) : (frameC sp1).toNat = (sp1.toNat - 320) / 512 * 512 := by
  rw [frameC, show (18446744073709551104#64 : BitVec 64) = BitVec.allOnes 64 <<< 9 by decide, and_align _ 9 (by omega),
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simpa using h)]
  rfl

/-- The copy's trace: its loads of `m`, and its stores to the frame. -/
def copyTrace (M F : Addr) : List Leak :=
  [.addr M, .addr (M + 32#64), .addr (M + 64#64), .addr (M + 96#64), .addr (M + 128#64), .addr (M + 160#64),
   .addr (M + 192#64), .addr (M + 224#64), .addr (M + 256#64), .addr (F + 64#64), .addr (F + 96#64),
   .addr (F + 128#64), .addr (F + 160#64), .addr (F + 192#64), .addr (F + 224#64), .addr (F + 256#64),
   .addr (F + 288#64), .addr (F + 320#64), .addr (F + 352#64)]

/-- `m`'s row `k` of 32 bytes. -/
def mrow (s : S) (M : Addr) (k : Nat) : BitVec 256 := s.vg.mem.readW (M + BitVec.ofNat 64 (32 * k)) 256

set_option maxHeartbeats 4000000 in
theorem copy_ok (s : S) (sp1 M : Addr) (n : Nat) (rest : List Region)
    (hrsp : s.vg.gpr .rsp = sp1) (hwr : s.vg.wr = ⟨sp1, n⟩ :: rest) (hlo : s.lo.toNat + 831 ≤ sp1.toNat)
    (hn : 64 ≤ n) (hrcx : s.vg.gpr .rcx = M + 128#64) (hx : ∀ x, s.vg.xmm x = 0) (hh : ∀ x, s.vg.ymmHi x = 0)
    (rM : ⟨M, 320⟩ ∈ s.vg.rd ++ rest) (hM : M.toNat + 320 ≤ 2 ^ 64) :
    ∃ s', execBlock I Rind.X86_64.RsazMul.copy s = some (s', copyTrace M (frameC sp1)) ∧
      s'.vg.gpr .rsp = frameC sp1 ∧ s'.vg.gpr .rcx = frameC sp1 + 192#64 ∧
      s'.vg.wr = ⟨frameC sp1, n + (sp1.toNat - (frameC sp1).toNat)⟩ :: rest ∧
      s'.vg.mem = writesRev s.vg.mem (frameC sp1 + 64#64)
        [0#256, mrow s M 8, mrow s M 7, mrow s M 6, mrow s M 5, mrow s M 4, mrow s M 3, mrow s M 2, mrow s M 1,
         mrow s M 0] ∧
      (∀ x, s'.vg.xmm x = 0) ∧ (∀ x, s'.vg.ymmHi x = 0) ∧ s'.vg.rd = s.vg.rd ∧ s'.lo = s.lo ∧
      (∀ g, g ≠ .rsp → g ≠ .rcx → s'.vg.gpr g = s.vg.gpr g) := by
  have hF := frameC_toNat (sp1 := sp1) (by omega)
  have hx9 := hx .xmm9
  have hh9 := hh .xmm9
  apply ex_of_eq
  · rw [execBlock_acc]
    simp only [Rind.X86_64.RsazMul.copy]
    copy_run
    iterate 2 (rw [moveSp_dn]; copy_run; all_goals try copy_disch)
    rfl
  · rfl
  · simp only [gpr_storeW, mem_storeW, rd_storeW, wr_storeW, xmm_storeW, ymmHi_storeW, gpr_setV, mem_setV, rd_setV,
      wr_setV, xmm_setV, ymmHi_setV_256, gpr_setReg, mem_setReg, rd_setReg, wr_setReg, xmm_setReg, ymmHi_setReg,
      gpr_setWr, mem_setWr, rd_setWr, wr_setWr, xmm_setWr, ymmHi_setWr, gpr_setFlags, mem_setFlags, rd_setFlags,
      wr_setFlags, xmm_setFlags', ymmHi_setFlags, gpr_arithFlags, mem_arithFlags, rd_arithFlags, wr_arithFlags,
      xmm_arithFlags, ymmHi_arithFlags, VG.X86_64.State.lane, Nat.reduceEqDiff, reduceCtorEq, ↓reduceIte]
    refine ⟨trivial, trivial, ?_, ?_, ?_, ?_, trivial, trivial, ?_⟩
    · simp only [List.cons.injEq, Region.mk.injEq, and_true, true_and]; bv_omega
    · simp only [writesRev, mrow, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul, off_off,
        ofNat_zero, add_zero']
    · intro x; split_ifs <;> simp [hx]
    · intro x; split_ifs <;> simp [hh]
    · intro g h1 h2; simp [h1, h2]

end rind.x86_64.rsaz_mul
