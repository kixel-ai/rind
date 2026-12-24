module
public import Rind.X86_64.Mulx4xiAsm
public import Rind.X86_64.Mul4xInternalSpec
@[expose] public section

/-! # bn_mul4x_internal's setup and gathers, run

`setup` stores nothing, unlike `bn_mulx4x_internal`'s; the first gather stores the masks as that routine's does
(`mulx4xi.gather0A`), then selects the first row's entry by the same masks, folding its halves by `por` rather than
`pxor` (`gsel0o`); a later gather reads its masks from `r14`, past `t`'s top word, rather than from `rbx`. -/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.mul4x rind.x86_64.mulx4x

set_option linter.unusedSimpArgs false

namespace rind.x86_64.mul4xi

theorem shr5_256k (k : Nat) (hk : k < 2 ^ 29) : BitVec.ofNat 64 (256 * k) >>> 5 = BitVec.ofNat 64 (8 * k) := by
  rw [rind.x86_64.mul4x.ofNat_shr _ _ (by omega)]; congr 1; omega

def setupTrace (argp incA : Addr) : List Leak := [.addr (wa argp 1), .addr incA, .addr (wa incA 2)]

set_option maxHeartbeats 8000000 in
theorem setup_ok (s : S) (k : Nat) (ap np tp rp argp fp incA : Addr) (ar : mulx4xi.MArr s k ap np tp rp argp fp)
    (hk : k < 2 ^ 29) (hk8 : 8 ≤ k)
    (hrsp : s.vg.gpr .rsp = fp) (hr9 : s.vg.gpr .r9 = BitVec.ofNat 64 (8 * k))
    (hrdx : s.vg.gpr .rdx = tp) (hrax : s.vg.gpr .rax = argp)
    (hinc : s.vg.syms Rind.X86_64.Mulx4xInternal.incName = incA) (alI : incA.toNat % 16 = 0) :
    ∃ s', execBlock I Rind.X86_64.Mul4xInternal.setup s = some (s', setupTrace argp incA) ∧
      s'.vg.xmm .xmm0 = s.vg.mem.readW incA 128 ∧ s'.vg.xmm .xmm1 = s.vg.mem.readW (wa incA 2) 128 ∧
      s'.vg.xmm .xmm5 = mulx4xi.bcast s.vg.mem argp ∧ s'.vg.gpr .r10 = wa fp (k - 3) ∧ s'.vg.gpr .r12 = wa tp 16 ∧
      s'.vg.gpr .r13 = wa tp (32 * k + 16) ∧ s'.vg.gpr .r9 = BitVec.ofNat 64 (8 * k) ∧ s'.vg.gpr .rax = incA ∧
      s'.vg.mem = s.vg.mem ∧ FrameX s s' [.rax, .r9, .r10, .r12, .r13] := by
  obtain ⟨hfp, htp, ⟨oA1, oA2⟩, ⟨oN1, oN2⟩, ⟨oT1, oT2⟩, ⟨oP1, oP2⟩, ⟨oW1, oW2⟩, ⟨oI1, oI2⟩, sepPN, rA, rN, rT, rW,
    rI, rP, LF, hLF, rF⟩ := ar
  rw [hinc] at oI1 oI2 rI
  apply ex_of_eq
  · rw [execBlock_acc]
    mxi_run [Rind.X86_64.Mul4xInternal.setup, hrsp, hr9, hrdx, hrax, hinc, alI, execShift, mulx4xi.shl5_8k k hk,
      shr5_256k k hk, Nat.reduceLeDiff, Nat.reduceEqDiff, and_self, mulx4xi.tbl_end, mulx4xi.masks_at]
    rfl
  · rfl
  · repeat' apply And.intro
    all_goals try refine FrameX.mk (fun r hr => ?_) ?_ ?_ rfl
    all_goals try simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    all_goals simp (config := { maxSteps := 4000000 }) only [gpr_setReg, mem_setReg, wr_setReg, xmm_setReg,
        others_setReg, gpr_arithFlags, mem_arithFlags, wr_arithFlags, xmm_arithFlags, others_arithFlags, gpr_setFlags,
        mem_setFlags, wr_setFlags, xmm_setFlags, others_setFlags, gpr_setMem, mem_setMem, wr_setMem, xmm_setMem,
        others_setMem, gpr_setXmm, mem_setXmm, wr_setXmm, xmm_setXmm, others_setXmm, reduceCtorEq, ↓reduceIte,
        mulx4xi.bcast, Nat.reducePow, *]

/-! ## The first gather -/

/-- The first row's selection, as the first gather leaves it: `gsel0` with its halves folded by `por`. -/
def gsel0o (R K : Nat → BitVec 128) : BitVec 64 :=
  let A := XBinOp.eval .por (XBinOp.eval .por (XBinOp.eval .por (XBinOp.eval .por (XBinOp.eval .por
    (XBinOp.eval .por (XBinOp.eval .por (XBinOp.eval .pand (K 12) (R 12)) (XBinOp.eval .pand (K 14) (R 14)))
      (XBinOp.eval .pand (R 0) (K 0))) (XBinOp.eval .pand (R 2) (K 2))) (XBinOp.eval .pand (R 4) (K 4)))
      (XBinOp.eval .pand (R 6) (K 6))) (XBinOp.eval .pand (R 8) (K 8))) (XBinOp.eval .pand (R 10) (K 10))
  let B := XBinOp.eval .por (XBinOp.eval .por (XBinOp.eval .por (XBinOp.eval .por (XBinOp.eval .por
    (XBinOp.eval .por (XBinOp.eval .por (XBinOp.eval .pand (K 13) (R 13)) (XBinOp.eval .pand (K 15) (R 15)))
      (XBinOp.eval .pand (R 1) (K 1))) (XBinOp.eval .pand (R 3) (K 3))) (XBinOp.eval .pand (R 5) (K 5)))
      (XBinOp.eval .pand (R 7) (K 7))) (XBinOp.eval .pand (R 9) (K 9))) (XBinOp.eval .pand (R 11) (K 11))
  let X := XBinOp.eval .por A B
  (XBinOp.eval .por X (shufDwords X 78)).extractLsb' 0 64

/-- The selection picks entry `p` of the row, as `gsel_eq`'s do. -/
theorem gsel0o_eq (M : Mem) (tp : Addr) (r p : Nat) (hp : p < 32) (K : Nat → BitVec 128)
    (hl : ∀ m < 16, mulx4xi.lo (K m) = mulx4xi.sm p (2 * m)) (hh : ∀ m < 16, mulx4xi.hi (K m) = mulx4xi.sm p (2 * m + 1)) :
    gsel0o (fun m => M.readW (wa tp (r + 2 * m)) 128) K = M.readW (wa tp (r + p)) 64 := by
  simp only [gsel0o, mulx4xi.extract_lo, mulx4xi.lo_por, mulx4xi.lo_pand, mulx4xi.lo_shuf78, mulx4xi.hi_por, mulx4xi.hi_pand, mulx4xi.lo_readW,
    mulx4xi.hi_readW, mulx4xi.word_pair, hl _ (by decide : (0 : Nat) < 16), hl _ (by decide : (1 : Nat) < 16),
    hl _ (by decide : (2 : Nat) < 16), hl _ (by decide : (3 : Nat) < 16), hl _ (by decide : (4 : Nat) < 16),
    hl _ (by decide : (5 : Nat) < 16), hl _ (by decide : (6 : Nat) < 16), hl _ (by decide : (7 : Nat) < 16),
    hl _ (by decide : (8 : Nat) < 16), hl _ (by decide : (9 : Nat) < 16), hl _ (by decide : (10 : Nat) < 16),
    hl _ (by decide : (11 : Nat) < 16), hl _ (by decide : (12 : Nat) < 16), hl _ (by decide : (13 : Nat) < 16),
    hl _ (by decide : (14 : Nat) < 16), hl _ (by decide : (15 : Nat) < 16),
    hh _ (by decide : (0 : Nat) < 16), hh _ (by decide : (1 : Nat) < 16),
    hh _ (by decide : (2 : Nat) < 16), hh _ (by decide : (3 : Nat) < 16), hh _ (by decide : (4 : Nat) < 16),
    hh _ (by decide : (5 : Nat) < 16), hh _ (by decide : (6 : Nat) < 16), hh _ (by decide : (7 : Nat) < 16),
    hh _ (by decide : (8 : Nat) < 16), hh _ (by decide : (9 : Nat) < 16), hh _ (by decide : (10 : Nat) < 16),
    hh _ (by decide : (11 : Nat) < 16), hh _ (by decide : (12 : Nat) < 16), hh _ (by decide : (13 : Nat) < 16),
    hh _ (by decide : (14 : Nat) < 16), hh _ (by decide : (15 : Nat) < 16), Nat.reduceMul, Nat.reduceAdd,
    Nat.add_assoc]
  interval_cases p <;> simp [mulx4xi.sm, mulx4xi.ones_and, mulx4xi.and_ones]

theorem gsel0o_congr {R R' K K' : Nat → BitVec 128} (hR : ∀ m < 16, R m = R' m) (hK : ∀ m < 16, K m = K' m) :
    gsel0o R K = gsel0o R' K' := by
  simp only [gsel0o, hR 0 (by omega), hR 1 (by omega), hR 2 (by omega), hR 3 (by omega), hR 4 (by omega),
    hR 5 (by omega), hR 6 (by omega), hR 7 (by omega), hR 8 (by omega), hR 9 (by omega), hR 10 (by omega),
    hR 11 (by omega), hR 12 (by omega), hR 13 (by omega), hR 14 (by omega), hR 15 (by omega), hK 0 (by omega),
    hK 1 (by omega), hK 2 (by omega), hK 3 (by omega), hK 4 (by omega), hK 5 (by omega), hK 6 (by omega),
    hK 7 (by omega), hK 8 (by omega), hK 9 (by omega), hK 10 (by omega), hK 11 (by omega), hK 12 (by omega),
    hK 13 (by omega), hK 14 (by omega), hK 15 (by omega)]

section
open Rind.X86_64.Mul4x

/-- The first gather's selection of the first row's entry by the masks, from `r12`. -/
def gather0B : List Rind.X86_64.Instr :=
  [.xload .pand .xmm0 (.op (m .r12 64)),
   .xload .pand .xmm1 (.op (m .r12 80)),
   .xload .pand .xmm2 (.op (m .r12 96)),
   .movdqaStore (m .r10 352) .xmm3,
   .xload .pand .xmm3 (.op (m .r12 112)),
   .vg (.xop (.bin .por .xmm0 .xmm2)),
   .vg (.xop (.bin .por .xmm1 .xmm3)),
   .movdqaLoad .xmm4 (m .r12 (-128)),
   .movdqaLoad .xmm5 (m .r12 (-112)),
   .movdqaLoad .xmm2 (m .r12 (-96)),
   .xload .pand .xmm4 (.op (m .r10 112)),
   .movdqaLoad .xmm3 (m .r12 (-80)),
   .xload .pand .xmm5 (.op (m .r10 128)),
   .vg (.xop (.bin .por .xmm0 .xmm4)),
   .xload .pand .xmm2 (.op (m .r10 144)),
   .vg (.xop (.bin .por .xmm1 .xmm5)),
   .xload .pand .xmm3 (.op (m .r10 160)),
   .vg (.xop (.bin .por .xmm0 .xmm2)),
   .vg (.xop (.bin .por .xmm1 .xmm3)),
   .movdqaLoad .xmm4 (m .r12 (-64)),
   .movdqaLoad .xmm5 (m .r12 (-48)),
   .movdqaLoad .xmm2 (m .r12 (-32)),
   .xload .pand .xmm4 (.op (m .r10 176)),
   .movdqaLoad .xmm3 (m .r12 (-16)),
   .xload .pand .xmm5 (.op (m .r10 192)),
   .vg (.xop (.bin .por .xmm0 .xmm4)),
   .xload .pand .xmm2 (.op (m .r10 208)),
   .vg (.xop (.bin .por .xmm1 .xmm5)),
   .xload .pand .xmm3 (.op (m .r10 224)),
   .vg (.xop (.bin .por .xmm0 .xmm2)),
   .vg (.xop (.bin .por .xmm1 .xmm3)),
   .movdqaLoad .xmm4 (m .r12 0),
   .movdqaLoad .xmm5 (m .r12 16),
   .movdqaLoad .xmm2 (m .r12 32),
   .xload .pand .xmm4 (.op (m .r10 240)),
   .movdqaLoad .xmm3 (m .r12 48),
   .xload .pand .xmm5 (.op (m .r10 256)),
   .vg (.xop (.bin .por .xmm0 .xmm4)),
   .xload .pand .xmm2 (.op (m .r10 272)),
   .vg (.xop (.bin .por .xmm1 .xmm5)),
   .xload .pand .xmm3 (.op (m .r10 288)),
   .vg (.xop (.bin .por .xmm0 .xmm2)),
   .vg (.xop (.bin .por .xmm1 .xmm3)),
   .vg (.xop (.bin .por .xmm0 .xmm1)),
   .vg (.xop (.pshufd .xmm1 .xmm0 78)),
   .vg (.xop (.bin .por .xmm0 .xmm1)),
   .lea .r12 (m .r12 256),
   .vg (.movqR .rbx .xmm0)]

theorem gather0_split : Rind.X86_64.Mul4xInternal.gather0 = mulx4xi.gather0A ++ gather0B := rfl

end

set_option maxHeartbeats 8000000 in
theorem gather0B_ok (s : S) (k : Nat) (ap np tp rp argp fp : Addr) (ar : mulx4xi.MArr s k ap np tp rp argp fp)
    (hk : k < 2 ^ 29) (hk8 : 8 ≤ k) (hk0 : k % 8 = 0) (al : (fp.toNat + 8) % 16 = 0) (alT : tp.toNat % 16 = 0)
    (hr10 : s.vg.gpr .r10 = wa fp (k - 3)) (hr12 : s.vg.gpr .r12 = wa tp 16) :
    ∃ s', execBlock I gather0B s = some (s', mulx4xi.gather0BTrace tp fp k) ∧
      s'.vg.gpr .rbx = gsel0o (mulx4xi.rowR s.vg.mem tp 0) (mulx4xi.maskK0 s.vg.mem fp k (s.vg.xmm .xmm0) (s.vg.xmm .xmm1)
        (s.vg.xmm .xmm2) (s.vg.xmm .xmm3)) ∧
      s'.vg.gpr .r12 = wa tp 48 ∧ s'.vg.mem = s.vg.mem.writeW (wa fp (k + 41)) (s.vg.xmm .xmm3) ∧
      FrameX s s' [.rbx, .r12] := by
  obtain ⟨hfp, htp, ⟨oA1, oA2⟩, ⟨oN1, oN2⟩, ⟨oT1, oT2⟩, ⟨oP1, oP2⟩, ⟨oW1, oW2⟩, ⟨oI1, oI2⟩, sepPN, rA, rN, rT, rW,
    rI, rP, LF, hLF, rF⟩ := ar
  apply ex_of_eq
  · rw [execBlock_acc]
    mxi_run [gather0B, hr10, hr12, mulx4xi.sub3_add, mulx4xi.movdqa_eval, mulx4xi.ofNat_add_mul8, Nat.reduceMul]
    rfl
  · simp only [mulx4xi.gather0BTrace, mulx4xi.gatherQ, wa, List.cons_append, List.nil_append, Nat.add_assoc, Nat.reduceAdd,
      ofNat_zero]
  · repeat' apply And.intro
    all_goals try refine FrameX.mk (fun r hr => ?_) ?_ ?_ rfl
    all_goals try simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    all_goals simp (config := { maxSteps := 4000000 }) only [gpr_setReg, mem_setReg, wr_setReg, xmm_setReg,
        others_setReg, gpr_arithFlags, mem_arithFlags, wr_arithFlags, xmm_arithFlags, others_arithFlags, gpr_setFlags,
        mem_setFlags, wr_setFlags, xmm_setFlags, others_setFlags, gpr_setMem, mem_setMem, wr_setMem, xmm_setMem,
        others_setMem, gpr_setXmm, mem_setXmm, wr_setXmm, xmm_setXmm, others_setXmm, reduceCtorEq, ↓reduceIte,
        gsel0o, mulx4xi.rowR, mulx4xi.maskK, mulx4xi.maskK0, wa, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul, Nat.add_zero, Nat.zero_add,
        Nat.reduceEqDiff, ofNat_zero, *]

/-! ## A later gather -/

/-- A later gather's reads of a quarter row, from word `r`, and of its masks, from word `q` of the frame. -/
def gatherQ4 (tp fp : Addr) (r q : Nat) : List Leak :=
  [.addr (wa tp r), .addr (wa tp (r + 2)), .addr (wa tp (r + 4)), .addr (wa tp (r + 6)), .addr (wa fp q),
   .addr (wa fp (q + 2)), .addr (wa fp (q + 4)), .addr (wa fp (q + 6))]

def gatherTrace (tp fp : Addr) (k i : Nat) : List Leak :=
  gatherQ4 tp fp (32 * i) (k + 11) ++ gatherQ4 tp fp (32 * i + 8) (k + 19) ++
    gatherQ4 tp fp (32 * i + 16) (k + 27) ++ gatherQ4 tp fp (32 * i + 24) (k + 35)

set_option maxHeartbeats 8000000 in
theorem gather_ok (s : S) (k i : Nat) (ap np tp rp argp fp : Addr) (ar : mulx4xi.MArr s k ap np tp rp argp fp)
    (hk : k < 2 ^ 29) (hk8 : 8 ≤ k) (hk0 : k % 8 = 0) (hi : i < k) (al : (fp.toNat + 8) % 16 = 0)
    (alT : tp.toNat % 16 = 0)
    (hr14 : s.vg.gpr .r14 = wa fp (k + 9)) (hr12 : s.vg.gpr .r12 = wa tp (32 * i + 16)) :
    ∃ s', execBlock I Rind.X86_64.Mul4xInternal.gather s = some (s', gatherTrace tp fp k i) ∧
      s'.vg.gpr .rbx = mulx4xi.gsel (mulx4xi.rowR s.vg.mem tp (32 * i)) (mulx4xi.maskK s.vg.mem fp k) ∧
      s'.vg.gpr .r12 = wa tp (32 * i + 48) ∧ s'.vg.mem = s.vg.mem ∧ FrameX s s' [.rbx, .rdx, .r12] := by
  obtain ⟨hfp, htp, ⟨oA1, oA2⟩, ⟨oN1, oN2⟩, ⟨oT1, oT2⟩, ⟨oP1, oP2⟩, ⟨oW1, oW2⟩, ⟨oI1, oI2⟩, sepPN, rA, rN, rT, rW,
    rI, rP, LF, hLF, rF⟩ := ar
  apply ex_of_eq
  · rw [execBlock_acc]
    mxi_run [Rind.X86_64.Mul4xInternal.gather, hr14, hr12, mulx4xi.sub_add_ofNat, mulx4xi.sub_add_mul8, mulx4xi.movdqa_eval,
      mulx4xi.ofNat_add_mul8, Nat.reduceMul, pxor_self, mulx4xi.por_zero]
    rfl
  · simp only [gatherTrace, gatherQ4, wa, List.cons_append, List.nil_append, List.append_assoc, Nat.add_assoc,
      Nat.reduceAdd]
  · repeat' apply And.intro
    all_goals try refine FrameX.mk (fun r hr => ?_) ?_ ?_ rfl
    all_goals try simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    all_goals simp (config := { maxSteps := 4000000 }) only [gpr_setReg, mem_setReg, wr_setReg, xmm_setReg,
        others_setReg, gpr_arithFlags, mem_arithFlags, wr_arithFlags, xmm_arithFlags, others_arithFlags, gpr_setFlags,
        mem_setFlags, wr_setFlags, xmm_setFlags, others_setFlags, gpr_setMem, mem_setMem, wr_setMem, xmm_setMem,
        others_setMem, gpr_setXmm, mem_setXmm, wr_setXmm, xmm_setXmm, others_setXmm, reduceCtorEq, ↓reduceIte,
        mulx4xi.gsel, mulx4xi.rowR, mulx4xi.maskK, wa, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul, Nat.add_zero, *]

end rind.x86_64.mul4xi
