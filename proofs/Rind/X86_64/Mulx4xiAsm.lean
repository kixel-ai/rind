module
public import Rind.X86_64.Mulx4xTail
public import Rind.X86_64.Mulx4xInternalSpec
public import Rind.X86_64.Mulx4xiGather
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.mul4x rind.x86_64.mulx4x

set_option linter.unusedSimpArgs false

namespace rind.x86_64.mulx4xi

theorem load32_of {g : VG.X86_64.State} {a : Addr} (h : InRegions (g.rd ++ g.wr) a 4) :
    g.load32 a = some (g.mem.readW a 32) := by
  simp [State.load32, h]

theorem neg8k (k : Nat) (hk : k < 2 ^ 29) (hk8 : 8 ≤ k) :
    0 - BitVec.ofNat 64 (18446744073709551616 - 8 * k) = BitVec.ofNat 64 (8 * k) := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem shl5_8k (k : Nat) (hk : k < 2 ^ 29) : BitVec.ofNat 64 (8 * k) <<< 5 = BitVec.ofNat 64 (256 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem shr10_256k (k : Nat) (hk : k < 2 ^ 29) : BitVec.ofNat 64 (256 * k) >>> 10 = BitVec.ofNat 64 (k / 4) := by
  rw [rind.x86_64.mul4x.ofNat_shr _ _ (by omega)]; congr 1; omega

section
variable (g : VG.X86_64.State)
@[simp] theorem syms_setReg (d : Reg) (v : BitVec 64) : (g.setReg d v).syms = g.syms := rfl
@[simp] theorem syms_setFlags (a b c d : Option Bool) : (g.setFlags a b c d).syms = g.syms := rfl
@[simp] theorem syms_arithFlags {w : Nat} (x : BitVec w) (c o : Bool) : (arithFlags g x c o).syms = g.syms := rfl
@[simp] theorem syms_setMem (m : Mem) : (setMem g m).syms = g.syms := rfl
@[simp] theorem syms_setXmm (d : XReg) (v : BitVec 128) : (g.setXmm d v).syms = g.syms := rfl
end

theorem aligned16 {a : Addr} (h : a.toNat % 16 = 0) : (a.toNat % 16 = 0) = True := eq_true h

theorem sext1 : (1 : BitVec 32).signExtend 64 = 1 := by decide

set_option hygiene false in
macro "mxi_disch" : tactic => `(tactic| no_recover first
  | decide
  | (try simp only [rd_setReg, wr_setReg, rd_arithFlags, wr_arithFlags, rd_setFlags, wr_setFlags, rd_setMem,
        wr_setMem, rd_setXmm, wr_setXmm]) <;>
     first
      | (refine inR (List.mem_append_right _ rF) ?_; simp only; bv_omega)
      | (refine inR rF ?_; simp only; bv_omega)
      | (refine inR rW ?_; simp only; bv_omega)
      | (refine inR rI ?_; simp only; bv_omega)
      | (refine inR rT ?_; simp only; bv_omega)
      | (refine inR rA ?_; simp only; bv_omega)
      | (refine inR rN ?_; simp only; bv_omega)
      | (unfold Apart; constructor <;> bv_omega)
      | (constructor <;> bv_omega)
      | bv_omega
      | omega)

syntax "mxi_run " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| mxi_run [$xs,*]) => `(tactic|
    simp (config := { maxSteps := 8000000 }) (disch := mxi_disch) only [$xs,*, execAcc_cons, execAcc_nil,
      load64_of, store64_of, load128_of, store128_of, load32_of, ↓exec_dec, Rind.X86_64.exec, Rind.X86_64.addrs,
      VG.X86_64.addrs, srcAddrs, VG.X86_64.exec, XOp.exec, execAlu, execAlu32, execMulx, execAdcx, execAdox,
      readSrc, readSrc32, Option.map_some, Option.bind_some, State.ea, Rind.X86_64.Mul4x.m, Rind.X86_64.Mul4x.mx,
      ofInt_lit, Int.reduceNeg, Int.reduceMod, Int.reduceToNat, Int.reducePow, ea_pos, ea_neg, disp_pos, ea_comb,
      ofNat_add_add, ofNat_sub_ofNat, BitVec.xor_self, BitVec.zero_add, BitVec.sub_self, BitVec.add_sub_cancel,
      BitVec.reduceSub, ↓ofInt_mul_toInt, VG.X86_64.State.setReg32, setWidth_zero32, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceDiv, Nat.reducePow, Nat.reduceMod, Nat.add_zero, ofNat_zero, BitVec.add_zero, add_zero', zero_add',
      signExtend_zero, signExtend_zero', ofNat_add_pos, readW_writeW_eq, readW_writeW_sep, readW_writeW_disj,
      Rind.X86_64.Mem.ea, Rind.X86_64.Mulx4xInternal.inc, sext1, aligned16, syms_setReg, syms_setFlags, syms_arithFlags,
      syms_setMem, syms_setXmm, gpr_setReg, mem_setReg,
      rd_setReg, wr_setReg, cf_setReg, of_setReg, gpr_arithFlags, mem_arithFlags, rd_arithFlags, wr_arithFlags,
      cf_arithFlags, of_arithFlags, gpr_setFlags, mem_setFlags, rd_setFlags, wr_setFlags, cf_setFlags, of_setFlags,
      gpr_setMem, mem_setMem, rd_setMem, wr_setMem, cf_setMem, of_setMem, gpr_setXmm, mem_setXmm, rd_setXmm,
      wr_setXmm, cf_setXmm, xmm_setXmm, xmm_setMem, xmm_setReg, xmm_arithFlags, xmm_setFlags, reduceCtorEq,
      ↓reduceIte, List.map_nil, List.map_cons, List.append_nil, List.nil_append, List.cons_append])

theorem sub_add_ofNat (n a c d : Nat) (h : c ≤ a + d) :
    BitVec.ofNat 64 (n + a) - BitVec.ofNat 64 c + BitVec.ofNat 64 d = BitVec.ofNat 64 (n + (a + d - c)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem tbl_end (tp : Addr) (k : Nat) :
    tp + BitVec.ofNat 64 (256 * k) * 1#64 + 16#64 * 8#64 = wa tp (32 * k + 16) := by
  simp only [wa]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem masks_at (fp : Addr) (k : Nat) (hk : 3 ≤ k ∧ k < 2 ^ 29) :
    fp + BitVec.ofNat 64 (8 * k) * 1#64 + 18446744073709551592#64 = wa fp (k - 3) := by
  simp only [wa, BitVec.mul_one]
  bv_omega

theorem ofNat_add_mul8 (n a : Nat) :
    BitVec.ofNat 64 n + BitVec.ofNat 64 a * 8#64 = BitVec.ofNat 64 (n + 8 * a) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

theorem sub3_add (k c : Nat) (hk : 3 ≤ k ∧ 3 ≤ c) : k - 3 + c = k + (c - 3) := by omega

theorem sub_add_mul8 (n a c b : Nat) (h : c ≤ a + 8 * b) :
    BitVec.ofNat 64 (n + a) - BitVec.ofNat 64 c + BitVec.ofNat 64 b * 8#64 = BitVec.ofNat 64 (n + (a + 8 * b - c)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem pxor_self (x : BitVec 128) : XBinOp.eval .pxor x x = 0 := BitVec.xor_self

theorem por_zero (x : BitVec 128) : XBinOp.eval .por 0 x = x := BitVec.zero_or

@[simp] theorem movdqa_eval (a b : BitVec 128) : XBinOp.eval .movdqa a b = b := rfl

def setupTrace (fp argp incA : Addr) : List Leak :=
  [.addr (wa fp 1), .addr (wa argp 1), .addr (wa fp 3), .addr (wa fp 4), .addr (wa fp 8), .addr incA,
   .addr (wa incA 2)]

/-- The power broadcast to the four lanes. -/
def bcast (M : Mem) (argp : Addr) : BitVec 128 := shufDwords ((M.readW (wa argp 1) 32).setWidth 128) 0

set_option maxHeartbeats 8000000 in
theorem setup_ok (s : S) (k : Nat) (ap np tp rp argp fp incA : Addr) (ar : mulx4xi.MArr s k ap np tp rp argp fp)
    (hk : k < 2 ^ 29) (hk8 : 8 ≤ k)
    (hrsp : s.vg.gpr .rsp = fp) (hr9 : s.vg.gpr .r9 = BitVec.ofNat 64 (2 ^ 64 - 8 * k))
    (hrdx : s.vg.gpr .rdx = tp) (hrax : s.vg.gpr .rax = argp) (hrdi : s.vg.gpr .rdi = rp)
    (hinc : s.vg.syms Rind.X86_64.Mulx4xInternal.incName = incA) (alI : incA.toNat % 16 = 0) :
    ∃ s', execBlock I Rind.X86_64.Mulx4xInternal.setup s = some (s', setupTrace fp argp incA) ∧
      s'.vg.xmm .xmm0 = s.vg.mem.readW incA 128 ∧ s'.vg.xmm .xmm1 = s.vg.mem.readW (wa incA 2) 128 ∧
      s'.vg.xmm .xmm5 = bcast s.vg.mem argp ∧ s'.vg.gpr .r10 = wa fp (k - 3) ∧ s'.vg.gpr .rdi = wa tp 16 ∧
      s'.vg.gpr .rax = incA ∧
      s'.vg.mem = (((s.vg.mem.writeW (wa fp 1) (BitVec.ofNat 64 (2 ^ 64 - 8 * k))).writeW (wa fp 3)
        (wa tp (32 * k + 16))).writeW (wa fp 4) (BitVec.ofNat 64 (k / 4) - 1)).writeW (wa fp 8) rp ∧
      FrameX s s' [.rax, .rdi, .r9, .r10, .r13] := by
  obtain ⟨hfp, htp, ⟨oA1, oA2⟩, ⟨oN1, oN2⟩, ⟨oT1, oT2⟩, ⟨oP1, oP2⟩, ⟨oW1, oW2⟩, ⟨oI1, oI2⟩, sepPN, rA, rN, rT, rW,
    rI, rP, LF, hLF, rF⟩ := ar
  rw [hinc] at oI1 oI2 rI
  apply ex_of_eq
  · rw [execBlock_acc]
    mxi_run [Rind.X86_64.Mulx4xInternal.setup, hrsp, hr9, hrdx, hrax, hrdi, hinc, alI, execShift, neg8k k hk hk8,
      shl5_8k k hk, shr10_256k k hk, Nat.reduceLeDiff, Nat.reduceEqDiff, and_self, tbl_end, masks_at]
    rfl
  · rfl
  · repeat' apply And.intro
    all_goals try refine FrameX.mk (fun r hr => ?_) ?_ ?_ rfl
    all_goals try simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    all_goals try simp (config := { maxSteps := 4000000 }) only [gpr_setReg, mem_setReg, wr_setReg, xmm_setReg,
        others_setReg, gpr_arithFlags, mem_arithFlags, wr_arithFlags, xmm_arithFlags, others_arithFlags, gpr_setFlags,
        mem_setFlags, wr_setFlags, xmm_setFlags, others_setFlags, gpr_setMem, mem_setMem, wr_setMem, xmm_setMem,
        others_setMem, gpr_setXmm, mem_setXmm, wr_setXmm, xmm_setXmm, others_setXmm, reduceCtorEq, ↓reduceIte,
        bcast, Nat.reducePow, *]
    all_goals with_reducible rfl

section
open Rind.X86_64.Mul4x

/-- `gather0`'s masks: the lanes, compared with the power, all but the last stored. -/
def gather0A : List Rind.X86_64.Instr :=
  [.vg (.xop (.bin .movdqa .xmm4 .xmm1)),
   .vg (.xop (.bin .movdqa .xmm2 .xmm1)),
   .vg (.xop (.bin .paddd .xmm1 .xmm0)),
   .vg (.xop (.bin .pcmpeqd .xmm0 .xmm5)),
   .vg (.xop (.bin .movdqa .xmm3 .xmm4)),
   .vg (.xop (.bin .paddd .xmm2 .xmm1)),
   .vg (.xop (.bin .pcmpeqd .xmm1 .xmm5)),
   .movdqaStore (m .r10 112) .xmm0,
   .vg (.xop (.bin .movdqa .xmm0 .xmm4)),
   .vg (.xop (.bin .paddd .xmm3 .xmm2)),
   .vg (.xop (.bin .pcmpeqd .xmm2 .xmm5)),
   .movdqaStore (m .r10 128) .xmm1,
   .vg (.xop (.bin .movdqa .xmm1 .xmm4)),
   .vg (.xop (.bin .paddd .xmm0 .xmm3)),
   .vg (.xop (.bin .pcmpeqd .xmm3 .xmm5)),
   .movdqaStore (m .r10 144) .xmm2,
   .vg (.xop (.bin .movdqa .xmm2 .xmm4)),
   .vg (.xop (.bin .paddd .xmm1 .xmm0)),
   .vg (.xop (.bin .pcmpeqd .xmm0 .xmm5)),
   .movdqaStore (m .r10 160) .xmm3,
   .vg (.xop (.bin .movdqa .xmm3 .xmm4)),
   .vg (.xop (.bin .paddd .xmm2 .xmm1)),
   .vg (.xop (.bin .pcmpeqd .xmm1 .xmm5)),
   .movdqaStore (m .r10 176) .xmm0,
   .vg (.xop (.bin .movdqa .xmm0 .xmm4)),
   .vg (.xop (.bin .paddd .xmm3 .xmm2)),
   .vg (.xop (.bin .pcmpeqd .xmm2 .xmm5)),
   .movdqaStore (m .r10 192) .xmm1,
   .vg (.xop (.bin .movdqa .xmm1 .xmm4)),
   .vg (.xop (.bin .paddd .xmm0 .xmm3)),
   .vg (.xop (.bin .pcmpeqd .xmm3 .xmm5)),
   .movdqaStore (m .r10 208) .xmm2,
   .vg (.xop (.bin .movdqa .xmm2 .xmm4)),
   .vg (.xop (.bin .paddd .xmm1 .xmm0)),
   .vg (.xop (.bin .pcmpeqd .xmm0 .xmm5)),
   .movdqaStore (m .r10 224) .xmm3,
   .vg (.xop (.bin .movdqa .xmm3 .xmm4)),
   .vg (.xop (.bin .paddd .xmm2 .xmm1)),
   .vg (.xop (.bin .pcmpeqd .xmm1 .xmm5)),
   .movdqaStore (m .r10 240) .xmm0,
   .vg (.xop (.bin .movdqa .xmm0 .xmm4)),
   .vg (.xop (.bin .paddd .xmm3 .xmm2)),
   .vg (.xop (.bin .pcmpeqd .xmm2 .xmm5)),
   .movdqaStore (m .r10 256) .xmm1,
   .vg (.xop (.bin .movdqa .xmm1 .xmm4)),
   .vg (.xop (.bin .paddd .xmm0 .xmm3)),
   .vg (.xop (.bin .pcmpeqd .xmm3 .xmm5)),
   .movdqaStore (m .r10 272) .xmm2,
   .vg (.xop (.bin .movdqa .xmm2 .xmm4)),
   .vg (.xop (.bin .paddd .xmm1 .xmm0)),
   .vg (.xop (.bin .pcmpeqd .xmm0 .xmm5)),
   .movdqaStore (m .r10 288) .xmm3,
   .vg (.xop (.bin .movdqa .xmm3 .xmm4)),
   .vg (.xop (.bin .paddd .xmm2 .xmm1)),
   .vg (.xop (.bin .pcmpeqd .xmm1 .xmm5)),
   .movdqaStore (m .r10 304) .xmm0,
   .vg (.xop (.bin .paddd .xmm3 .xmm2)),
   .vg (.xop (.bin .pcmpeqd .xmm2 .xmm5)),
   .movdqaStore (m .r10 320) .xmm1,
   .vg (.xop (.bin .pcmpeqd .xmm3 .xmm5)),
   .movdqaStore (m .r10 336) .xmm2]

/-- `gather0`'s selection of the first row's entry by the masks. -/
def gather0B : List Rind.X86_64.Instr :=
  [.xload .pand .xmm0 (.op (m .rdi 64)),
   .xload .pand .xmm1 (.op (m .rdi 80)),
   .xload .pand .xmm2 (.op (m .rdi 96)),
   .movdqaStore (m .r10 352) .xmm3,
   .xload .pand .xmm3 (.op (m .rdi 112)),
   .vg (.xop (.bin .por .xmm0 .xmm2)),
   .vg (.xop (.bin .por .xmm1 .xmm3)),
   .movdqaLoad .xmm4 (m .rdi (-128)),
   .movdqaLoad .xmm5 (m .rdi (-112)),
   .movdqaLoad .xmm2 (m .rdi (-96)),
   .xload .pand .xmm4 (.op (m .r10 112)),
   .movdqaLoad .xmm3 (m .rdi (-80)),
   .xload .pand .xmm5 (.op (m .r10 128)),
   .vg (.xop (.bin .por .xmm0 .xmm4)),
   .xload .pand .xmm2 (.op (m .r10 144)),
   .vg (.xop (.bin .por .xmm1 .xmm5)),
   .xload .pand .xmm3 (.op (m .r10 160)),
   .vg (.xop (.bin .por .xmm0 .xmm2)),
   .vg (.xop (.bin .por .xmm1 .xmm3)),
   .movdqaLoad .xmm4 (m .rdi (-64)),
   .movdqaLoad .xmm5 (m .rdi (-48)),
   .movdqaLoad .xmm2 (m .rdi (-32)),
   .xload .pand .xmm4 (.op (m .r10 176)),
   .movdqaLoad .xmm3 (m .rdi (-16)),
   .xload .pand .xmm5 (.op (m .r10 192)),
   .vg (.xop (.bin .por .xmm0 .xmm4)),
   .xload .pand .xmm2 (.op (m .r10 208)),
   .vg (.xop (.bin .por .xmm1 .xmm5)),
   .xload .pand .xmm3 (.op (m .r10 224)),
   .vg (.xop (.bin .por .xmm0 .xmm2)),
   .vg (.xop (.bin .por .xmm1 .xmm3)),
   .movdqaLoad .xmm4 (m .rdi 0),
   .movdqaLoad .xmm5 (m .rdi 16),
   .movdqaLoad .xmm2 (m .rdi 32),
   .xload .pand .xmm4 (.op (m .r10 240)),
   .movdqaLoad .xmm3 (m .rdi 48),
   .xload .pand .xmm5 (.op (m .r10 256)),
   .vg (.xop (.bin .por .xmm0 .xmm4)),
   .xload .pand .xmm2 (.op (m .r10 272)),
   .vg (.xop (.bin .por .xmm1 .xmm5)),
   .xload .pand .xmm3 (.op (m .r10 288)),
   .vg (.xop (.bin .por .xmm0 .xmm2)),
   .vg (.xop (.bin .por .xmm1 .xmm3)),
   .vg (.xop (.bin .pxor .xmm0 .xmm1)),
   .vg (.xop (.pshufd .xmm1 .xmm0 78)),
   .vg (.xop (.bin .por .xmm0 .xmm1)),
   .lea .rdi (m .rdi 256),
   .vg (.movqR .rdx .xmm0)]

theorem gather0_split : Rind.X86_64.Mulx4xInternal.gather0 = gather0A ++ gather0B := rfl

end

/-- The first `n` masks stored from word `k + 11` of the frame. -/
def writeMasks (M : Mem) (fp : Addr) (k : Nat) (K : Nat → BitVec 128) : Nat → Mem
  | 0 => M
  | n + 1 => (writeMasks M fp k K n).writeW (wa fp (k + 11 + 2 * n)) (K n)

def gather0ATrace (fp : Addr) (k : Nat) : List Leak :=
  [.addr (wa fp (k + 11)), .addr (wa fp (k + 13)), .addr (wa fp (k + 15)), .addr (wa fp (k + 17)),
   .addr (wa fp (k + 19)), .addr (wa fp (k + 21)), .addr (wa fp (k + 23)), .addr (wa fp (k + 25)),
   .addr (wa fp (k + 27)), .addr (wa fp (k + 29)), .addr (wa fp (k + 31)), .addr (wa fp (k + 33)),
   .addr (wa fp (k + 35)), .addr (wa fp (k + 37)), .addr (wa fp (k + 39))]

set_option maxHeartbeats 8000000 in
theorem gather0A_ok (s : S) (k : Nat) (ap np tp rp argp fp : Addr) (ar : mulx4xi.MArr s k ap np tp rp argp fp)
    (hk : k < 2 ^ 29) (hk8 : 8 ≤ k) (hk0 : k % 8 = 0) (al : (fp.toNat + 8) % 16 = 0)
    (hr10 : s.vg.gpr .r10 = wa fp (k - 3)) :
    let K := mask (s.vg.xmm .xmm0) (s.vg.xmm .xmm1) (s.vg.xmm .xmm5)
    ∃ s', execBlock I gather0A s = some (s', gather0ATrace fp k) ∧
      s'.vg.xmm .xmm0 = K 12 ∧ s'.vg.xmm .xmm1 = K 13 ∧ s'.vg.xmm .xmm2 = K 14 ∧ s'.vg.xmm .xmm3 = K 15 ∧
      s'.vg.mem = writeMasks s.vg.mem fp k K 15 ∧ FrameX s s' [] := by
  obtain ⟨hfp, htp, ⟨oA1, oA2⟩, ⟨oN1, oN2⟩, ⟨oT1, oT2⟩, ⟨oP1, oP2⟩, ⟨oW1, oW2⟩, ⟨oI1, oI2⟩, sepPN, rA, rN, rT, rW,
    rI, rP, LF, hLF, rF⟩ := ar
  intro K
  apply ex_of_eq
  · rw [execBlock_acc]
    mxi_run [gather0A, hr10, sub3_add, movdqa_eval, ofNat_add_mul8, Nat.reduceMul]
    rfl
  · rfl
  · repeat' apply And.intro
    all_goals try refine FrameX.mk (fun r hr => ?_) ?_ ?_ rfl
    all_goals try simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    all_goals try simp (config := { maxSteps := 4000000 }) only [gpr_setReg, mem_setReg, wr_setReg, xmm_setReg,
        others_setReg, gpr_arithFlags, mem_arithFlags, wr_arithFlags, xmm_arithFlags, others_arithFlags, gpr_setFlags,
        mem_setFlags, wr_setFlags, xmm_setFlags, others_setFlags, gpr_setMem, mem_setMem, wr_setMem, xmm_setMem,
        others_setMem, gpr_setXmm, mem_setXmm, wr_setXmm, xmm_setXmm, others_setXmm, reduceCtorEq, ↓reduceIte,
        K, mask, lanes, writeMasks, Nat.reduceMul, Nat.reduceAdd, Nat.add_assoc]
    all_goals with_reducible rfl

/-- A row's 16-byte pairs of entries, from word `r` of the table. -/
def rowR (M : Mem) (tp : Addr) (r : Nat) (m : Nat) : BitVec 128 := M.readW (wa tp (r + 2 * m)) 128

/-- The stored masks. -/
def maskK (M : Mem) (fp : Addr) (k : Nat) (m : Nat) : BitVec 128 := M.readW (wa fp (k + 11 + 2 * m)) 128

/-- A later gather's reads of half a row, from word `r`, and of its masks, from word `q` of the frame. -/
def gatherQ (tp fp : Addr) (r q : Nat) : List Leak :=
  [.addr (wa tp r), .addr (wa tp (r + 2)), .addr (wa tp (r + 4)), .addr (wa fp q), .addr (wa tp (r + 6)),
   .addr (wa fp (q + 2)), .addr (wa fp (q + 4)), .addr (wa fp (q + 6)), .addr (wa tp (r + 8)),
   .addr (wa tp (r + 10)), .addr (wa tp (r + 12)), .addr (wa fp (q + 8)), .addr (wa tp (r + 14)),
   .addr (wa fp (q + 10)), .addr (wa fp (q + 12)), .addr (wa fp (q + 14))]

def gatherTrace (tp fp : Addr) (k i : Nat) : List Leak := gatherQ tp fp (32 * i) (k + 11) ++
  gatherQ tp fp (32 * i + 16) (k + 27)

/-- The first gather's masks: the last four in registers, the rest stored. -/
def maskK0 (M : Mem) (fp : Addr) (k : Nat) (x0 x1 x2 x3 : BitVec 128) (m : Nat) : BitVec 128 :=
  if m = 12 then x0 else if m = 13 then x1 else if m = 14 then x2 else if m = 15 then x3 else maskK M fp k m

def gather0BTrace (tp fp : Addr) (k : Nat) : List Leak :=
  [.addr (wa tp 24), .addr (wa tp 26), .addr (wa tp 28), .addr (wa fp (k + 41)), .addr (wa tp 30)] ++
  gatherQ tp fp 0 (k + 11) ++
  [.addr (wa tp 16), .addr (wa tp 18), .addr (wa tp 20), .addr (wa fp (k + 27)), .addr (wa tp 22),
   .addr (wa fp (k + 29)), .addr (wa fp (k + 31)), .addr (wa fp (k + 33))]

set_option maxHeartbeats 8000000 in
theorem gather0B_ok (s : S) (k : Nat) (ap np tp rp argp fp : Addr) (ar : mulx4xi.MArr s k ap np tp rp argp fp)
    (hk : k < 2 ^ 29) (hk8 : 8 ≤ k) (hk0 : k % 8 = 0) (al : (fp.toNat + 8) % 16 = 0) (alT : tp.toNat % 16 = 0)
    (hr10 : s.vg.gpr .r10 = wa fp (k - 3)) (hrdi : s.vg.gpr .rdi = wa tp 16) :
    ∃ s', execBlock I gather0B s = some (s', gather0BTrace tp fp k) ∧
      s'.vg.gpr .rdx = gsel0 (rowR s.vg.mem tp 0) (maskK0 s.vg.mem fp k (s.vg.xmm .xmm0) (s.vg.xmm .xmm1)
        (s.vg.xmm .xmm2) (s.vg.xmm .xmm3)) ∧
      s'.vg.gpr .rdi = wa tp 48 ∧ s'.vg.mem = s.vg.mem.writeW (wa fp (k + 41)) (s.vg.xmm .xmm3) ∧
      FrameX s s' [.rdx, .rdi] := by
  obtain ⟨hfp, htp, ⟨oA1, oA2⟩, ⟨oN1, oN2⟩, ⟨oT1, oT2⟩, ⟨oP1, oP2⟩, ⟨oW1, oW2⟩, ⟨oI1, oI2⟩, sepPN, rA, rN, rT, rW,
    rI, rP, LF, hLF, rF⟩ := ar
  apply ex_of_eq
  · rw [execBlock_acc]
    mxi_run [gather0B, hr10, hrdi, sub3_add, movdqa_eval, ofNat_add_mul8, Nat.reduceMul]
    rfl
  · simp only [gather0BTrace, gatherQ, wa, List.cons_append, List.nil_append, Nat.add_assoc, Nat.reduceAdd,
      ofNat_zero]
  · repeat' apply And.intro
    all_goals try refine FrameX.mk (fun r hr => ?_) ?_ ?_ rfl
    all_goals try simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    all_goals try simp (config := { maxSteps := 4000000 }) only [gpr_setReg, mem_setReg, wr_setReg, xmm_setReg,
        others_setReg, gpr_arithFlags, mem_arithFlags, wr_arithFlags, xmm_arithFlags, others_arithFlags, gpr_setFlags,
        mem_setFlags, wr_setFlags, xmm_setFlags, others_setFlags, gpr_setMem, mem_setMem, wr_setMem, xmm_setMem,
        others_setMem, gpr_setXmm, mem_setXmm, wr_setXmm, xmm_setXmm, others_setXmm, reduceCtorEq, ↓reduceIte,
        gsel0, rowR, maskK, maskK0, wa, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul, Nat.add_zero, Nat.zero_add,
        Nat.reduceEqDiff, ofNat_zero, *]
    all_goals with_reducible rfl

set_option maxHeartbeats 8000000 in
theorem gather_ok (s : S) (k i : Nat) (ap np tp rp argp fp : Addr) (ar : mulx4xi.MArr s k ap np tp rp argp fp)
    (hk : k < 2 ^ 29) (hk8 : 8 ≤ k) (hk0 : k % 8 = 0) (hi : i < k) (al : (fp.toNat + 8) % 16 = 0)
    (alT : tp.toNat % 16 = 0)
    (hrbx : s.vg.gpr .rbx = wa fp (k + 9)) (hrdi : s.vg.gpr .rdi = wa tp (32 * i + 16)) :
    ∃ s', execBlock I Rind.X86_64.Mulx4xInternal.gather s = some (s', gatherTrace tp fp k i) ∧
      s'.vg.gpr .rdx = gsel (rowR s.vg.mem tp (32 * i)) (maskK s.vg.mem fp k) ∧
      s'.vg.gpr .rdi = wa tp (32 * i + 48) ∧ s'.vg.mem = s.vg.mem ∧ FrameX s s' [.rdx, .rdi, .r10] := by
  obtain ⟨hfp, htp, ⟨oA1, oA2⟩, ⟨oN1, oN2⟩, ⟨oT1, oT2⟩, ⟨oP1, oP2⟩, ⟨oW1, oW2⟩, ⟨oI1, oI2⟩, sepPN, rA, rN, rT, rW,
    rI, rP, LF, hLF, rF⟩ := ar
  apply ex_of_eq
  · rw [execBlock_acc]
    mxi_run [Rind.X86_64.Mulx4xInternal.gather, hrbx, hrdi, sub_add_ofNat, sub_add_mul8, movdqa_eval,
      ofNat_add_mul8, Nat.reduceMul, pxor_self, por_zero]
    rfl
  · simp only [gatherTrace, gatherQ, wa, List.cons_append, List.nil_append, Nat.add_assoc, Nat.reduceAdd]
  · repeat' apply And.intro
    all_goals try refine FrameX.mk (fun r hr => ?_) ?_ ?_ rfl
    all_goals try simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    all_goals try simp (config := { maxSteps := 4000000 }) only [gpr_setReg, mem_setReg, wr_setReg, xmm_setReg,
        others_setReg, gpr_arithFlags, mem_arithFlags, wr_arithFlags, xmm_arithFlags, others_arithFlags, gpr_setFlags,
        mem_setFlags, wr_setFlags, xmm_setFlags, others_setFlags, gpr_setMem, mem_setMem, wr_setMem, xmm_setMem,
        others_setMem, gpr_setXmm, mem_setXmm, wr_setXmm, xmm_setXmm, others_setXmm, reduceCtorEq, ↓reduceIte,
        gsel, rowR, maskK, wa, Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul, Nat.add_zero, *]
    all_goals with_reducible rfl

end rind.x86_64.mulx4xi
