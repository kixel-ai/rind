module
public import Rind.X86_64.Mul4xiAsm
public import Rind.X86_64.Mulx4xiMul
public import Rind.X86_64.Mul4xModel
@[expose] public section

/-! # bn_mul4x_internal's passes' blocks, run

Each block computes `bn_mul4x_mont`'s words (`step0`, `step`, `top0`, `top`, from `Mul4xModel`), on `t` at the
frame's word 9. The routine walks `t` with `r14` and `n` with `rcx`, and reads `a` as `rsi + r15`, `rsi` past `a`'s
end and `r15` a negative offset; an outer pass's `inner` stores the word the block before left in `rdi`, keeping
its own last word there, and a pass's top bit stays in `rdi` until the next pass stores it over `t`'s top word. -/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.mul4x rind.x86_64.mulx4x rind.x86_64.mulx4xi

set_option linter.unusedSimpArgs false

namespace rind.x86_64.mul4xi

theorem sext32 : (32 : BitVec 32).signExtend 64 = 32 := by decide

theorem neg8k' (k : Nat) (hk : k < 2 ^ 29) :
    0 - BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 (18446744073709551616 - 8 * k) := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem neg8k_32 (k : Nat) (hk : k < 2 ^ 29) (hk8 : 8 ≤ k) :
    BitVec.ofNat 64 (18446744073709551616 - 8 * k) + 4#64 * 8#64 = BitVec.ofNat 64 (18446744073709551616 - 8 * (k - 4)) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega

theorem lea_end (p : Addr) (k : Nat) : p + BitVec.ofNat 64 (8 * k) * 1#64 = wa p k := by
  simp only [wa]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

set_option hygiene false in
/-- `mxi_disch`, seeing through `mul` and `imul`. -/
macro "m4i_disch" : tactic => `(tactic| no_recover first
  | decide
  | word_apart
  | (try simp only [rd_setReg, wr_setReg, rd_arithFlags, wr_arithFlags, rd_setFlags, wr_setFlags, rd_setMem,
        wr_setMem, rd_setXmm, wr_setXmm, rd_execMul, wr_execMul, rd_execImul, wr_execImul]) <;>
     first
      | word_region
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

/-- `mxi_run`, through `mul` and `imul`. -/
syntax "m4i_run " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| m4i_run [$xs,*]) => `(tactic|
    simp (config := { maxSteps := 8000000 }) (disch := m4i_disch) only [$xs,*, execAcc_cons, execAcc_nil,
      load64_of, store64_of, ↓exec_dec, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.addrs, srcAddrs,
      VG.X86_64.exec, execAlu, readSrc, Option.map_some, Option.bind_some, decide_carry, decide_carry', State.ea,
      Rind.X86_64.Mul4x.m, Rind.X86_64.Mul4x.mx, ofInt_lit, Int.reduceNeg, Int.reduceMod, Int.reduceToNat,
      Int.reducePow, ea_pos, ea_neg, disp_pos, ea_comb, ofNat_add_add, ofNat_sub_ofNat, BitVec.xor_self,
      BitVec.zero_add, BitVec.sub_self, BitVec.add_sub_cancel, BitVec.reduceSub, ↓ofInt_mul_toInt, Nat.reduceAdd,
      Nat.reduceSub, Nat.reduceDiv, Nat.reducePow, Nat.reduceMod, Nat.add_zero, ofNat_zero, BitVec.add_zero,
      add_zero', zero_add', signExtend_zero, signExtend_zero', ofNat_add_pos, readW_writeW_eq, readW_writeW_sep,
      readW_writeW_disj, Rind.X86_64.Mem.ea, syms_setReg, syms_setFlags, syms_arithFlags, syms_setMem,
      gpr_setReg, mem_setReg, rd_setReg, wr_setReg, cf_setReg, of_setReg, gpr_arithFlags, mem_arithFlags,
      rd_arithFlags, wr_arithFlags, cf_arithFlags, of_arithFlags, gpr_setFlags, mem_setFlags, rd_setFlags,
      wr_setFlags, cf_setFlags, of_setFlags, gpr_setMem, mem_setMem, rd_setMem, wr_setMem, cf_setMem, of_setMem,
      gpr_execMul, mem_execMul, rd_execMul, wr_execMul, cf_execMul, gpr_execImul, mem_execImul, rd_execImul,
      wr_execImul, reduceCtorEq, ↓reduceIte, List.map_nil, List.map_cons, List.append_nil, List.nil_append,
      List.cons_append])

/-- Runs a block, matches its trace, and reads the registers, flags, and memory it leaves, leaving what `rfl` does
not close. -/
syntax "m4i_block " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| m4i_block [$xs,*]) => `(tactic| (
    apply ex_of_eq
    · rw [execBlock_acc]
      m4i_run [$xs,*]
      rfl
    · rfl
    · repeat' apply And.intro
      all_goals try refine Frame.mk (fun r hr => ?_) ?_ ?_ ?_ rfl
      all_goals try simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      all_goals try simp (config := { maxSteps := 4000000 }) only [gpr_setReg, mem_setReg, wr_setReg, xmm_setReg,
        others_setReg, gpr_arithFlags, mem_arithFlags, wr_arithFlags, xmm_arithFlags, others_arithFlags, gpr_setFlags,
        mem_setFlags, wr_setFlags, xmm_setFlags, others_setFlags, gpr_setMem, mem_setMem, wr_setMem, xmm_setMem,
        others_setMem, gpr_execMul, mem_execMul, wr_execMul, xmm_execMul, others_execMul, gpr_execImul,
        mem_execImul, wr_execImul, xmm_execImul, others_execImul, cf_arithFlags, cf_setReg, cf_setFlags, cf_setMem,
        cf_execMul, of_setReg, of_setFlags, of_arithFlags, of_setMem, zf_setReg, zf_setFlags, zf_arithFlags,
        zf_setMem, reduceCtorEq, ↓reduceIte, *]
      all_goals first
        | rfl
        | skip))

/-! ## The first pass -/

def body0Trace (ap np fp : Addr) : List Leak :=
  [.addr (wa fp 3), .addr (wa fp 8), .addr (wa fp 5), .addr ap, .addr np, .addr (wa ap 1), .addr (wa np 1),
   .addr (wa ap 2), .addr (wa fp 9)]

set_option maxHeartbeats 8000000 in
/-- Slots 3 and 8, `n0`, `a` past its end, and the first pass's first two words, as `bn_mul4x_mont`'s `body0`'s. -/
theorem body0_ok (s : S) (k : Nat) (ap np tp rp argp fp E n0' : BitVec 64) (a n : Nat → BitVec 64)
    (b : BitVec 64) (ar : mulx4xi.MArr s k ap np tp rp argp fp) (hk : k < 2 ^ 29) (hk8 : 8 ≤ k)
    (hrsi : s.vg.gpr .rsi = ap) (hrbx : s.vg.gpr .rbx = b) (hrcx : s.vg.gpr .rcx = np) (hrsp : s.vg.gpr .rsp = fp)
    (hrdi : s.vg.gpr .rdi = rp) (hr8 : s.vg.gpr .r8 = wa fp 5) (hr9 : s.vg.gpr .r9 = BitVec.ofNat 64 (8 * k))
    (hr13 : s.vg.gpr .r13 = E)
    (hA : ∀ i < k, s.vg.mem.readW (wa ap i) 64 = a i) (hN : ∀ i < k, s.vg.mem.readW (wa np i) 64 = n i)
    (hA0 : s.vg.mem.readW ap 64 = a 0) (hN0 : s.vg.mem.readW np 64 = n 0)
    (h5 : s.vg.mem.readW (wa fp 5) 64 = n0') :
    let A0 := (mulLo (a 0) b, mulHi (a 0) b)
    let q := n0' * A0.1
    let N0 := mac (n 0) q A0.1
    let w1 := step0 (a 1) (n 1) b q (A0.2, N0.2)
    ∃ s', execBlock I Rind.X86_64.Mul4xInternal.body0 s = some (s', body0Trace ap np fp) ∧
      s'.vg.gpr .r10 = w1.2.1 ∧ s'.vg.gpr .r13 = w1.2.2 ∧ s'.vg.gpr .rax = a 2 ∧ s'.vg.gpr .rdi = w1.1 ∧
      s'.vg.gpr .rsi = wa ap k ∧ s'.vg.gpr .r9 = BitVec.ofNat 64 (18446744073709551616 - 8 * k) ∧
      s'.vg.gpr .r15 = BitVec.ofNat 64 (18446744073709551616 - 8 * (k - 4)) ∧ s'.vg.gpr .rcx = wa np 4 ∧
      s'.vg.gpr .r14 = wa fp 9 ∧ s'.vg.gpr .rbx = b ∧ s'.vg.gpr .rbp = q ∧ s'.vg.gpr .r8 = n0' ∧
      s'.vg.mem = ((s.vg.mem.writeW (wa fp 3) E).writeW (wa fp 8) rp).writeW (wa fp 9) w1.1 ∧
      Frame s s' [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] := by
  obtain ⟨hfp, htp, ⟨oA1, oA2⟩, ⟨oN1, oN2⟩, ⟨oT1, oT2⟩, ⟨oP1, oP2⟩, ⟨oW1, oW2⟩, ⟨oI1, oI2⟩, sepPN, rA, rN, rT, rW,
    rI, rP, LF, hLF, rF⟩ := ar
  have F43 : fp.toNat + 8 * (k + 43) ≤ 2 ^ 64 := by omega
  have sA : ap.toNat + 8 * k ≤ fp.toNat ∨ fp.toNat + 8 * (k + 43) ≤ ap.toNat := by omega
  have sN : np.toNat + 8 * k ≤ fp.toNat ∨ fp.toNat + 8 * (k + 43) ≤ np.toNat := by omega
  intro A0 q N0 w1
  m4i_block [Rind.X86_64.Mul4xInternal.body0, hrsi, hrbx, hrcx, hrsp, hrdi, hr8, hr9, hr13, hA, hN, hA0, hN0, h5,
    lea_end, neg8k' k hk, wa_neg8k0 ap k hk, neg8k_32 k hk hk8]

def firstTrace (ap np fp : Addr) (j : Nat) : List Leak :=
  [.addr (wa np (j + 1)), .addr (wa ap (j + 2)), .addr (wa fp (j + 9)),
   .addr (wa np (j + 2)), .addr (wa ap (j + 3)), .addr (wa fp (j + 10)),
   .addr (wa np (j + 3)), .addr (wa ap (j + 4)), .addr (wa fp (j + 11)),
   .addr (wa np (j + 4)), .addr (wa ap (j + 5)), .addr (wa fp (j + 12))]

set_option maxHeartbeats 8000000 in
/-- Four words of the first pass, stored as they come. -/
theorem first_ok (s : S) (j k : Nat) (ap np tp rp argp fp b q cA cN x : BitVec 64) (a n : Nat → BitVec 64)
    (hjk : j + 7 ≤ k) (ar : mulx4xi.MArr s k ap np tp rp argp fp)
    (hrsi : s.vg.gpr .rsi = wa ap k) (hx : wa ap k + x * 1#64 = wa ap (j + 3))
    (hr15 : s.vg.gpr .r15 = x) (hrcx : s.vg.gpr .rcx = wa np (j + 3)) (hr14 : s.vg.gpr .r14 = wa fp (j + 8))
    (hrbx : s.vg.gpr .rbx = b) (hrbp : s.vg.gpr .rbp = q)
    (hr10 : s.vg.gpr .r10 = cA) (hr13 : s.vg.gpr .r13 = cN) (hrax : s.vg.gpr .rax = a (j + 1))
    (hA : ∀ i < k, s.vg.mem.readW (wa ap i) 64 = a i) (hN : ∀ i < k, s.vg.mem.readW (wa np i) 64 = n i) :
    let w0 := step0 (a (j + 1)) (n (j + 1)) b q (cA, cN)
    let w1 := step0 (a (j + 2)) (n (j + 2)) b q w0.2
    let w2 := step0 (a (j + 3)) (n (j + 3)) b q w1.2
    let w3 := step0 (a (j + 4)) (n (j + 4)) b q w2.2
    ∃ s', execBlock I Rind.X86_64.Mul4xInternal.first s = some (s', firstTrace ap np fp j) ∧
      s'.vg.gpr .r10 = w3.2.1 ∧ s'.vg.gpr .r13 = w3.2.2 ∧ s'.vg.gpr .rax = a (j + 5) ∧
      s'.vg.gpr .rdi = w3.1 ∧ s'.vg.gpr .rcx = wa np (j + 7) ∧ s'.vg.gpr .r14 = wa fp (j + 12) ∧
      s'.vg.gpr .r15 = x + 32 ∧ s'.vg.zf = some (x + 32 == 0) ∧
      s'.vg.mem = (((s.vg.mem.writeW (wa fp (j + 9)) w0.1).writeW (wa fp (j + 10)) w1.1).writeW
        (wa fp (j + 11)) w2.1).writeW (wa fp (j + 12)) w3.1 ∧
      Frame s s' [.rax, .rdx, .rdi, .rcx, .r10, .r11, .r13, .r14, .r15] := by
  obtain ⟨hfp, htp, ⟨oA1, oA2⟩, ⟨oN1, oN2⟩, ⟨oT1, oT2⟩, ⟨oP1, oP2⟩, ⟨oW1, oW2⟩, ⟨oI1, oI2⟩, sepPN, rA, rN, rT, rW,
    rI, rP, LF, hLF, rF⟩ := ar
  have F43 : fp.toNat + 8 * (k + 43) ≤ 2 ^ 64 := by omega
  have sA : ap.toNat + 8 * k ≤ fp.toNat ∨ fp.toNat + 8 * (k + 43) ≤ ap.toNat := by omega
  have sN : np.toNat + 8 * k ≤ fp.toNat ∨ fp.toNat + 8 * (k + 43) ≤ np.toNat := by omega
  intro w0 w1 w2 w3
  m4i_block [Rind.X86_64.Mul4xInternal.first, hrsi, hx, hr15, hrcx, hr14, hrbx, hrbp, hr10, hr13, hrax, hA, hN,
    sext32]

def firstTailTrace (ap np fp : Addr) (j : Nat) : List Leak :=
  [.addr (wa np (j + 1)), .addr (wa ap (j + 2)), .addr (wa fp (j + 9)), .addr (wa np (j + 2)), .addr ap,
   .addr (wa fp (j + 10)), .addr (wa fp (j + 11))]

set_option maxHeartbeats 8000000 in
/-- The first pass's last two words and its top word, its top bit left in `rdi`; `a[0]` loaded, and `n` rewound. -/
theorem firstTail_ok (s : S) (j k : Nat) (ap np tp rp argp fp b q cA cN X : BitVec 64) (a n : Nat → BitVec 64)
    (hjk : j + 3 = k) (hj : 5 ≤ j) (ar : mulx4xi.MArr s k ap np tp rp argp fp)
    (hrsi : s.vg.gpr .rsi = wa ap (j + 3)) (hr9 : s.vg.gpr .r9 = X) (hXa : wa ap (j + 3) + X * 1#64 = ap)
    (hXn : wa np (j + 3) + X * 1#64 = np)
    (hrcx : s.vg.gpr .rcx = wa np (j + 3)) (hr14 : s.vg.gpr .r14 = wa fp (j + 8))
    (hrbx : s.vg.gpr .rbx = b) (hrbp : s.vg.gpr .rbp = q)
    (hr10 : s.vg.gpr .r10 = cA) (hr13 : s.vg.gpr .r13 = cN) (hrax : s.vg.gpr .rax = a (j + 1))
    (hA : ∀ i < k, s.vg.mem.readW (wa ap i) 64 = a i) (hN : ∀ i < k, s.vg.mem.readW (wa np i) 64 = n i)
    (hA0 : s.vg.mem.readW ap 64 = a 0) :
    let w0 := step0 (a (j + 1)) (n (j + 1)) b q (cA, cN)
    let w1 := step0 (a (j + 2)) (n (j + 2)) b q w0.2
    ∃ s', execBlock I Rind.X86_64.Mul4xInternal.firstTail s = some (s', firstTailTrace ap np fp j) ∧
      s'.vg.gpr .rax = a 0 ∧ s'.vg.gpr .rdi = (top0 w1.2).2 ∧ s'.vg.gpr .r13 = (top0 w1.2).1 ∧
      s'.vg.gpr .rcx = np ∧ s'.vg.gpr .r14 = wa fp (j + 12) ∧
      s'.vg.mem = ((s.vg.mem.writeW (wa fp (j + 9)) w0.1).writeW (wa fp (j + 10)) w1.1).writeW
        (wa fp (j + 11)) (top0 w1.2).1 ∧
      Frame s s' [.rax, .rdx, .rdi, .rcx, .r10, .r11, .r13, .r14] := by
  obtain ⟨hfp, htp, ⟨oA1, oA2⟩, ⟨oN1, oN2⟩, ⟨oT1, oT2⟩, ⟨oP1, oP2⟩, ⟨oW1, oW2⟩, ⟨oI1, oI2⟩, sepPN, rA, rN, rT, rW,
    rI, rP, LF, hLF, rF⟩ := ar
  have F43 : fp.toNat + 8 * (k + 43) ≤ 2 ^ 64 := by omega
  have sA : ap.toNat + 8 * k ≤ fp.toNat ∨ fp.toNat + 8 * (k + 43) ≤ ap.toNat := by omega
  have sN : np.toNat + 8 * k ≤ fp.toNat ∨ fp.toNat + 8 * (k + 43) ≤ np.toNat := by omega
  intro w0 w1
  m4i_block [Rind.X86_64.Mul4xInternal.firstTail, hrsi, hr9, hXa, hXn, hrcx, hr14, hrbx, hrbp, hr10, hr13, hrax,
    hA, hN, hA0, decide_carry']

/-! ## The outer passes -/

def outerHeadTrace (ap np fp : Addr) (k : Nat) : List Leak :=
  [.addr (wa fp 9), .addr np, .addr (wa fp (k + 9)), .addr (wa ap 1), .addr (wa np 1), .addr (wa fp 10),
   .addr (wa ap 2)]

set_option maxHeartbeats 8000000 in
/-- The last pass's top bit stored over `t`'s top word, and an outer pass's first two words, as `bn_mul4x_mont`'s
`outerHead`'s, the second left in `rdi`. -/
theorem outerHead_ok (s : S) (k : Nat) (ap np tp rp argp fp n0' b Cw X T0 T1 : BitVec 64) (a n : Nat → BitVec 64)
    (ar : mulx4xi.MArr s k ap np tp rp argp fp) (hk8 : 8 ≤ k)
    (hrsi : s.vg.gpr .rsi = wa ap k) (hr9 : s.vg.gpr .r9 = X) (hXa : wa ap k + X * 1#64 = ap)
    (hXt : wa fp (k + 9) + X * 1#64 = wa fp 9)
    (hrcx : s.vg.gpr .rcx = np) (hr14 : s.vg.gpr .r14 = wa fp (k + 9)) (hrbx : s.vg.gpr .rbx = b)
    (hr8 : s.vg.gpr .r8 = n0') (hrax : s.vg.gpr .rax = a 0) (hrdi : s.vg.gpr .rdi = Cw)
    (hA : ∀ i < k, s.vg.mem.readW (wa ap i) 64 = a i) (hN : ∀ i < k, s.vg.mem.readW (wa np i) 64 = n i)
    (hN0 : s.vg.mem.readW np 64 = n 0)
    (hT0 : s.vg.mem.readW (wa fp 9) 64 = T0) (hT1 : s.vg.mem.readW (wa fp 10) 64 = T1) :
    let A0 := mac (a 0) b T0
    let q := n0' * A0.1
    let N0 := mac (n 0) q A0.1
    let w1 := step (a 1) (n 1) T1 b q (A0.2, N0.2)
    ∃ s', execBlock I Rind.X86_64.Mul4xInternal.outerHead s = some (s', outerHeadTrace ap np fp k) ∧
      s'.vg.gpr .r10 = w1.2.1 ∧ s'.vg.gpr .r13 = w1.2.2 ∧ s'.vg.gpr .rax = a 2 ∧ s'.vg.gpr .rdi = w1.1 ∧
      s'.vg.gpr .rbp = q ∧ s'.vg.gpr .r14 = wa fp 9 ∧ s'.vg.gpr .r15 = X + BitVec.ofNat 64 32 ∧
      s'.vg.gpr .rcx = wa np 4 ∧
      s'.vg.mem = s.vg.mem.writeW (wa fp (k + 9)) Cw ∧
      Frame s s' [.rax, .rcx, .rdx, .rdi, .rbp, .r10, .r11, .r13, .r14, .r15] := by
  obtain ⟨hfp, htp, ⟨oA1, oA2⟩, ⟨oN1, oN2⟩, ⟨oT1, oT2⟩, ⟨oP1, oP2⟩, ⟨oW1, oW2⟩, ⟨oI1, oI2⟩, sepPN, rA, rN, rT, rW,
    rI, rP, LF, hLF, rF⟩ := ar
  have F43 : fp.toNat + 8 * (k + 43) ≤ 2 ^ 64 := by omega
  have sA : ap.toNat + 8 * k ≤ fp.toNat ∨ fp.toNat + 8 * (k + 43) ≤ ap.toNat := by omega
  have sN : np.toNat + 8 * k ≤ fp.toNat ∨ fp.toNat + 8 * (k + 43) ≤ np.toNat := by omega
  intro A0 q N0 w1
  m4i_block [Rind.X86_64.Mul4xInternal.outerHead, hrsi, hr9, hXa, hXt, hrcx, hr14, hrbx, hr8, hrax, hrdi, hA, hN,
    hN0, hT0, hT1]

def innerTrace (ap np fp : Addr) (j : Nat) : List Leak :=
  [.addr (wa np (j + 1)), .addr (wa fp (j + 10)), .addr (wa ap (j + 2)), .addr (wa fp (j + 8)),
   .addr (wa np (j + 2)), .addr (wa fp (j + 11)), .addr (wa ap (j + 3)), .addr (wa fp (j + 9)),
   .addr (wa np (j + 3)), .addr (wa fp (j + 12)), .addr (wa ap (j + 4)), .addr (wa fp (j + 10)),
   .addr (wa np (j + 4)), .addr (wa fp (j + 13)), .addr (wa ap (j + 5)), .addr (wa fp (j + 11))]

set_option maxHeartbeats 8000000 in
/-- Four words of an outer pass, adding `t`'s: it stores the word `P` the block before left in `rdi` and the first
three of its own, and leaves the last in `rdi`. -/
theorem inner_ok (s : S) (j k : Nat) (ap np tp rp argp fp b q cA cN x P T1 T2 T3 T4 : BitVec 64)
    (a n : Nat → BitVec 64) (hjk : j + 7 ≤ k) (ar : mulx4xi.MArr s k ap np tp rp argp fp)
    (hrsi : s.vg.gpr .rsi = wa ap k) (hx : wa ap k + x * 1#64 = wa ap (j + 3))
    (hr15 : s.vg.gpr .r15 = x) (hrcx : s.vg.gpr .rcx = wa np (j + 3)) (hr14 : s.vg.gpr .r14 = wa fp (j + 8))
    (hrbx : s.vg.gpr .rbx = b) (hrbp : s.vg.gpr .rbp = q) (hrdi : s.vg.gpr .rdi = P)
    (hr10 : s.vg.gpr .r10 = cA) (hr13 : s.vg.gpr .r13 = cN) (hrax : s.vg.gpr .rax = a (j + 1))
    (hA : ∀ i < k, s.vg.mem.readW (wa ap i) 64 = a i) (hN : ∀ i < k, s.vg.mem.readW (wa np i) 64 = n i)
    (hT1 : s.vg.mem.readW (wa fp (j + 10)) 64 = T1) (hT2 : s.vg.mem.readW (wa fp (j + 11)) 64 = T2)
    (hT3 : s.vg.mem.readW (wa fp (j + 12)) 64 = T3) (hT4 : s.vg.mem.readW (wa fp (j + 13)) 64 = T4) :
    let w0 := step (a (j + 1)) (n (j + 1)) T1 b q (cA, cN)
    let w1 := step (a (j + 2)) (n (j + 2)) T2 b q w0.2
    let w2 := step (a (j + 3)) (n (j + 3)) T3 b q w1.2
    let w3 := step (a (j + 4)) (n (j + 4)) T4 b q w2.2
    ∃ s', execBlock I Rind.X86_64.Mul4xInternal.inner s = some (s', innerTrace ap np fp j) ∧
      s'.vg.gpr .r10 = w3.2.1 ∧ s'.vg.gpr .r13 = w3.2.2 ∧ s'.vg.gpr .rax = a (j + 5) ∧
      s'.vg.gpr .rdi = w3.1 ∧ s'.vg.gpr .rcx = wa np (j + 7) ∧ s'.vg.gpr .r14 = wa fp (j + 12) ∧
      s'.vg.gpr .r15 = x + 32 ∧ s'.vg.zf = some (x + 32 == 0) ∧
      s'.vg.mem = (((s.vg.mem.writeW (wa fp (j + 8)) P).writeW (wa fp (j + 9)) w0.1).writeW
        (wa fp (j + 10)) w1.1).writeW (wa fp (j + 11)) w2.1 ∧
      Frame s s' [.rax, .rdx, .rdi, .rcx, .r10, .r11, .r13, .r14, .r15] := by
  obtain ⟨hfp, htp, ⟨oA1, oA2⟩, ⟨oN1, oN2⟩, ⟨oT1, oT2⟩, ⟨oP1, oP2⟩, ⟨oW1, oW2⟩, ⟨oI1, oI2⟩, sepPN, rA, rN, rT, rW,
    rI, rP, LF, hLF, rF⟩ := ar
  have F43 : fp.toNat + 8 * (k + 43) ≤ 2 ^ 64 := by omega
  have sA : ap.toNat + 8 * k ≤ fp.toNat ∨ fp.toNat + 8 * (k + 43) ≤ ap.toNat := by omega
  have sN : np.toNat + 8 * k ≤ fp.toNat ∨ fp.toNat + 8 * (k + 43) ≤ np.toNat := by omega
  intro w0 w1 w2 w3
  m4i_block [Rind.X86_64.Mul4xInternal.inner, hrsi, hx, hr15, hrcx, hr14, hrbx, hrbp, hrdi, hr10, hr13, hrax, hA,
    hN, hT1, hT2, hT3, hT4, sext32]

def outerTailTrace (ap np fp : Addr) (j : Nat) : List Leak :=
  [.addr (wa np (j + 1)), .addr (wa fp (j + 10)), .addr (wa ap (j + 2)), .addr (wa fp (j + 8)),
   .addr (wa np (j + 2)), .addr (wa fp (j + 11)), .addr ap, .addr (wa fp (j + 9)), .addr (wa fp (j + 10)),
   .addr (wa fp (j + 12)), .addr (wa fp (j + 11)), .addr (wa fp 3)]

set_option maxHeartbeats 8000000 in
/-- An outer pass's last two words, the word the last `inner` left, and its top word, adding `t`'s top word `Tk`,
its top bit left in `rdi`; `a[0]` loaded, `n` rewound, `n`'s top word in `rbp`, and the row pointer compared with
the table's end. -/
theorem outerTail_ok (s : S) (j k : Nat) (ap np tp rp argp fp b q cA cN X P T1 T2 Tk R E : BitVec 64)
    (a n : Nat → BitVec 64) (hjk : j + 3 = k) (hj : 5 ≤ j) (ar : mulx4xi.MArr s k ap np tp rp argp fp)
    (hrsi : s.vg.gpr .rsi = wa ap (j + 3)) (hr9 : s.vg.gpr .r9 = X) (hXa : wa ap (j + 3) + X * 1#64 = ap)
    (hXn : wa np (j + 3) + X * 1#64 = np) (hrsp : s.vg.gpr .rsp = fp)
    (hrcx : s.vg.gpr .rcx = wa np (j + 3)) (hr14 : s.vg.gpr .r14 = wa fp (j + 8))
    (hrbx : s.vg.gpr .rbx = b) (hrbp : s.vg.gpr .rbp = q) (hrdi : s.vg.gpr .rdi = P) (hr12 : s.vg.gpr .r12 = R)
    (hr10 : s.vg.gpr .r10 = cA) (hr13 : s.vg.gpr .r13 = cN) (hrax : s.vg.gpr .rax = a (j + 1))
    (hA : ∀ i < k, s.vg.mem.readW (wa ap i) 64 = a i) (hN : ∀ i < k, s.vg.mem.readW (wa np i) 64 = n i)
    (hA0 : s.vg.mem.readW ap 64 = a 0)
    (hT1 : s.vg.mem.readW (wa fp (j + 10)) 64 = T1) (hT2 : s.vg.mem.readW (wa fp (j + 11)) 64 = T2)
    (hTk : s.vg.mem.readW (wa fp (j + 12)) 64 = Tk) (h3 : s.vg.mem.readW (wa fp 3) 64 = E) :
    let w0 := step (a (j + 1)) (n (j + 1)) T1 b q (cA, cN)
    let w1 := step (a (j + 2)) (n (j + 2)) T2 b q w0.2
    ∃ s', execBlock I Rind.X86_64.Mul4xInternal.outerTail s = some (s', outerTailTrace ap np fp j) ∧
      s'.vg.gpr .rax = a 0 ∧ s'.vg.gpr .rdi = (top w1.2 Tk).2 ∧ s'.vg.gpr .r13 = (top w1.2 Tk).1 ∧
      s'.vg.gpr .rbp = n (j + 2) ∧ s'.vg.gpr .rcx = np ∧ s'.vg.gpr .r14 = wa fp (j + 12) ∧
      s'.vg.cf = some (decide (R.toNat < E.toNat)) ∧
      s'.vg.mem = (((s.vg.mem.writeW (wa fp (j + 8)) P).writeW (wa fp (j + 9)) w0.1).writeW
        (wa fp (j + 10)) w1.1).writeW (wa fp (j + 11)) (top w1.2 Tk).1 ∧
      Frame s s' [.rax, .rdx, .rdi, .rcx, .rbp, .r10, .r11, .r13, .r14] := by
  obtain ⟨hfp, htp, ⟨oA1, oA2⟩, ⟨oN1, oN2⟩, ⟨oT1, oT2⟩, ⟨oP1, oP2⟩, ⟨oW1, oW2⟩, ⟨oI1, oI2⟩, sepPN, rA, rN, rT, rW,
    rI, rP, LF, hLF, rF⟩ := ar
  have F43 : fp.toNat + 8 * (k + 43) ≤ 2 ^ 64 := by omega
  have sA : ap.toNat + 8 * k ≤ fp.toNat ∨ fp.toNat + 8 * (k + 43) ≤ ap.toNat := by omega
  have sN : np.toNat + 8 * k ≤ fp.toNat ∨ fp.toNat + 8 * (k + 43) ≤ np.toNat := by omega
  have hq : ∀ y : BitVec 64, mulLo q y = mulLo y q := fun y => by simp only [mulLo, Nat.mul_comm]
  have hq' : ∀ y : BitVec 64, mulHi q y = mulHi y q := fun y => by simp only [mulHi, Nat.mul_comm]
  intro w0 w1
  m4i_block [Rind.X86_64.Mul4xInternal.outerTail, hrsi, hr9, hXa, hXn, hrsp, hrcx, hr14, hrbx, hrbp, hrdi, hr12,
    hr10, hr13, hrax, hA, hN, hA0, hT1, hT2, hTk, h3, hq, hq', decide_carry']

/-! ## The final mask -/

def finalTrace (np fp : Addr) : List Leak :=
  [.addr np, .addr (wa fp 8), .addr (wa np 1), .addr (wa np 2), .addr (wa np 3)]

set_option maxHeartbeats 8000000 in
/-- The final mask, all ones where `t` carried (`Cb`) or its top word `top` exceeds `n`'s, `N`, and `bn_post4x`'s
setup: `t` in `rbx`, `n` in `rbp`, `rp` in `rdi`, the passes' count in `rcx`, and `n`'s first four words, the first
less one. -/
theorem final_ok (s : S) (k : Nat) (ap np tp rp argp fp X Cb top N r : BitVec 64) (n : Nat → BitVec 64)
    (ar : mulx4xi.MArr s k ap np tp rp argp fp) (hk8 : 8 ≤ k)
    (hrsp : s.vg.gpr .rsp = fp) (hr14 : s.vg.gpr .r14 = wa fp (k + 9)) (hr9 : s.vg.gpr .r9 = X)
    (hXt : wa fp (k + 9) + X * 1#64 = wa fp 9) (hrdi : s.vg.gpr .rdi = Cb) (hrbp : s.vg.gpr .rbp = N)
    (hr13 : s.vg.gpr .r13 = top) (hr15 : s.vg.gpr .r15 = 0) (hrcx : s.vg.gpr .rcx = np)
    (hN0 : s.vg.mem.readW np 64 = n 0) (hN1 : s.vg.mem.readW (wa np 1) 64 = n 1)
    (hN2 : s.vg.mem.readW (wa np 2) 64 = n 2) (hN3 : s.vg.mem.readW (wa np 3) 64 = n 3)
    (h8 : s.vg.mem.readW (wa fp 8) 64 = r) :
    ∃ s', execBlock I Rind.X86_64.Mul4xInternal.final s = some (s', finalTrace np fp) ∧
      s'.vg.gpr .rax = 0 - (Cb ||| (BitVec.ofBool (decide (N.toNat < top.toNat))).setWidth 64) ∧
      s'.vg.gpr .rbx = wa fp 9 ∧ s'.vg.gpr .rbp = np ∧ s'.vg.gpr .rdi = r ∧ s'.vg.gpr .rcx = X.sshiftRight 5 ∧
      s'.vg.gpr .r10 = 0 ∧ s'.vg.gpr .r12 = n 0 - 1 ∧ s'.vg.gpr .r13 = n 1 ∧ s'.vg.gpr .r14 = n 2 ∧
      s'.vg.gpr .r15 = n 3 ∧ s'.vg.mem = s.vg.mem ∧
      Frame s s' [.rax, .rbx, .rcx, .rdi, .rbp, .r10, .r12, .r13, .r14, .r15] := by
  obtain ⟨hfp, htp, ⟨oA1, oA2⟩, ⟨oN1, oN2⟩, ⟨oT1, oT2⟩, ⟨oP1, oP2⟩, ⟨oW1, oW2⟩, ⟨oI1, oI2⟩, sepPN, rA, rN, rT, rW,
    rI, rP, LF, hLF, rF⟩ := ar
  have F43 : fp.toNat + 8 * (k + 43) ≤ 2 ^ 64 := by omega
  have sA : ap.toNat + 8 * k ≤ fp.toNat ∨ fp.toNat + 8 * (k + 43) ≤ ap.toNat := by omega
  have sN : np.toNat + 8 * k ≤ fp.toNat ∨ fp.toNat + 8 * (k + 43) ≤ np.toNat := by omega
  m4i_block [Rind.X86_64.Mul4xInternal.final, Nat.reduceLeDiff, Nat.reduceEqDiff, and_self, hrsp, hr14, hr9, hXt,
    hrdi, hrbp, hr13, hr15, hrcx, hN0, hN1, hN2, hN3, h8]

end rind.x86_64.mul4xi
