module
public import Rind.X86_64.Mulx4xiAsm
public import Rind.X86_64.Mulx4xiModel
@[expose] public section

/-! # bn_mulx4x_internal's multiplication's blocks, run -/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.mul4x rind.x86_64.mulx4x

set_option linter.unusedSimpArgs false

namespace rind.x86_64.mulx4xi

/-- Runs a block, matches its trace, and reads the registers, flags, and memory it leaves. -/
syntax "mxi_block " "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| mxi_block [$xs,*]) => `(tactic| (
    apply ex_of_eq
    · rw [execBlock_acc]
      mxi_run [$xs,*]
      rfl
    · rfl
    · repeat' apply And.intro
      all_goals try refine Frame.mk (fun r hr => ?_) ?_ ?_ ?_ rfl
      all_goals try simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      all_goals try simp (config := { maxSteps := 4000000 }) only [gpr_setReg, mem_setReg, wr_setReg, xmm_setReg,
        others_setReg, gpr_arithFlags, mem_arithFlags, wr_arithFlags, xmm_arithFlags, others_arithFlags, gpr_setFlags,
        mem_setFlags, wr_setFlags, xmm_setFlags, others_setFlags, gpr_setMem, mem_setMem, wr_setMem, xmm_setMem,
        others_setMem, cf_arithFlags, cf_setReg, cf_setFlags, cf_setMem, of_setReg, of_setFlags, of_arithFlags,
        of_setMem, zf_setReg, zf_setFlags, zf_arithFlags, zf_setMem, reduceCtorEq, ↓reduceIte, *]
      all_goals rfl))

def body0Trace (ap np fp : Addr) : List Leak :=
  [.addr ap, .addr (wa ap 1), .addr (wa ap 2), .addr (wa ap 3), .addr (wa fp 5), .addr (wa fp 2), .addr np,
   .addr (wa np 1), .addr (wa np 2), .addr (wa fp 4), .addr (wa fp 9), .addr (wa np 3), .addr (wa fp 10),
   .addr (wa fp 11)]

set_option maxHeartbeats 8000000 in
theorem body0_ok (s : S) (k c : Nat) (ap np tp rp argp fp R n0' : BitVec 64) (a n : Nat → BitVec 64) (b : BitVec 64)
    (ar : MArr s k ap np tp rp argp fp) (hk : 8 ≤ k)
    (hrsi : s.vg.gpr .rsi = ap) (hrdx : s.vg.gpr .rdx = b) (hrcx : s.vg.gpr .rcx = np) (hrsp : s.vg.gpr .rsp = fp)
    (hrdi : s.vg.gpr .rdi = R)
    (hA : ∀ i < k, s.vg.mem.readW (wa ap i) 64 = a i) (hN : ∀ i < k, s.vg.mem.readW (wa np i) 64 = n i)
    (hA0 : s.vg.mem.readW ap 64 = a 0) (hN0 : s.vg.mem.readW np 64 = n 0)
    (h5 : s.vg.mem.readW (wa fp 5) 64 = n0') (h4 : s.vg.mem.readW (wa fp 4) 64 = BitVec.ofNat 64 c) :
    let q := mulLo b (a 0) * n0'
    let F := body0Fi (a 0) (a 1) (a 2) (a 3) (n 0) (n 1) (n 2) (n 3) b q
    ∃ s', execBlock I Rind.X86_64.Mulx4xInternal.body0 s = some (s', body0Trace ap np fp) ∧
      s'.vg.gpr .rsi = wa ap 4 ∧ s'.vg.gpr .rcx = wa np 4 ∧ s'.vg.gpr .rbx = wa fp 13 ∧
      s'.vg.gpr .rdx = b ∧ s'.vg.gpr .r9 = b ∧ s'.vg.gpr .r8 = q ∧ s'.vg.gpr .rbp = 0 ∧
      s'.vg.gpr .rdi = BitVec.ofNat 64 c ∧ s'.vg.gpr .r14 = F.cA ∧ s'.vg.gpr .r15 = F.cN ∧
      s'.vg.cf = some F.cf ∧ s'.vg.of = some F.of ∧
      s'.vg.mem = (((s.vg.mem.writeW (wa fp 2) R).writeW (wa fp 9) F.w1).writeW (wa fp 10) F.w2).writeW
        (wa fp 11) F.w3 ∧
      Frame s s' allButSp := by
  obtain ⟨hfp, -, ⟨oA1, oA2⟩, ⟨oN1, oN2⟩, -, -, -, -, -, rA, rN, -, -, -, -, LF, hLF, rF⟩ := ar
  intro q F
  mxi_block [Rind.X86_64.Mulx4xInternal.body0, hrsi, hrdx, hrcx, hrsp, hrdi, hA, hN, hA0, hN0, h5, h4]

def innerTrace (ap np fp : Addr) (j : Nat) : List Leak :=
  [.addr (wa ap (j + 1)), .addr (wa ap (j + 2)), .addr (wa fp (j + 9)), .addr (wa ap (j + 3)),
   .addr (wa fp (j + 10)), .addr (wa ap (j + 4)), .addr (wa fp (j + 11)), .addr (wa fp (j + 12)),
   .addr (wa np (j + 1)), .addr (wa np (j + 2)), .addr (wa np (j + 3)), .addr (wa fp (j + 8)),
   .addr (wa fp (j + 9)), .addr (wa np (j + 4)), .addr (wa fp (j + 10)), .addr (wa fp (j + 11))]

set_option maxHeartbeats 8000000 in
/-- `inner`, as `bn_mulx4x_mont`'s but for its stores' order, on the frame `fp` of `Mulx4xAsm.Arr`. -/
theorem inner_ok (s : S) (j k c : Nat) (ap bp np fp b q cA cN : BitVec 64) (cf : Bool) (a n T : Nat → BitVec 64)
    (hjk : j + 5 ≤ k) (ar : Arr s k ap bp np fp)
    (hrsi : s.vg.gpr .rsi = wa ap (j + 1)) (hrcx : s.vg.gpr .rcx = wa np (j + 1))
    (hrbx : s.vg.gpr .rbx = wa fp (j + 9)) (hr9 : s.vg.gpr .r9 = b) (hrdx : s.vg.gpr .rdx = b)
    (hr8 : s.vg.gpr .r8 = q) (hrbp : s.vg.gpr .rbp = 0) (hr14 : s.vg.gpr .r14 = cA) (hr15 : s.vg.gpr .r15 = cN)
    (hrdi : s.vg.gpr .rdi = BitVec.ofNat 64 c) (hcf : s.vg.cf = some cf) (hof : s.vg.of = some false)
    (hA : ∀ i < k, s.vg.mem.readW (wa ap i) 64 = a i) (hN : ∀ i < k, s.vg.mem.readW (wa np i) 64 = n i)
    (hT : ∀ i, j + 9 ≤ i → i ≤ j + 12 → s.vg.mem.readW (wa fp i) 64 = T i) :
    let F := innerF (a (j + 1)) (a (j + 2)) (a (j + 3)) (a (j + 4)) (n (j + 1)) (n (j + 2)) (n (j + 3))
      (n (j + 4)) (T (j + 9)) (T (j + 10)) (T (j + 11)) (T (j + 12)) b q cA cN cf
    ∃ s', execBlock I Rind.X86_64.Mulx4xInternal.inner s = some (s', innerTrace ap np fp j) ∧
      s'.vg.gpr .rsi = wa ap (j + 5) ∧ s'.vg.gpr .rcx = wa np (j + 5) ∧ s'.vg.gpr .rbx = wa fp (j + 13) ∧
      s'.vg.gpr .rdx = b ∧ s'.vg.gpr .r14 = F.cA ∧ s'.vg.gpr .r15 = F.cN ∧ s'.vg.cf = some F.cf ∧
      s'.vg.gpr .rdi = BitVec.ofNat 64 c - 1 ∧ s'.vg.zf = some (BitVec.ofNat 64 c - 1 == 0) ∧
      s'.vg.of = some (subOverflow (BitVec.ofNat 64 c) 1 (BitVec.ofNat 64 c - 1)) ∧
      s'.vg.mem = (((s.vg.mem.writeW (wa fp (j + 8)) F.w0).writeW (wa fp (j + 9)) F.w1).writeW
        (wa fp (j + 10)) F.w2).writeW (wa fp (j + 11)) F.w3 ∧
      Frame s s' [.rax, .rdx, .rdi, .rsi, .rcx, .rbx, .r10, .r11, .r12, .r13, .r14, .r15] := by
  obtain ⟨hk, hap, hbp, hnp, hfp, sepA, sepB, sepN, rA, rB, rN, bF, LF, rF, hbF, hLF⟩ := ar
  intro F
  mulx_block [Rind.X86_64.Mulx4xInternal.inner, hrsi, hrcx, hrbx, hr9, hr8, hrdx, hrbp, hr14, hr15, hrdi, hcf, hof,
    hA, hN, hT]


theorem neg8k_add (k c : Nat) (hk : k < 2 ^ 29) :
    BitVec.ofNat 64 (k + c) * 8#64 + BitVec.ofNat 64 (18446744073709551616 - 8 * k) = BitVec.ofNat 64 c * 8#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  omega

theorem wa_neg8k (p : Addr) (k c : Nat) (hk : k < 2 ^ 29) :
    wa p (k + c) + BitVec.ofNat 64 (18446744073709551616 - 8 * k) * 1#64 = wa p c := by
  rw [BitVec.mul_one, wa, wa, BitVec.add_assoc, neg8k_add k c hk]

theorem wa_neg8k0 (p : Addr) (k : Nat) (hk : k < 2 ^ 29) :
    wa p k + BitVec.ofNat 64 (18446744073709551616 - 8 * k) * 1#64 = p := by
  have := wa_neg8k p k 0 hk
  simpa [wa] using this


def outerHeadTrace (ap np fp : Addr) (k : Nat) : List Leak :=
  [.addr (wa fp (k + 9)), .addr ap, .addr (wa ap 1), .addr (wa fp 9), .addr (wa ap 2), .addr (wa fp 10),
   .addr (wa ap 3), .addr (wa fp 11), .addr (wa fp 12), .addr (wa fp 5), .addr (wa fp 2), .addr np, .addr (wa np 1),
   .addr (wa np 2), .addr (wa np 3), .addr (wa fp 4), .addr (wa fp 9), .addr (wa fp 10), .addr (wa fp 11)]

set_option maxHeartbeats 8000000 in
theorem outerHead_ok (s : S) (k c : Nat) (ap np tp rp argp fp R n0' b Cw X : BitVec 64) (a n T : Nat → BitVec 64)
    (ar : MArr s k ap np tp rp argp fp) (hk : 8 ≤ k) (hk29 : k < 2 ^ 29)
    (hrsi : s.vg.gpr .rsi = ap) (hrdx : s.vg.gpr .rdx = b) (hrcx : s.vg.gpr .rcx = wa np k)
    (hrsp : s.vg.gpr .rsp = fp) (hrdi : s.vg.gpr .rdi = R) (hrbx : s.vg.gpr .rbx = wa fp (k + 9))
    (hrbp : s.vg.gpr .rbp = Cw) (hrax : s.vg.gpr .rax = X)
    (hX1 : wa fp (k + 9) + X * 1#64 = wa fp 9) (hX2 : wa np k + X * 1#64 = np)
    (hA : ∀ i < k, s.vg.mem.readW (wa ap i) 64 = a i) (hN : ∀ i < k, s.vg.mem.readW (wa np i) 64 = n i)
    (hA0 : s.vg.mem.readW ap 64 = a 0) (hN0 : s.vg.mem.readW np 64 = n 0)
    (hT : ∀ i, 9 ≤ i → i ≤ 12 → s.vg.mem.readW (wa fp i) 64 = T i)
    (h5 : s.vg.mem.readW (wa fp 5) 64 = n0') (h4 : s.vg.mem.readW (wa fp 4) 64 = BitVec.ofNat 64 c) :
    let q := outerHeadX (a 0) (T 9) b * n0'
    let F := outerHeadFi (a 0) (a 1) (a 2) (a 3) (n 0) (n 1) (n 2) (n 3) (T 9) (T 10) (T 11) (T 12) b q
    ∃ s', execBlock I Rind.X86_64.Mulx4xInternal.outerHead s = some (s', outerHeadTrace ap np fp k) ∧
      s'.vg.gpr .rsi = wa ap 4 ∧ s'.vg.gpr .rcx = wa np 4 ∧ s'.vg.gpr .rbx = wa fp 13 ∧
      s'.vg.gpr .rdx = b ∧ s'.vg.gpr .r9 = b ∧ s'.vg.gpr .r8 = q ∧ s'.vg.gpr .rbp = 0 ∧
      s'.vg.gpr .rdi = BitVec.ofNat 64 c ∧ s'.vg.gpr .r14 = F.cA ∧ s'.vg.gpr .r15 = F.cN ∧
      s'.vg.cf = some F.cf ∧ s'.vg.of = some F.of ∧
      s'.vg.mem = ((((s.vg.mem.writeW (wa fp (k + 9)) Cw).writeW (wa fp 2) R).writeW (wa fp 9) F.w1).writeW
        (wa fp 10) F.w2).writeW (wa fp 11) F.w3 ∧
      Frame s s' allButSp := by
  obtain ⟨hfp, -, ⟨oA1, oA2⟩, ⟨oN1, oN2⟩, -, -, -, -, -, rA, rN, -, -, -, -, LF, hLF, rF⟩ := ar
  intro q F
  apply ex_of_eq
  · rw [execBlock_acc]
    mxi_run [Rind.X86_64.Mulx4xInternal.outerHead, hX1, hX2, hrsi, hrdx, hrcx,
      hrsp, hrdi, hrbx, hrbp, hrax, hA, hN, hA0, hN0, hT, h5, h4]
    rfl
  · rfl
  · repeat' apply And.intro
    all_goals try refine Frame.mk (fun r hr => ?_) ?_ ?_ ?_ rfl
    all_goals try simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    all_goals try simp (config := { maxSteps := 4000000 }) only [gpr_setReg, mem_setReg, wr_setReg, xmm_setReg,
      others_setReg, gpr_arithFlags, mem_arithFlags, wr_arithFlags, xmm_arithFlags, others_arithFlags, gpr_setFlags,
      mem_setFlags, wr_setFlags, xmm_setFlags, others_setFlags, gpr_setMem, mem_setMem, wr_setMem, xmm_setMem,
      others_setMem, cf_arithFlags, cf_setReg, cf_setFlags, cf_setMem, of_setReg, of_setFlags, of_arithFlags,
      of_setMem, zf_setReg, zf_setFlags, zf_arithFlags, zf_setMem, reduceCtorEq, ↓reduceIte, *]
    all_goals rfl

end rind.x86_64.mulx4xi
