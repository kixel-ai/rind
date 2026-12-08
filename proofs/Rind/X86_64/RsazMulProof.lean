module
public import Rind.X86_64.RsazMulTail
@[expose] public section

/-!
# aws-lc's `rsaz_1024_mul_avx2`, proven

`rsaz_1024_mul_avx2_correct`: the routine `RindIsa/X86_64/RsazMul.lean` gives as `prog`, which `admin/prove lean`
checks is the machine code of rind's naked function `low::x86_64::rsaz::rsaz_1024_mul_avx2` as rind's Linux release
build emits it, run in rind's extension of VG's x86_64 model from a state `Pre` holds of, terminates in one `Post`
relates it to, on the trace `trace` of its pointers and its stack pointer alone. It is RSAZ's almost Montgomery
product of 1024-bit numbers held as 36 limbs of 29 bits in 40 words: `r`'s 36 limbs, each within `2^29 + 63`,
times `2^1044` are `a` times `b` plus a multiple of `m` below `2^1044`, given limbs within `2^29 + 2^27`, `k` the
negated inverse of `m` modulo `2^29`, and `a` times `b` small enough that the result fits its limbs. `r` may be `a`
or `b`. No byte outside `r` and the frame of 1024 bytes below the stack pointer changes, nor any general register
but `rax`, `rcx`, `rdx`, `rsi`, `rdi`, and `r9`–`r11`.

`constant_time`: its trace depends only on its pointers and the stack pointer, not on the arrays' values or `k`.

The proof runs the prologue (`prologue_case`), the copy of `m` to the frame when it crosses a page (`copy_ok`,
`branch_ok`), the setup (`setup_ok`), and the epilogue (`epi_ok`) symbolically, and the nine rounds on the loop's
invariant (`Inv`, `step_ok`) through `RsazMulRound.round_ok`, each adding four of `b`'s limbs' products and dividing
by `2^116`; `RsazMulTail.tailN_ok` normalizes the accumulator into `r`.
-/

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
      List.headD_cons, List.tail_cons, reduceCtorEq, ↓reduceIte]) <;>
     first
      | (refine inR List.mem_cons_self ?_; simp only; bv_omega)
      | bv_omega)

set_option hygiene false in
macro "pro_run" : tactic => `(tactic| simp (config := { maxSteps := 4000000 }) (disch := pro_disch) only [hrsp, hwr,
      execAcc_cons, execAcc_nil, vzeroall_eq, gpr_zeroAll, mem_zeroAll, rd_zeroAll, wr_zeroAll, zf_zeroAll,
      Rind.X86_64.eval, VG.X86_64.eval, sx4095, sx320, sx64, pageOf_eq, hc, beq_iff_eq, Bool.not_eq_true', Bool.not_true, Bool.not_false,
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
  by_cases hc : pageOf (s.vg.gpr .rsi) = 0
  all_goals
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
        ymmHi_arithFlags, ymmHi_setFlags, ymmHi_setMem, reduceCtorEq, ↓reduceIte, hc, hrsp, pageOf_eq, sx4095, sx320,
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

theorem sxFFC0 : BitVec.signExtend 64 (0xFFFFFFC0 : BitVec 32) = BitVec.allOnes 64 <<< 6 := by decide

/-- The loop's frame: `rsp` rounded down to 64 bytes. -/
def frame64 (sp : Addr) : Addr := sp &&& BitVec.allOnes 64 <<< 6

theorem frame64_eq (sp : Addr) : (sp &&& BitVec.allOnes 64 <<< 6) = frame64 sp := rfl

theorem frame64_toNat (sp : Addr) : (frame64 sp).toNat = sp.toNat / 64 * 64 := and_align sp 6 (by omega)

/-- The limb mask in each of four lanes. -/
def maskV : BitVec 256 := (0x1fffffff : BitVec 64) ++ (0x1fffffff : BitVec 64) ++ (0x1fffffff : BitVec 64) ++ (0x1fffffff : BitVec 64)

theorem static_mask : Rind.X86_64.static256 Rind.X86_64.RsazMul.andMask = some maskV := rfl

/-- The setup's trace: `b`'s first limb, twice, the frame's store, the mask, and `r`'s last row. -/
def setupTrace (B F R : Addr) : List Leak := [.addr B, .addr B, .addr F, .addr 0, .addr (R + 288#64)]

set_option hygiene false in
macro "setup_disch" : tactic => `(tactic| no_recover first
  | decide
  | (simp only [hrsp, hwr, gpr_setReg, wr_setReg, rd_setReg, gpr_arithFlags, wr_arithFlags, rd_arithFlags,
      gpr_setFlags, wr_setFlags, rd_setFlags, gpr_setWr, wr_setWr, rd_setWr, gpr_setV, wr_setV, rd_setV,
      gpr_storeW, wr_storeW, rd_storeW, sxFFC0, frame64_eq, List.headD_cons, List.tail_cons, List.cons_ne_nil,
      ne_eq, not_false_eq_true, reduceCtorEq, ↓reduceIte]; done)
  | (try simp only [hrsp, hwr, gpr_setReg, wr_setReg, rd_setReg, gpr_arithFlags, wr_arithFlags, rd_arithFlags,
      gpr_setFlags, wr_setFlags, rd_setFlags, gpr_setWr, wr_setWr, rd_setWr, gpr_setV, wr_setV, rd_setV,
      gpr_storeW, wr_storeW, rd_storeW, sxFFC0, frame64_eq, List.headD_cons, List.tail_cons, reduceCtorEq,
      ↓reduceIte]) <;>
     first
      | assumption
      | (refine inR (mem_wr rB) ?_; simp only; bv_omega)
      | (refine inR (List.mem_cons_of_mem _ rR) ?_; simp only; bv_omega)
      | (refine inR List.mem_cons_self ?_; simp only; bv_omega)
      | bv_omega)

set_option hygiene false in
macro "setup_run" : tactic => `(tactic| simp (config := { maxSteps := 4000000 }) (disch := setup_disch) only [hrsp,
      hwr, hr13, hrdi, execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs, VG.X86_64.addrs, srcAddrs,
      VG.X86_64.exec, execAlu, execAlu32, readSrc, readSrc32, VG.X86_64.State.setReg32, Option.map_some, Option.bind_some, State.ea, Rind.X86_64.RsazMul.m,
      Rind.X86_64.RsazMul.vop, VOp.exec, ofInt_lit, Int.reduceNeg, Int.reduceMod, Int.reduceToNat, Int.reducePow,
      ofNat_zero, add_zero', off_off, BitVec.reduceOfNat, Nat.reduceAdd, Nat.reduceSub, Nat.reducePow, load64_of,
      store256W_of, BitVec.xor_self, gpr_setReg, mem_setReg, rd_setReg, wr_setReg, gpr_arithFlags, mem_arithFlags,
      rd_arithFlags, wr_arithFlags, gpr_setFlags, mem_setFlags, rd_setFlags, wr_setFlags, gpr_setWr, mem_setWr,
      rd_setWr, wr_setWr, gpr_setV, mem_setV, rd_setV, wr_setV, xmm_setV, ymmHi_setV_256, xmm_setReg, ymmHi_setReg,
      xmm_setWr, ymmHi_setWr, xmm_arithFlags, ymmHi_arithFlags, xmm_setFlags', ymmHi_setFlags, gpr_storeW,
      mem_storeW, rd_storeW, wr_storeW, xmm_storeW, ymmHi_storeW, VG.X86_64.State.ymm, hx0, hh0, hx9, hh9, zero_app, static_mask,
      false_or, or_false, true_or, or_true, sxFFC0, frame64_eq, List.headD_cons, List.tail_cons, reduceCtorEq,
      ↓reduceIte, List.map_nil, List.map_cons, List.append_nil, List.nil_append, List.cons_append])

/-- The setup's result: the frame at `rsp` rounded down to 64 bytes and cleared, as is `r`'s last row; `b`'s first
limb in `rbx` and `ymm10`'s lanes; the mask in `ymm15`'s; the other vector registers, and `r9` to `r12`, clear;
and 9 rounds to count. -/
structure Setup (s s' : S) (B R : Addr) (n : Nat) (rest : List Region) : Prop where
  rsp : s'.vg.gpr .rsp = frame64 (s.vg.gpr .rsp)
  wr : s'.vg.wr = ⟨frame64 (s.vg.gpr .rsp), n + ((s.vg.gpr .rsp).toNat - (frame64 (s.vg.gpr .rsp)).toNat)⟩ :: rest
  mem : s'.vg.mem = (s.vg.mem.writeW (frame64 (s.vg.gpr .rsp)) 0#256).writeW (R + 288#64) 0#256
  rbx : s'.vg.gpr .rbx = s.vg.mem.readW B 64
  x10 : s'.vg.xmm .xmm10 = s.vg.mem.readW B 64 ++ s.vg.mem.readW B 64
  h10 : s'.vg.ymmHi .xmm10 = s.vg.mem.readW B 64 ++ s.vg.mem.readW B 64
  x15 : s'.vg.xmm .xmm15 = maskV.extractLsb' 0 128
  h15 : s'.vg.ymmHi .xmm15 = maskV.extractLsb' 128 128
  xz : ∀ x, x ≠ .xmm10 → x ≠ .xmm15 → s'.vg.xmm x = 0
  hz : ∀ x, x ≠ .xmm10 → x ≠ .xmm15 → s'.vg.ymmHi x = 0
  r9 : s'.vg.gpr .r9 = 0
  r10 : s'.vg.gpr .r10 = 0
  r11 : s'.vg.gpr .r11 = 0
  r12 : s'.vg.gpr .r12 = 0
  r14 : s'.vg.gpr .r14 = 9#64
  rd : s'.vg.rd = s.vg.rd
  lo : s'.lo = s.lo
  gpr : ∀ g, g ∉ [.rsp, .rbx, .r9, .r10, .r11, .r12, .r14] → s'.vg.gpr g = s.vg.gpr g

set_option maxHeartbeats 4000000 in
theorem setup_ok (s : S) (sp2 B R : Addr) (n : Nat) (rest : List Region)
    (hrsp : s.vg.gpr .rsp = sp2) (hwr : s.vg.wr = ⟨sp2, n⟩ :: rest) (hlo : s.lo.toNat + 63 ≤ sp2.toNat)
    (hn : 32 ≤ n) (hr13 : s.vg.gpr .r13 = B) (hrdi : s.vg.gpr .rdi = R + 128#64)
    (hx : ∀ x, s.vg.xmm x = 0) (hh : ∀ x, s.vg.ymmHi x = 0)
    (rB : ⟨B, 320⟩ ∈ s.vg.rd ++ rest) (hB : B.toNat + 320 ≤ 2 ^ 64)
    (rR : ⟨R, 320⟩ ∈ rest) (hR : R.toNat + 320 ≤ 2 ^ 64) :
    ∃ s', execBlock I Rind.X86_64.RsazMul.setup s = some (s', setupTrace B (frame64 sp2) R) ∧
      Setup s s' B R n rest := by
  have hF := frame64_toNat sp2
  have hx0 := hx .xmm0
  have hh0 := hh .xmm0
  have hx9 := hx .xmm9
  have hh9 := hh .xmm9
  apply ex_of_eq
  · rw [execBlock_acc]
    simp only [Rind.X86_64.RsazMul.setup]
    setup_run
    rw [moveSp_dn]
    setup_run
    rfl
    all_goals setup_disch
  · rfl
  · constructor
    all_goals simp only [gpr_storeW, mem_storeW, rd_storeW, wr_storeW, xmm_storeW, ymmHi_storeW, gpr_setV, mem_setV,
      rd_setV, wr_setV, xmm_setV, ymmHi_setV_256, gpr_setReg, mem_setReg, rd_setReg, wr_setReg, xmm_setReg,
      ymmHi_setReg, gpr_setWr, mem_setWr, rd_setWr, wr_setWr, xmm_setWr, ymmHi_setWr, gpr_setFlags, mem_setFlags,
      rd_setFlags, wr_setFlags, xmm_setFlags', ymmHi_setFlags, gpr_arithFlags, mem_arithFlags, rd_arithFlags,
      wr_arithFlags, xmm_arithFlags, ymmHi_arithFlags, VG.X86_64.State.setReg32, reduceCtorEq, ↓reduceIte, hrsp]
    all_goals first
      | rfl
      | (intro x h1 h2; simp [h1, h2, hx, hh])
      | (intro g hg
         simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
         obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hg
         simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte])

/-- `vzeroupper`'s result, folded. -/
def upper0 (g : VG.X86_64.State) : VG.X86_64.State := { g with ymmHi := fun _ => 0, zmmHi := fun _ => 0 }

theorem vzeroupper_eq (g : VG.X86_64.State) : VOp.exec .vzeroupper g = upper0 g := rfl

section
variable (g : VG.X86_64.State)
@[simp] theorem gpr_upper0 : (upper0 g).gpr = g.gpr := rfl
@[simp] theorem mem_upper0 : (upper0 g).mem = g.mem := rfl
@[simp] theorem rd_upper0 : (upper0 g).rd = g.rd := rfl
@[simp] theorem wr_upper0 : (upper0 g).wr = g.wr := rfl
@[simp] theorem unknowns_upper0 : (upper0 g).unknowns = g.unknowns := rfl
end

set_option hygiene false in
macro "epi_disch" : tactic => `(tactic| ((try simp only [rd_upper0, wr_upper0, rd_setReg, wr_setReg, hwr]) <;>
  first
  | (refine inR (List.mem_append_right _ List.mem_cons_self) ?_; simp only; bv_omega)
  | bv_omega))

/-- The epilogue's trace: its restores. -/
def epiTrace (sp0 : Addr) : List Leak :=
  [.addr (sp0 + 18446744073709551568#64), .addr (sp0 + 18446744073709551576#64),
   .addr (sp0 + 18446744073709551584#64), .addr (sp0 + 18446744073709551592#64),
   .addr (sp0 + 18446744073709551600#64), .addr (sp0 + 18446744073709551608#64)]

set_option maxHeartbeats 4000000 in
/-- The epilogue: the callee-saved registers restored from below `sp0`, which `rbp` holds, and the stack back up
to it, losing what lies below. -/
theorem epi_ok (s : S) (F sp0 : Addr) (nF : Nat) (rest : List Region)
    (hrsp : s.vg.gpr .rsp = F) (hrbp : s.vg.gpr .rbp = sp0) (hwr : s.vg.wr = ⟨F, nF⟩ :: rest)
    (hF : F.toNat + 48 ≤ sp0.toNat) (hn : sp0.toNat - F.toNat ≤ nF) :
    ∃ s', execBlock I tailE s = some (s', epiTrace sp0) ∧
      s'.vg.gpr .rsp = sp0 ∧ s'.vg.gpr .rax = sp0 ∧
      s'.vg.gpr .r15 = s.vg.mem.readW (sp0 + 18446744073709551568#64) 64 ∧
      s'.vg.gpr .r14 = s.vg.mem.readW (sp0 + 18446744073709551576#64) 64 ∧
      s'.vg.gpr .r13 = s.vg.mem.readW (sp0 + 18446744073709551584#64) 64 ∧
      s'.vg.gpr .r12 = s.vg.mem.readW (sp0 + 18446744073709551592#64) 64 ∧
      s'.vg.gpr .rbp = s.vg.mem.readW (sp0 + 18446744073709551600#64) 64 ∧
      s'.vg.gpr .rbx = s.vg.mem.readW (sp0 + 18446744073709551608#64) 64 ∧
      (∀ g, g ∉ [.rax, .rsp, .rbx, .rbp, .r12, .r13, .r14, .r15] → s'.vg.gpr g = s.vg.gpr g) ∧
      s'.vg.wr = ⟨sp0, nF - (sp0.toNat - F.toNat)⟩ :: rest ∧
      s'.vg.mem = lose s.vg.mem F (sp0.toNat - F.toNat) s.vg.unknowns ∧ s'.vg.rd = s.vg.rd ∧ s'.lo = s.lo := by
  apply ex_of_eq
  · rw [execBlock_acc]
    simp (config := { maxSteps := 4000000 }) (disch := epi_disch) only [tailE,
      Rind.X86_64.RsazMul.tail, List.drop, hrsp, hrbp, execAcc_cons, execAcc_nil, load64_of, Rind.X86_64.exec,
      Rind.X86_64.addrs, VG.X86_64.addrs, srcAddrs, VG.X86_64.exec, readSrc, Option.map_some, Option.bind_some,
      State.ea, Rind.X86_64.RsazMul.m, Rind.X86_64.RsazMul.vop, VOp.exec, vzeroupper_eq, ofInt_lit, Int.reduceNeg,
      Int.reduceMod, Int.reduceToNat, Int.reducePow, ofNat_zero, add_zero', gpr_setReg, mem_setReg, rd_setReg,
      wr_setReg, gpr_upper0, mem_upper0, rd_upper0, wr_upper0, reduceCtorEq, ↓reduceIte, List.map_nil,
      List.map_cons, List.append_nil, List.nil_append, List.cons_append]
    rw [moveSp_up _ _ nF rest (by simp [hwr, hrsp]) (by simp [hrsp]; omega) (by simp [hrsp]; omega)]
    rfl
  · rfl
  · simp only [gpr_setStack, mem_setStack, rd_setStack, wr_setStack, gpr_setReg, mem_setReg, rd_setReg, wr_setReg,
      reduceCtorEq, ↓reduceIte, hrsp]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try first | trivial | rfl
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hg
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]

/-! ## The loop -/

/-- Word `c` of the 320-byte array at `p`, zero past it. -/
def word320 (M : Mem) (p : Addr) (c : Nat) : BitVec 64 := if c < 320 then M.readW (p + BitVec.ofNat 64 c) 64 else 0

/-- The frame's words. -/
def fwOf (s : S) (F : Addr) (c : Nat) : BitVec 64 := s.vg.mem.readW (F + BitVec.ofNat 64 c) 64

theorem Bnd0.congr {Y : XReg → Nat → BitVec 64} {g : Reg → BitVec 64} {f f' : Nat → BitVec 64} (h : Bnd0 Y g f)
    (h8 : f' 8 = f 8) (h16 : f' 16 = f 16) (h24 : f' 24 = f 24) : Bnd0 Y g f' :=
  { h with bf_8 := h8 ▸ h.bf_8, bf_16 := h16 ▸ h.bf_16, bf_24 := h24 ▸ h.bf_24 }

theorem V0_congr {Y : XReg → Nat → BitVec 64} {g : Reg → BitVec 64} {f f' : Nat → BitVec 64}
    (h8 : f' 8 = f 8) (h16 : f' 16 = f 16) (h24 : f' 24 = f 24) : V0 Y g f' = V0 Y g f := by
  simp only [V0, h8, h16, h24]

/-- What the loop keeps: the arrays `a` (`A`), `m` (`N`), and `b` (`Bp`), readable, within their limbs' bounds,
their last four words zero, and apart from the frame `F`, the head of the writable regions. -/
structure Ctx (s₃ : S) (A N Bp F : Addr) (nF : Nat) (rest : List Region) : Prop where
  wr : s₃.vg.wr = ⟨F, nF⟩ :: rest
  n32 : 32 ≤ nF
  hF : F.toNat + 32 ≤ 2 ^ 64
  hA : A.toNat + 320 ≤ 2 ^ 64
  hN : N.toNat + 320 ≤ 2 ^ 64
  hB : Bp.toNat + 320 ≤ 2 ^ 64
  sA : A.toNat + 320 ≤ F.toNat ∨ F.toNat + 32 ≤ A.toNat
  sN : N.toNat + 320 ≤ F.toNat ∨ F.toNat + 32 ≤ N.toNat
  sB : Bp.toNat + 320 ≤ F.toNat ∨ F.toNat + 32 ≤ Bp.toNat
  rA : InRegions (s₃.vg.rd ++ s₃.vg.wr) A 320
  rN : InRegions (s₃.vg.rd ++ s₃.vg.wr) N 320
  rB : InRegions (s₃.vg.rd ++ s₃.vg.wr) Bp 320
  bA : ∀ c, c % 8 = 0 → (word320 s₃.vg.mem A c).toNat ≤ 671088640
  bN : ∀ c, c % 8 = 0 → (word320 s₃.vg.mem N c).toNat ≤ 536870911
  bB : ∀ c, c % 8 = 0 → (word320 s₃.vg.mem Bp c).toNat ≤ 671088640
  za : ∀ c, c % 8 = 0 → 288 ≤ c → word320 s₃.vg.mem A c = 0
  zn : ∀ c, c % 8 = 0 → 288 ≤ c → word320 s₃.vg.mem N c = 0
  hk : ((s₃.vg.gpr .r8).toNat * (word320 s₃.vg.mem N 0).toNat + 1) % 2 ^ 29 = 0

/-- The loop's invariant after `t` rounds: the accumulator, at the frame and in `r9`, `ymm1`–`ymm8`, and
`ymm12`'s low lane, within `Bnd0`, is `a` times `b`'s first `4t` limbs plus a multiple of `m`, over `2^(116t)`. -/
structure Inv (s₃ s : S) (A N Bp F : Addr) (t : Nat) : Prop where
  rsi : s.vg.gpr .rsi = A + 128#64
  rcx : s.vg.gpr .rcx = N + 128#64
  r13 : s.vg.gpr .r13 = Bp + BitVec.ofNat 64 (32 * t)
  rsp : s.vg.gpr .rsp = F
  r14 : s.vg.gpr .r14 = BitVec.ofNat 64 (9 - t)
  gpr : ∀ g, g ∉ [.rax, .rbx, .rdx, .r9, .r10, .r11, .r12, .r13, .r14] → s.vg.gpr g = s₃.vg.gpr g
  mem : ∀ y, 32 ≤ (y - F).toNat → s.vg.mem y = s₃.vg.mem y
  l14 : ∀ i, i < 4 → lanes s.vg .xmm14 i = 0
  l15 : ∀ i, i < 4 → lanes s.vg .xmm15 i = 0x1fffffff
  l10 : ∀ i, i < 4 → lanes s.vg .xmm10 i = word320 s₃.vg.mem Bp (32 * t)
  rbx : s.vg.gpr .rbx = word320 s₃.vg.mem Bp (32 * t)
  bnd : Bnd0 (lanes s.vg) s.vg.gpr (fwOf s F)
  r9 : s.vg.gpr .r9 = lanes s.vg .xmm12 0 + fwOf s F 0
  l12 : ∀ i, 1 ≤ i → i < 4 → lanes s.vg .xmm12 i = 0
  val : ∃ Q, Q < 2 ^ (116 * t) ∧ V0 (lanes s.vg) s.vg.gpr (fwOf s F) * 2 ^ (116 * t) =
    limbs (word320 s₃.vg.mem A) 36 * limbs (word320 s₃.vg.mem Bp) (4 * t) + limbs (word320 s₃.vg.mem N) 36 * Q
  rd : s.vg.rd = s₃.vg.rd
  wr : s.vg.wr = s₃.vg.wr
  lo : s.lo = s₃.lo

/-- A round's trace. -/
def bodyTrace (A N Bp F : Addr) (t : Nat) : List Leak :=
  let Bk := Bp + BitVec.ofNat 64 (32 * t)
  tr0 A N Bk F ++ tr1 A N Bk F ++ tr2 A N Bk F ++ tr3 A N Bk F

/-- A word of an array apart from the frame, read from memory that agrees with `s₃`'s outside it. -/
theorem read_keep {s₃ : S} {M : Mem} {F p : Addr} (hm : ∀ y, 32 ≤ (y - F).toNat → M y = s₃.vg.mem y)
    (hp : p.toNat + 320 ≤ 2 ^ 64) (hF : F.toNat + 32 ≤ 2 ^ 64) (sp : p.toNat + 320 ≤ F.toNat ∨ F.toNat + 32 ≤ p.toNat)
    (c : Nat) (hc : c + 8 ≤ 320) :
    M.readW (p + BitVec.ofNat 64 c) 64 = word320 s₃.vg.mem p c := by
  rw [word320, ite_eq_left (by omega)]
  apply readW_congr; intro k hk
  apply hm
  have : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat]; omega
  have : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
  bv_omega

theorem in_sub {rs : List Region} {p : Addr} {n : Nat} (h : InRegions rs p n) (c k : Nat) (hk : c + k ≤ n)
    (hp : p.toNat + n ≤ 2 ^ 64) (hk0 : 0 < k := by norm_num) : InRegions rs (p + BitVec.ofNat 64 c) k := by
  obtain ⟨r, hr, hl⟩ := h; refine ⟨r, hr, ?_⟩
  unfold Region.Contains at hl ⊢
  have : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat]; omega
  bv_omega

theorem in_sub0 {rs : List Region} {p : Addr} {n : Nat} (h : InRegions rs p n) (k : Nat) (hk : k ≤ n) :
    InRegions rs p k := by
  obtain ⟨r, hr, hl⟩ := h; exact ⟨r, hr, by unfold Region.Contains at hl ⊢; omega⟩

theorem add_ofNat2 (p : Addr) (a b : Nat) : p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]

theorem eval_ne' {s : S} {z : Bool} (h : s.vg.zf = some z) : I.eval (Rind.X86_64.Cond.vg .ne) s = some (!z) := by
  simp only [Rind.X86_64.isa, Rind.X86_64.eval, VG.X86_64.eval, h, Option.map_some]

theorem limbs_step (w : Nat → BitVec 64) (t : Nat) :
    limbs w (4 * (t + 1)) = limbs w (4 * t) + ((w (32 * t + 0)).toNat + (w (32 * t + 8)).toNat * 2 ^ 29 +
      (w (32 * t + 16)).toNat * 2 ^ 58 + (w (32 * t + 24)).toNat * 2 ^ 87) * 2 ^ (116 * t) := by
  have e : 4 * (t + 1) = 4 * t + 1 + 1 + 1 + 1 := by ring
  rw [e]; simp only [limbs]
  have e0 : 8 * (4 * t) = 32 * t + 0 := by ring
  have e1 : 8 * (4 * t + 1) = 32 * t + 8 := by ring
  have e2 : 8 * (4 * t + 1 + 1) = 32 * t + 16 := by ring
  have e3 : 8 * (4 * t + 1 + 1 + 1) = 32 * t + 24 := by ring
  have p1 : 29 * (4 * t + 1) = 116 * t + 29 := by ring
  have p2 : 29 * (4 * t + 1 + 1) = 116 * t + 58 := by ring
  have p3 : 29 * (4 * t + 1 + 1 + 1) = 116 * t + 87 := by ring
  have p0 : 29 * (4 * t) = 116 * t := by ring
  rw [e0, e1, e2, e3, p0, p1, p2, p3, pow_add, pow_add, pow_add]; ring

set_option maxHeartbeats 4000000 in
theorem step_ok (s₃ s : S) (A N Bp F : Addr) (nF : Nat) (rest : List Region) (ctx : Ctx s₃ A N Bp F nF rest)
    (t : Nat) (ht : t < 9) (hI : Inv s₃ s A N Bp F t) :
    ∃ s', Exec I (.block Rind.X86_64.RsazMul.body) s (bodyTrace A N Bp F t) s' ∧
      I.eval (.vg .ne) s' = some (!decide (t + 1 = 9)) ∧ Inv s₃ s' A N Bp F (t + 1) := by
  have rk := fun p => read_keep (s₃ := s₃) (M := s.vg.mem) (F := F) (p := p) hI.mem
  have hrg : s.vg.rd ++ s.vg.wr = s₃.vg.rd ++ s₃.vg.wr := by rw [hI.rd, hI.wr]
  have hwF : InRegions s.vg.wr F 32 := ⟨⟨F, nF⟩, by rw [hI.wr, ctx.wr]; simp, by simp [Region.Contains]; exact ctx.n32⟩
  have hrF : InRegions (s.vg.rd ++ s.vg.wr) F 32 := by
    obtain ⟨r, hr, hl⟩ := hwF; exact ⟨r, List.mem_append_right _ hr, hl⟩
  have hb32 : 32 * t + 32 + 8 ≤ 320 := by omega
  obtain ⟨s', v, hx, hm, hb', h9, h12_1, h12_2, h12_3, h10_0, h10_1, h10_2, h10_3, hrbx', hr13', hr14', hzf, hfr,
      hx14, hh14, hx15, hh15, hrd, hwr, hlo, Q', hQ', hV⟩ :=
    round_ok s A N (Bp + BitVec.ofNat 64 (32 * t)) F (word320 s₃.vg.mem A) (word320 s₃.vg.mem N)
      (fun c => word320 s₃.vg.mem Bp (32 * t + c)) (fwOf s F) hI.rsi hI.rcx hI.r13 hI.rsp
      (fun c _ h => rk A ctx.hA ctx.hF ctx.sA c h) (by simpa using rk A ctx.hA ctx.hF ctx.sA 0 (by norm_num))
      (fun c _ h => rk N ctx.hN ctx.hF ctx.sN c h) (by simpa using rk N ctx.hN ctx.hF ctx.sN 0 (by norm_num))
      (fun c _ h => by rw [add_ofNat2]; exact rk Bp ctx.hB ctx.hF ctx.sB _ (by omega))
      (rk Bp ctx.hB ctx.hF ctx.sB (32 * t) (by omega))
      (fun _ _ => rfl) (by simp [fwOf])
      (fun c h => by rw [hrg]; exact in_sub ctx.rA c 32 h ctx.hA)
      (fun c h => by rw [hrg]; exact in_sub ctx.rA c 8 h ctx.hA)
      (by rw [hrg]; exact in_sub0 ctx.rA 8 (by norm_num))
      (fun c h => by rw [hrg]; exact in_sub ctx.rN c 32 h ctx.hN)
      (fun c h => by rw [hrg]; exact in_sub ctx.rN c 8 h ctx.hN)
      (by rw [hrg]; exact in_sub0 ctx.rN 8 (by norm_num))
      (fun c h => by rw [hrg, add_ofNat2]; exact in_sub ctx.rB _ 8 (by omega) ctx.hB)
      (by rw [hrg]; exact in_sub ctx.rB _ 8 (by omega) ctx.hB)
      (fun c h => in_sub hrF c 8 h ctx.hF) (in_sub0 hrF 8 (by norm_num)) hwF
      (hI.l14 0 (by norm_num)) (hI.l14 1 (by norm_num)) (hI.l14 2 (by norm_num)) (hI.l14 3 (by norm_num))
      (hI.l15 0 (by norm_num)) (hI.l15 1 (by norm_num)) (hI.l15 2 (by norm_num)) (hI.l15 3 (by norm_num))
      (hI.l10 0 (by norm_num)) (hI.l10 1 (by norm_num)) (hI.l10 2 (by norm_num)) (hI.l10 3 (by norm_num)) hI.rbx
      ctx.bA ctx.bN (fun c hc => ctx.bB _ (by omega)) hI.bnd
      (ctx.za _ (by norm_num) (by norm_num)) (ctx.za _ (by norm_num) (by norm_num)) (ctx.za _ (by norm_num) (by norm_num)) (ctx.za _ (by norm_num) (by norm_num))
      (ctx.zn _ (by norm_num) (by norm_num)) (ctx.zn _ (by norm_num) (by norm_num)) (ctx.zn _ (by norm_num) (by norm_num)) (ctx.zn _ (by norm_num) (by norm_num))
      (by rw [hI.gpr .r8 (by simp)]; exact ctx.hk)
      (fun v c _ h => read_keep (fun y hy => by rw [writeW_other _ _ _ _ (by simpa using hy)]; exact hI.mem y hy)
        ctx.hN ctx.hF ctx.sN c h)
      (9 - t) hI.r14 (by omega) (by omega)
  have fw' : ∀ k, k < 4 → fwOf s' F (8 * k) = qword256 v k := by
    intro k hk; simp only [fwOf, hm]; exact readW_writeW256 _ _ _ k hk
  have fw0 : fwOf s' F 0 = qword256 v 0 := by simpa using fw' 0 (by norm_num)
  have fw8 : fwOf s' F 8 = qword256 v (8 / 8) := by simpa using fw' 1 (by norm_num)
  have fw16 : fwOf s' F 16 = qword256 v (16 / 8) := by simpa using fw' 2 (by norm_num)
  have fw24 : fwOf s' F 24 = qword256 v (24 / 8) := by simpa using fw' 3 (by norm_num)
  have e32 : 32 * (t + 1) = 32 * t + 32 := by ring
  refine ⟨s', Exec.block hx, ?_, ?_⟩
  · rw [eval_ne' hzf]; simp only [Option.some.injEq, Bool.not_inj_iff, decide_eq_decide]; omega
  obtain ⟨Q, hQ, hV0⟩ := hI.val
  have hp : 2 ^ (116 * (t + 1)) = 2 ^ 116 * 2 ^ (116 * t) := by rw [mul_add, mul_one, pow_add]; ring
  exact {
    rsi := (hfr .rsi (by simp)).trans hI.rsi
    rcx := (hfr .rcx (by simp)).trans hI.rcx
    r13 := by
      rw [hr13', add_ofNat2, ← e32]
    rsp := (hfr .rsp (by simp)).trans hI.rsp
    r14 := by rw [hr14', Nat.sub_sub]
    gpr := fun g hg => (hfr g hg).trans (hI.gpr g hg)
    mem := fun y hy => by rw [hm, writeW_other _ _ _ _ (by simpa using hy)]; exact hI.mem y hy
    l14 := fun i hi => by rw [lane_keep hx14 hh14]; exact hI.l14 i hi
    l15 := fun i hi => by rw [lane_keep hx15 hh15]; exact hI.l15 i hi
    l10 := fun i hi => by rw [e32]; interval_cases i; exacts [h10_0, h10_1, h10_2, h10_3]
    rbx := by rw [e32]; exact hrbx'
    bnd := hb'.congr fw8 fw16 fw24
    r9 := by rw [h9, fw0]
    l12 := fun i h1 h4 => by interval_cases i; exacts [h12_1, h12_2, h12_3]
    val := by
      refine ⟨Q + Q' * 2 ^ (116 * t), ?_, ?_⟩
      · rw [hp]
        have h1 := Nat.mul_le_mul_right (2 ^ (116 * t)) (Nat.succ_le_of_lt hQ')
        rw [Nat.succ_mul] at h1
        nlinarith
      · rw [V0_congr (f := fun c => qword256 v (c / 8)) (f' := fwOf s' F) fw8 fw16 fw24, hp, limbs_step]
        linear_combination (2 ^ (116 * t)) * hV + hV0
    rd := hrd.trans hI.rd
    wr := hwr.trans hI.wr
    lo := hlo.trans hI.lo }

/-! ## The routine -/

theorem qword_readW (M : Mem) (a : Addr) (i : Nat) (hi : i < 4) :
    qword256 (M.readW a 256) i = M.readW (a + BitVec.ofNat 64 (8 * i)) 64 := by
  have h := readW_extract M a 256 (8 * i) 8 (by norm_num) (by omega)
  rw [← h]; simp only [qword256]; congr 1; omega

theorem eval_e' {s : S} {z : Bool} (h : s.vg.zf = some z) : I.eval (Rind.X86_64.Cond.vg .e) s = some z := by
  simp only [Rind.X86_64.isa, Rind.X86_64.eval, VG.X86_64.eval, h, Option.map_some]

/-- `a` unless it crosses a page, when the routine swaps it with `b`. -/
def aOf (a b : Addr) : Addr := if pageOf a = 0 then a else b

/-- `b` unless `a` crosses a page. -/
def bOf (a b : Addr) : Addr := if pageOf a = 0 then b else a

/-- The stack pointer after the branch: the frame of the copy of `m` if it crosses a page. -/
def sp2Of (sp0 m : Addr) : Addr := if pageOf m = 0 then sp0 - 112#64 else frameC (sp0 - 112#64)

/-- Where the rounds read `m`: in place, or its copy if it crosses a page. -/
def nOf (sp0 m : Addr) : Addr := if pageOf m = 0 then m else frameC (sp0 - 112#64) + 64#64

/-- The branch's trace. -/
def brTrace (sp0 m : Addr) : List Leak :=
  if pageOf m = 0 then [.branch true] else .branch false :: copyTrace m (frameC (sp0 - 112#64))

/-- After the branch: the stack at `sp2Of`, `rcx` at `m` or its copy, which holds `m`'s words, and memory but the
copy as it was. -/
structure Mid (s₁ s₂ : S) (sp0 m : Addr) (n : Nat) (rest : List Region) : Prop where
  rsp : s₂.vg.gpr .rsp = sp2Of sp0 m
  rcx : s₂.vg.gpr .rcx = nOf sp0 m + 128#64
  wr : s₂.vg.wr = ⟨sp2Of sp0 m, n + (sp0.toNat - (sp2Of sp0 m).toNat)⟩ :: rest
  sp2 : sp0.toNat ≤ (sp2Of sp0 m).toNat + 943
  sp2' : (sp2Of sp0 m).toNat + 112 ≤ sp0.toNat
  mem : ∀ y, y.toNat < (sp2Of sp0 m).toNat ∨ sp0.toNat ≤ y.toNat + 48 → s₂.vg.mem y = s₁.vg.mem y
  nloc : nOf sp0 m = m ∨ (nOf sp0 m = sp2Of sp0 m + 64#64 ∧ (sp2Of sp0 m).toNat + 432 ≤ sp0.toNat)
  nw : ∀ c, c % 8 = 0 → c < 320 → word320 s₂.vg.mem (nOf sp0 m) c = word320 s₁.vg.mem m c
  xmm : ∀ x, s₂.vg.xmm x = 0
  ymmHi : ∀ x, s₂.vg.ymmHi x = 0
  gpr : ∀ g, g ≠ .rsp → g ≠ .rcx → s₂.vg.gpr g = s₁.vg.gpr g
  rd : s₂.vg.rd = s₁.vg.rd
  lo : s₂.lo = s₁.lo

set_option maxHeartbeats 1000000 in
theorem branch_ok (s s₁ : S) (sp0 : Addr) (n : Nat) (rest : List Region) (P : Pro s s₁ sp0 n rest)
    (hlo : s.lo.toNat + 1024 ≤ sp0.toNat) (rM : ⟨s.vg.gpr .rcx, 320⟩ ∈ s.vg.rd ++ rest)
    (hM : (s.vg.gpr .rcx).toNat + 320 ≤ 2 ^ 64)
    (hz : ∀ c, c % 8 = 0 → 288 ≤ c → c < 320 → word320 s₁.vg.mem (s.vg.gpr .rcx) c = 0) :
    ∃ s₂, Exec I (.ite (.vg .e) (.block []) (.block Rind.X86_64.RsazMul.copy)) s₁
      (brTrace sp0 (s.vg.gpr .rcx)) s₂ ∧ Mid s₁ s₂ sp0 (s.vg.gpr .rcx) n rest := by
  have hsp1 : (sp0 - 112#64).toNat = sp0.toNat - 112 := by bv_omega
  have hzf := P.zf
  have hrc := P.rcx
  generalize hmc : s.vg.gpr .rcx = m at *
  by_cases hc : pageOf m = 0
  · have e1 : sp2Of sp0 m = sp0 - 112#64 := by unfold sp2Of; rw [ite_eq_left hc]
    have e2 : nOf sp0 m = m := by unfold nOf; rw [ite_eq_left hc]
    have et : brTrace sp0 m = [.branch true] := by unfold brTrace; rw [ite_eq_left hc]
    refine ⟨s₁, ?_, ?_⟩
    · rw [et]; exact Exec.iteT (by rw [eval_e' hzf]; simp [hc]) (Exec.block rfl)
    · exact {
        rsp := by rw [P.rsp, e1]
        rcx := by rw [hrc, e2]
        wr := by rw [P.wr, e1, hsp1]; congr 2; omega
        sp2 := by rw [e1, hsp1]; omega
        sp2' := by rw [e1, hsp1]; omega
        mem := fun _ _ => rfl
        nloc := Or.inl e2
        nw := fun c _ _ => by rw [e2]
        xmm := P.xmm
        ymmHi := P.ymmHi
        gpr := fun _ _ _ => rfl
        rd := rfl
        lo := rfl }
  · have e1 : sp2Of sp0 m = frameC (sp0 - 112#64) := by unfold sp2Of; rw [ite_eq_right hc]
    have e2 : nOf sp0 m = frameC (sp0 - 112#64) + 64#64 := by unfold nOf; rw [ite_eq_right hc]
    have et : brTrace sp0 m = .branch false :: copyTrace m (frameC (sp0 - 112#64)) := by unfold brTrace; rw [ite_eq_right hc]
    have hfc := frameC_toNat (sp1 := sp0 - 112#64) (by omega)
    rw [hsp1] at hfc
    have f1 : (frameC (sp0 - 112#64)).toNat + 432 ≤ sp0.toNat := by omega
    have f2 : sp0.toNat ≤ (frameC (sp0 - 112#64)).toNat + 943 := by omega
    obtain ⟨s₂, hx, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := copy_ok s₁ (sp0 - 112#64) m (n + 112) rest P.rsp P.wr
      (by rw [P.lo, hsp1]; omega) (by omega) hrc P.xmm P.ymmHi (by rw [P.rd]; exact rM) hM
    generalize frameC (sp0 - 112#64) = fC at *
    refine ⟨s₂, ?_, ?_⟩
    · rw [et]; exact Exec.iteF (by rw [eval_e' hzf]; rw [beq_false_of_ne hc]) (Exec.block hx)
    · exact {
        rsp := by rw [h1, e1]
        rcx := by rw [h2, e2, BitVec.add_assoc]; rfl
        wr := by rw [h3, e1, hsp1]; congr 2; omega
        sp2 := by rw [e1]; omega
        sp2' := by rw [e1]; omega
        mem := fun y hy => by
          rw [e1] at hy
          rw [h4, writesRev_other _ _ _ _ (by norm_num) (by simp only [List.length_cons, List.length_nil]; bv_omega)]
        nloc := Or.inr ⟨by rw [e2, e1], by rw [e1]; exact f1⟩
        nw := fun c c8 c320 => by
          rw [e2, h4]
          obtain ⟨j, rfl⟩ : ∃ j, c = 8 * j := ⟨c / 8, by omega⟩
          by_cases hj : j < 36
          · rw [word320, ite_eq_left c320, word320, ite_eq_left c320,
              writesRev_read _ _ _ (by norm_num) j (by simp only [List.length_cons, List.length_nil]; omega)]
            have hg : [0#256, mrow s₁ m 8, mrow s₁ m 7, mrow s₁ m 6, mrow s₁ m 5, mrow s₁ m 4, mrow s₁ m 3,
                mrow s₁ m 2, mrow s₁ m 1, mrow s₁ m 0].reverse.getD (j / 4) 0 = mrow s₁ m (j / 4) := by
              have : j / 4 < 9 := by omega
              generalize j / 4 = q at *
              interval_cases q <;> rfl
            rw [hg, mrow, qword_readW _ _ _ (by omega), off_off]
            congr 3; omega
          · rw [hz (8 * j) c8 (by omega) c320, word320, ite_eq_left c320,
              writesRev_read _ _ _ (by norm_num) j (by simp only [List.length_cons, List.length_nil]; omega)]
            have hg : [0#256, mrow s₁ m 8, mrow s₁ m 7, mrow s₁ m 6, mrow s₁ m 5, mrow s₁ m 4, mrow s₁ m 3,
                mrow s₁ m 2, mrow s₁ m 1, mrow s₁ m 0].reverse.getD (j / 4) 0 = 0#256 := by
              have : j / 4 = 9 := by omega
              rw [this]; rfl
            rw [hg]; simp [qword256]
        xmm := h5
        ymmHi := h6
        gpr := h9
        rd := by rw [h7]
        lo := h8 }

/-- `p`'s 320 bytes lie off the 1024 bytes below `sp`, where the routine's frame lies. -/
def Off (p sp : Addr) : Prop := p.toNat + 320 + 1024 ≤ sp.toNat ∨ sp.toNat ≤ p.toNat

/-- Two arrays of 320 bytes apart. -/
def Sep (p q : Addr) : Prop := p.toNat + 320 ≤ q.toNat ∨ q.toNat + 320 ≤ p.toNat

theorem pushes_other (M : Mem) (sp0 y : Addr) (g : Reg → BitVec 64) (hsp : 48 ≤ sp0.toNat)
    (hy : y.toNat + 48 < sp0.toNat ∨ sp0.toNat ≤ y.toNat) : pushes M sp0 g y = M y := by
  unfold pushes
  repeat rw [writeW_other _ _ _ _ (by simp only [Nat.reduceDiv]; bv_omega)]

theorem pushes_saved' (M : Mem) (sp0 : Addr) (g : Reg → BitVec 64) (hsp : 48 ≤ sp0.toNat) :
    (pushes M sp0 g).readW (sp0 + 18446744073709551568#64) 64 = g .r15 ∧
      (pushes M sp0 g).readW (sp0 + 18446744073709551576#64) 64 = g .r14 ∧
      (pushes M sp0 g).readW (sp0 + 18446744073709551584#64) 64 = g .r13 ∧
      (pushes M sp0 g).readW (sp0 + 18446744073709551592#64) 64 = g .r12 ∧
      (pushes M sp0 g).readW (sp0 + 18446744073709551600#64) 64 = g .rbp ∧
      (pushes M sp0 g).readW (sp0 + 18446744073709551608#64) 64 = g .rbx := by
  have e1 : sp0 + 18446744073709551568#64 = sp0 - 8 - 8 - 8 - 8 - 8 - 8 := by bv_omega
  have e2 : sp0 + 18446744073709551576#64 = sp0 - 8 - 8 - 8 - 8 - 8 := by bv_omega
  have e3 : sp0 + 18446744073709551584#64 = sp0 - 8 - 8 - 8 - 8 := by bv_omega
  have e4 : sp0 + 18446744073709551592#64 = sp0 - 8 - 8 - 8 := by bv_omega
  have e5 : sp0 + 18446744073709551600#64 = sp0 - 8 - 8 := by bv_omega
  have e6 : sp0 + 18446744073709551608#64 = sp0 - 8 := by bv_omega
  rw [e1, e2, e3, e4, e5, e6]
  unfold pushes
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    repeat (first
      | rw [readW_writeW_self]
      | rw [readW_writeW_sep _ _ _ _ (by unfold Apart; constructor <;> bv_omega)])

theorem lose_keep (m : Mem) (a y : Addr) (n : Nat) (u : Nat → BitVec 64) (h : n ≤ (y - a).toNat) :
    lose m a n u y = m y := by
  simp only [lose]; split <;> first | rfl | omega

theorem limbs_congr {f g : Nat → BitVec 64} (n : Nat) (h : ∀ k, k < n → f (8 * k) = g (8 * k)) :
    limbs f n = limbs g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [limbs]; rw [ih (fun k hk => h k (by omega)), h n (by omega)]

theorem chain_eq (M : Mem) (R : Addr) (w0 w1 w2 w3 w4 w5 w6 w7 w8 : BitVec 256) :
    ((((((((M.writeW R w0).writeW (R + 32#64) w1).writeW (R + 64#64) w2).writeW (R + 96#64) w3).writeW
      (R + 128#64) w4).writeW (R + 160#64) w5).writeW (R + 192#64) w6).writeW (R + 224#64) w7).writeW
        (R + 256#64) w8 = writesRev M R [w8, w7, w6, w5, w4, w3, w2, w1, w0] := by
  simp only [writesRev, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul, ofNat_zero, add_zero']
  rfl

/-- An array's words through the setup's two stores: the frame's, apart from it, and `r`'s last row, which is
the array or apart from it, its last four words zero. -/
theorem arr_keep (M M0 : Mem) (R F X : Addr) (hX : X.toNat + 320 ≤ 2 ^ 64) (hR : R.toNat + 320 ≤ 2 ^ 64)
    (hF : F.toNat + 32 ≤ 2 ^ 64) (sXF : X.toNat + 320 ≤ F.toNat ∨ F.toNat + 32 ≤ X.toNat) (sRX : R = X ∨ Sep R X)
    (k2 : ∀ c, c % 8 = 0 → c < 320 → word320 M X c = word320 M0 X c)
    (z : ∀ c, c % 8 = 0 → 288 ≤ c → c < 320 → word320 M0 X c = 0) (c : Nat) (c8 : c % 8 = 0) :
    word320 ((M.writeW F 0#256).writeW (R + 288#64) 0#256) X c = word320 M0 X c := by
  by_cases c320 : c < 320
  · have hc : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat]; omega
    by_cases hd : R = X ∧ 288 ≤ c
    · obtain ⟨rfl, h288⟩ := hd
      rw [z c c8 h288 c320, word320, ite_eq_left c320]
      have e : R + BitVec.ofNat 64 c = R + 288#64 + BitVec.ofNat 64 (8 * ((c - 288) / 8)) := by
        rw [show (288#64 : BitVec 64) = BitVec.ofNat 64 288 from rfl, off_off]; congr 2; omega
      rw [e, readW_writeW256 _ _ _ _ (by omega)]
      simp [qword256]
    · rw [← k2 c c8 c320, word320, ite_eq_left c320, word320, ite_eq_left c320]
      rw [readW_writeW_disj _ _ _ _ _ ?_, readW_writeW_disj _ _ _ _ _ ?_]
      · simp only [Nat.reduceDiv]; unfold Sep at sRX; bv_omega
      · simp only [Nat.reduceDiv]; unfold Sep at sRX
        rcases sRX with rfl | sRX
        · have : c < 288 := by omega
          bv_omega
        · bv_omega
  · simp only [word320, c320, ite_false]

/-- What the routine requires: the stack's head region at `rsp`, with 1024 bytes below it above `lo`; `r` writable;
`a`, `b`, and `m` readable; each of the four 320 bytes long, off the frame; `r` is `a` or apart from it, likewise
`b`, and apart from `m`; their 36 limbs within the bounds and their last four words zero; `k` is `-m⁻¹ mod 2^29`;
and `a` times `b` small enough that the result's 36 limbs hold it. -/
structure Pre (s : S) (n : Nat) (rest : List Region) : Prop where
  wr : s.vg.wr = ⟨s.vg.gpr .rsp, n⟩ :: rest
  lo : s.lo.toNat + 1024 ≤ (s.vg.gpr .rsp).toNat
  rR : ⟨s.vg.gpr .rdi, 320⟩ ∈ rest
  rA : ⟨s.vg.gpr .rsi, 320⟩ ∈ s.vg.rd ++ rest
  rB : ⟨s.vg.gpr .rdx, 320⟩ ∈ s.vg.rd ++ rest
  rM : ⟨s.vg.gpr .rcx, 320⟩ ∈ s.vg.rd ++ rest
  hR : (s.vg.gpr .rdi).toNat + 320 ≤ 2 ^ 64
  hA : (s.vg.gpr .rsi).toNat + 320 ≤ 2 ^ 64
  hB : (s.vg.gpr .rdx).toNat + 320 ≤ 2 ^ 64
  hM : (s.vg.gpr .rcx).toNat + 320 ≤ 2 ^ 64
  oR : Off (s.vg.gpr .rdi) (s.vg.gpr .rsp)
  oA : Off (s.vg.gpr .rsi) (s.vg.gpr .rsp)
  oB : Off (s.vg.gpr .rdx) (s.vg.gpr .rsp)
  oM : Off (s.vg.gpr .rcx) (s.vg.gpr .rsp)
  sA : s.vg.gpr .rdi = s.vg.gpr .rsi ∨ Sep (s.vg.gpr .rdi) (s.vg.gpr .rsi)
  sB : s.vg.gpr .rdi = s.vg.gpr .rdx ∨ Sep (s.vg.gpr .rdi) (s.vg.gpr .rdx)
  sM : Sep (s.vg.gpr .rdi) (s.vg.gpr .rcx)
  bA : ∀ k, k < 36 → (word320 s.vg.mem (s.vg.gpr .rsi) (8 * k)).toNat ≤ 671088640
  bB : ∀ k, k < 36 → (word320 s.vg.mem (s.vg.gpr .rdx) (8 * k)).toNat ≤ 671088640
  bM : ∀ k, k < 36 → (word320 s.vg.mem (s.vg.gpr .rcx) (8 * k)).toNat ≤ 536870911
  zA : ∀ k, 36 ≤ k → k < 40 → word320 s.vg.mem (s.vg.gpr .rsi) (8 * k) = 0
  zB : ∀ k, 36 ≤ k → k < 40 → word320 s.vg.mem (s.vg.gpr .rdx) (8 * k) = 0
  zM : ∀ k, 36 ≤ k → k < 40 → word320 s.vg.mem (s.vg.gpr .rcx) (8 * k) = 0
  hk : ((s.vg.gpr .r8).toNat * (word320 s.vg.mem (s.vg.gpr .rcx) 0).toNat + 1) % 2 ^ 29 = 0
  lt : limbs (word320 s.vg.mem (s.vg.gpr .rsi)) 36 * limbs (word320 s.vg.mem (s.vg.gpr .rdx)) 36 +
    limbs (word320 s.vg.mem (s.vg.gpr .rcx)) 36 * 2 ^ 1044 < 2 ^ 2088

/-- What the routine ensures: `r`'s 36 limbs, each within `2^29 + 63` and its last four words zero, are `a` times
`b` plus a multiple of `m`, over `2^1044`; memory but `r` and the frame is as it was; the general registers but
`rax`, `rcx`, `rdx`, `rsi`, `rdi`, and `r9`–`r11` are as they were, the stack pointer and those the System V ABI
makes the callee save among them; and the regions and `lo` are as they were. -/
structure Post (s s' : S) : Prop where
  bnd : ∀ k, k < 36 → (word320 s'.vg.mem (s.vg.gpr .rdi) (8 * k)).toNat ≤ 536870975
  top : ∀ k, 36 ≤ k → k < 40 → word320 s'.vg.mem (s.vg.gpr .rdi) (8 * k) = 0
  val : ∃ Q, Q < 2 ^ 1044 ∧ limbs (word320 s'.vg.mem (s.vg.gpr .rdi)) 36 * 2 ^ 1044 =
    limbs (word320 s.vg.mem (s.vg.gpr .rsi)) 36 * limbs (word320 s.vg.mem (s.vg.gpr .rdx)) 36 +
      limbs (word320 s.vg.mem (s.vg.gpr .rcx)) 36 * Q
  keeps : ∀ y, 320 ≤ (y - s.vg.gpr .rdi).toNat →
    y.toNat + 1024 ≤ (s.vg.gpr .rsp).toNat ∨ (s.vg.gpr .rsp).toNat ≤ y.toNat → s'.vg.mem y = s.vg.mem y
  gpr : ∀ g, g ∉ [.rax, .rcx, .rdx, .rsi, .rdi, .r9, .r10, .r11] → s'.vg.gpr g = s.vg.gpr g
  rd : s'.vg.rd = s.vg.rd
  wr : s'.vg.wr = s.vg.wr
  lo : s'.lo = s.lo

/-- The routine's trace, of its pointers and the stack pointer alone. -/
def traceOf (R a b m sp0 : Addr) : List Leak :=
  proTrace sp0 ++ (brTrace sp0 m ++ (setupTrace (bOf a b) (frame64 (sp2Of sp0 m)) R ++
    (loopTrace (bodyTrace (aOf a b) (nOf sp0 m) (bOf a b) (frame64 (sp2Of sp0 m))) 1 0 8 ++
      (trN R (frame64 (sp2Of sp0 m)) ++ epiTrace sp0))))

/-- The routine's trace from `s`. -/
def trace (s : S) : List Leak :=
  traceOf (s.vg.gpr .rdi) (s.vg.gpr .rsi) (s.vg.gpr .rdx) (s.vg.gpr .rcx) (s.vg.gpr .rsp)

set_option maxHeartbeats 4000000 in
/-- `rsaz_1024_mul_avx2` meets its contract, on `trace`. -/
theorem rsaz_1024_mul_avx2_correct (s : S) (n : Nat) (rest : List Region) (h : Pre s n rest) :
    ∃ s', Exec I Rind.X86_64.RsazMul.prog s (trace s) s' ∧ Post s s' := by
  obtain ⟨hwr, hlo, rR, rA, rB, rM, hR, hA, hB, hM, oR, oA, oB, oM, sA, sB, sM, bA, bB, bM, zA, zB, zM, hk, hlt⟩ := h
  have hsp48 : 48 ≤ (s.vg.gpr .rsp).toNat := by omega
  obtain ⟨s₁, hx₁, P⟩ := prologue_case s (s.vg.gpr .rsp) n rest rfl hwr (by omega) (by omega)
  have far1 : ∀ y : Addr, y.toNat + 48 < (s.vg.gpr .rsp).toNat ∨ (s.vg.gpr .rsp).toNat ≤ y.toNat →
      s₁.vg.mem y = s.vg.mem y := fun y hy => by rw [P.mem]; exact pushes_other _ _ _ _ hsp48 hy
  have offw : ∀ (X : Addr) (M : Mem), X.toNat + 320 ≤ 2 ^ 64 → Off X (s.vg.gpr .rsp) →
      (∀ y : Addr, y.toNat + 1024 ≤ (s.vg.gpr .rsp).toNat ∨ (s.vg.gpr .rsp).toNat ≤ y.toNat → M y = s.vg.mem y) →
      ∀ c, c % 8 = 0 → word320 M X c = word320 s.vg.mem X c := by
    intro X M hX oX hMy c c8
    unfold word320; split
    · apply readW_congr; intro k hk; apply hMy
      have : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat]; omega
      have : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
      unfold Off at oX; bv_omega
    · rfl
  obtain ⟨s₂, hx₂, Md⟩ := branch_ok s s₁ (s.vg.gpr .rsp) n rest P (by omega) rM hM
    (fun c c8 c288 c320 => by
      rw [offw _ _ hM oM (fun y hy => far1 y (by omega)) c c8]
      obtain ⟨k, rfl⟩ : ∃ k, c = 8 * k := ⟨c / 8, by omega⟩
      exact zM k (by omega) (by omega))
  have P_rdi := P.rdi
  have P_rsi := P.rsi
  have P_r13 := P.r13
  have P_mem := P.mem
  change s₁.vg.gpr .rsi = aOf (s.vg.gpr .rsi) (s.vg.gpr .rdx) + 128#64 at P_rsi
  change s₁.vg.gpr .r13 = bOf (s.vg.gpr .rsi) (s.vg.gpr .rdx) at P_r13
  have P_rbp := P.rbp
  have P_gpr := P.gpr
  have P_rd := P.rd
  have P_lo := P.lo
  have Md_sp2 := Md.sp2
  have Md_sp2' := Md.sp2'
  -- `a` and `b` as the routine orders them.
  have pA : (aOf (s.vg.gpr .rsi) (s.vg.gpr .rdx)).toNat + 320 ≤ 2 ^ 64 ∧
      ⟨aOf (s.vg.gpr .rsi) (s.vg.gpr .rdx), 320⟩ ∈ s.vg.rd ++ rest ∧
      Off (aOf (s.vg.gpr .rsi) (s.vg.gpr .rdx)) (s.vg.gpr .rsp) ∧
      (s.vg.gpr .rdi = aOf (s.vg.gpr .rsi) (s.vg.gpr .rdx) ∨ Sep (s.vg.gpr .rdi) (aOf (s.vg.gpr .rsi) (s.vg.gpr .rdx))) ∧
      (∀ k, k < 36 → (word320 s.vg.mem (aOf (s.vg.gpr .rsi) (s.vg.gpr .rdx)) (8 * k)).toNat ≤ 671088640) ∧
      (∀ k, 36 ≤ k → k < 40 → word320 s.vg.mem (aOf (s.vg.gpr .rsi) (s.vg.gpr .rdx)) (8 * k) = 0) := by
    unfold aOf; split
    · exact ⟨hA, rA, oA, sA, bA, zA⟩
    · exact ⟨hB, rB, oB, sB, bB, zB⟩
  have pB : (bOf (s.vg.gpr .rsi) (s.vg.gpr .rdx)).toNat + 320 ≤ 2 ^ 64 ∧
      ⟨bOf (s.vg.gpr .rsi) (s.vg.gpr .rdx), 320⟩ ∈ s.vg.rd ++ rest ∧
      Off (bOf (s.vg.gpr .rsi) (s.vg.gpr .rdx)) (s.vg.gpr .rsp) ∧
      (s.vg.gpr .rdi = bOf (s.vg.gpr .rsi) (s.vg.gpr .rdx) ∨ Sep (s.vg.gpr .rdi) (bOf (s.vg.gpr .rsi) (s.vg.gpr .rdx))) ∧
      (∀ k, k < 36 → (word320 s.vg.mem (bOf (s.vg.gpr .rsi) (s.vg.gpr .rdx)) (8 * k)).toNat ≤ 671088640) ∧
      (∀ k, 36 ≤ k → k < 40 → word320 s.vg.mem (bOf (s.vg.gpr .rsi) (s.vg.gpr .rdx)) (8 * k) = 0) := by
    unfold bOf; split
    · exact ⟨hB, rB, oB, sB, bB, zB⟩
    · exact ⟨hA, rA, oA, sA, bA, zA⟩
  have prod : limbs (word320 s.vg.mem (aOf (s.vg.gpr .rsi) (s.vg.gpr .rdx))) 36 *
      limbs (word320 s.vg.mem (bOf (s.vg.gpr .rsi) (s.vg.gpr .rdx))) 36 =
      limbs (word320 s.vg.mem (s.vg.gpr .rsi)) 36 * limbs (word320 s.vg.mem (s.vg.gpr .rdx)) 36 := by
    unfold aOf bOf; split
    · rfl
    · exact Nat.mul_comm _ _
  -- The setup.
  obtain ⟨s₃, hx₃, St⟩ := setup_ok s₂ (sp2Of (s.vg.gpr .rsp) (s.vg.gpr .rcx)) (bOf (s.vg.gpr .rsi) (s.vg.gpr .rdx))
    (s.vg.gpr .rdi) (n + ((s.vg.gpr .rsp).toNat - (sp2Of (s.vg.gpr .rsp) (s.vg.gpr .rcx)).toNat)) rest Md.rsp Md.wr
    (by rw [Md.lo, P_lo]; omega) (by omega)
    (by rw [Md.gpr .r13 (by decide) (by decide)]; exact P_r13)
    (by rw [Md.gpr .rdi (by decide) (by decide)]; exact P_rdi)
    Md.xmm Md.ymmHi (by rw [Md.rd, P_rd]; exact pB.2.1) pB.1 rR hR
  have S_rsp := St.rsp
  have S_wr := St.wr
  have S_mem := St.mem
  have S_rbx := St.rbx
  have S_x10 := St.x10
  have S_h10 := St.h10
  have S_x15 := St.x15
  have S_h15 := St.h15
  have S_xz := St.xz
  have S_hz := St.hz
  have S_r9 := St.r9
  have S_r14 := St.r14
  have S_gpr := St.gpr
  have S_rd := St.rd
  have S_lo := St.lo
  rw [Md.rsp] at S_rsp S_wr S_mem
  have Md_mem := Md.mem
  have Md_nloc := Md.nloc
  have Md_nw := Md.nw
  have Md_gpr := Md.gpr
  have Md_rd := Md.rd
  have Md_lo := Md.lo
  have Md_rcx := Md.rcx
  have hF := frame64_toNat (sp2Of (s.vg.gpr .rsp) (s.vg.gpr .rcx))
  unfold trace traceOf
  generalize sp2Of (s.vg.gpr .rsp) (s.vg.gpr .rcx) = sp2 at *
  generalize frame64 sp2 = F at *
  generalize nOf (s.vg.gpr .rsp) (s.vg.gpr .rcx) = N at *
  generalize aOf (s.vg.gpr .rsi) (s.vg.gpr .rdx) = A at *
  generalize bOf (s.vg.gpr .rsi) (s.vg.gpr .rdx) = Bp at *
  generalize hsp0 : s.vg.gpr .rsp = sp0 at *
  generalize hRd : s.vg.gpr .rdi = R at *
  generalize hmc : s.vg.gpr .rcx = m at *
  obtain ⟨hA', rA', oA', sA', bA', zA'⟩ := pA
  obtain ⟨hB', rB', oB', sB', bB', zB'⟩ := pB
  have oR' := oR
  unfold Off at oR'
  have hF1 : F.toNat ≤ sp2.toNat := by rw [hF]; exact Nat.div_mul_le_self _ _
  have hF2 : sp2.toNat ≤ F.toNat + 63 := by rw [hF]; omega
  have far2 : ∀ y : Addr, y.toNat + 1024 ≤ sp0.toNat ∨ sp0.toNat ≤ y.toNat → s₂.vg.mem y = s.vg.mem y := by
    intro y hy; rw [Md_mem y (by omega), far1 y (by omega)]
  have zc : ∀ (X : Addr) (M : Mem), (∀ k, 36 ≤ k → k < 40 → word320 M X (8 * k) = 0) →
      ∀ c, c % 8 = 0 → 288 ≤ c → c < 320 → word320 M X c = 0 := by
    intro X M z c c8 c288 c320
    obtain ⟨k, rfl⟩ : ∃ k, c = 8 * k := ⟨c / 8, by omega⟩
    exact z k (by omega) (by omega)
  have sF : ∀ X : Addr, Off X sp0 → X.toNat + 320 ≤ F.toNat ∨ F.toNat + 32 ≤ X.toNat := by
    intro X h; unfold Off at h; omega
  -- The arrays' words after the setup: the input's.
  have wA : ∀ c, c % 8 = 0 → word320 s₃.vg.mem A c = word320 s.vg.mem A c := by
    rw [S_mem]
    exact arr_keep _ _ R F A hA' hR (by omega) (sF A oA') sA' (fun c c8 _ => offw A _ hA' oA' far2 c c8)
      (zc A _ zA')
  have wB : ∀ c, c % 8 = 0 → word320 s₃.vg.mem Bp c = word320 s.vg.mem Bp c := by
    rw [S_mem]
    exact arr_keep _ _ R F Bp hB' hR (by omega) (sF Bp oB') sB' (fun c c8 _ => offw Bp _ hB' oB' far2 c c8)
      (zc Bp _ zB')
  have pN : N.toNat + 320 ≤ 2 ^ 64 ∧ (N.toNat + 320 ≤ F.toNat ∨ F.toNat + 32 ≤ N.toNat) ∧
      InRegions (s₃.vg.rd ++ s₃.vg.wr) N 320 ∧ ∀ c, c % 8 = 0 → word320 s₃.vg.mem N c = word320 s.vg.mem m c := by
    rw [S_rd, Md_rd, P_rd, S_wr, S_mem]
    rcases Md_nloc with rfl | ⟨hN, hN'⟩
    · exact ⟨hM, sF _ oM, ⟨_, mem_wr rM, by simp [Region.Contains]⟩,
        arr_keep _ _ R F N hM hR (by omega) (sF N oM) (Or.inr sM) (fun c c8 _ => offw N _ hM oM far2 c c8)
          (zc N _ zM)⟩
    · have hNt : N.toNat = sp2.toNat + 64 := by rw [hN]; bv_omega
      refine ⟨by omega, by omega, ⟨_, List.mem_append_right _ List.mem_cons_self, ?_⟩,
        arr_keep _ _ R F N (by omega) hR (by omega) (Or.inr (by omega)) (Or.inr (by unfold Sep; omega))
          (fun c c8 c320 => (Md_nw c c8 c320).trans (offw m _ hM oM (fun y hy => far1 y (by omega)) c c8))
          (zc m _ zM)⟩
      simp only [Region.Contains]; bv_omega
  obtain ⟨hN1, sN', rN', wN⟩ := pN
  clear Md_nloc
  have ctx : Ctx s₃ A N Bp F (n + (sp0.toNat - sp2.toNat) + (sp2.toNat - F.toNat)) rest := {
    wr := S_wr
    n32 := by omega
    hF := by omega
    hA := hA'
    hN := hN1
    hB := hB'
    sA := sF A oA'
    sN := sN'
    sB := sF Bp oB'
    rA := by rw [S_wr, S_rd, Md_rd, P_rd]; exact ⟨_, mem_wr rA', by simp [Region.Contains]⟩
    rN := rN'
    rB := by rw [S_wr, S_rd, Md_rd, P_rd]; exact ⟨_, mem_wr rB', by simp [Region.Contains]⟩
    bA := fun c c8 => by
      rw [wA c c8]
      by_cases c320 : c < 320
      · obtain ⟨k, rfl⟩ : ∃ k, c = 8 * k := ⟨c / 8, by omega⟩
        by_cases hk36 : k < 36
        · exact bA' k hk36
        · rw [zA' k (by omega) (by omega)]; simp
      · simp [word320, c320]
    bN := fun c c8 => by
      rw [wN c c8]
      by_cases c320 : c < 320
      · obtain ⟨k, rfl⟩ : ∃ k, c = 8 * k := ⟨c / 8, by omega⟩
        by_cases hk36 : k < 36
        · exact bM k hk36
        · rw [zM k (by omega) (by omega)]; simp
      · simp [word320, c320]
    bB := fun c c8 => by
      rw [wB c c8]
      by_cases c320 : c < 320
      · obtain ⟨k, rfl⟩ : ∃ k, c = 8 * k := ⟨c / 8, by omega⟩
        by_cases hk36 : k < 36
        · exact bB' k hk36
        · rw [zB' k (by omega) (by omega)]; simp
      · simp [word320, c320]
    za := fun c c8 c288 => by
      rw [wA c c8]
      by_cases c320 : c < 320
      · exact zc A _ zA' c c8 c288 c320
      · simp [word320, c320]
    zn := fun c c8 c288 => by
      rw [wN c c8]
      by_cases c320 : c < 320
      · exact zc m _ zM c c8 c288 c320
      · simp [word320, c320]
    hk := by
      rw [S_gpr .r8 (by decide), Md_gpr .r8 (by decide) (by decide), P_gpr .r8 (by decide), wN 0 (by norm_num)]
      exact hk }
  clear sA sB sA' sB'
  -- The loop's start.
  have lz : ∀ x, x ≠ .xmm10 → x ≠ .xmm15 → ∀ i, lanes s₃.vg x i = 0 := by
    intro x h1 h2 i
    simp only [lanes, VG.X86_64.State.ymm, S_xz x h1 h2, S_hz x h1 h2, zero_app]
    simp [qword256]
  have fz : ∀ k, k < 4 → fwOf s₃ F (8 * k) = 0 := by
    intro k hk
    have : (BitVec.ofNat 64 (8 * k)).toNat = 8 * k := by rw [BitVec.toNat_ofNat]; omega
    simp only [fwOf, S_mem]
    rw [readW_writeW_disj _ _ _ _ _ (by simp only [Nat.reduceDiv]; bv_omega), readW_writeW256 _ _ _ k hk]
    simp [qword256]
  have fz0 : fwOf s₃ F 0 = 0 := by simpa using fz 0 (by norm_num)
  have fz8 : fwOf s₃ F 8 = 0 := by simpa using fz 1 (by norm_num)
  have fz16 : fwOf s₃ F 16 = 0 := by simpa using fz 2 (by norm_num)
  have fz24 : fwOf s₃ F 24 = 0 := by simpa using fz 3 (by norm_num)
  have hb0 : s₂.vg.mem.readW Bp 64 = word320 s₃.vg.mem Bp 0 := by
    rw [wB 0 rfl, ← offw Bp _ hB' oB' far2 0 rfl]; simp [word320]
  have bnd0 : Bnd0 (lanes s₃.vg) s₃.vg.gpr (fwOf s₃ F) := by
    constructor <;> first
      | (rw [S_r9]; decide)
      | (rw [fz8]; decide)
      | (rw [fz16]; decide)
      | (rw [fz24]; decide)
      | (rw [lz _ (by decide) (by decide)]; decide)
  have hV0 : V0 (lanes s₃.vg) s₃.vg.gpr (fwOf s₃ F) = 0 := by
    simp only [V0, S_r9, fz8, fz16, fz24, lz .xmm1 (by decide) (by decide), lz .xmm2 (by decide) (by decide),
      lz .xmm3 (by decide) (by decide), lz .xmm4 (by decide) (by decide), lz .xmm5 (by decide) (by decide),
      lz .xmm6 (by decide) (by decide), lz .xmm7 (by decide) (by decide), lz .xmm8 (by decide) (by decide)]
    rfl
  have I₀ : Inv s₃ s₃ A N Bp F 0 := {
    rsi := by rw [S_gpr .rsi (by decide), Md_gpr .rsi (by decide) (by decide)]; exact P_rsi
    rcx := by rw [S_gpr .rcx (by decide)]; exact Md_rcx
    r13 := by rw [S_gpr .r13 (by decide), Md_gpr .r13 (by decide) (by decide), P_r13]; simp
    rsp := S_rsp
    r14 := S_r14
    gpr := fun _ _ => rfl
    mem := fun _ _ => rfl
    l14 := fun i _ => lz .xmm14 (by decide) (by decide) i
    l15 := fun i hi => by
      simp only [lanes, VG.X86_64.State.ymm, S_x15, S_h15, extract_append_lanes]
      interval_cases i <;> decide
    l10 := fun i hi => by
      rw [Nat.mul_zero, ← hb0]
      simp only [lanes, VG.X86_64.State.ymm, S_x10, S_h10]
      interval_cases i <;> simp only [q256_0, q256_1, q256_2, q256_3]
    rbx := by rw [S_rbx, Nat.mul_zero]; exact hb0
    bnd := bnd0
    r9 := by rw [S_r9, fz0, lz .xmm12 (by decide) (by decide)]; rfl
    l12 := fun i _ _ => lz .xmm12 (by decide) (by decide) i
    val := ⟨0, by norm_num, by rw [hV0, Nat.mul_zero 4]; show 0 * _ = _ * 0 + _ * 0; simp⟩
    rd := rfl
    wr := rfl
    lo := rfl }
  -- The loop.
  obtain ⟨s₄, hx₄, I₉⟩ := loop_ok (fun t s' => Inv s₃ s' A N Bp F t) (fun t => t < 9)
    (fun t => !decide (t + 1 = 9)) (bodyTrace A N Bp F) 1
    (fun t s' hI ht => step_ok s₃ s' A N Bp F _ rest ctx t ht hI) 8 0 s₃ I₀
    (fun j hj => by omega) (fun j hj => by simp; omega) (by simp)
  simp only [Nat.zero_add, Nat.one_mul, show 8 + 1 = 9 by rfl] at I₉
  -- The tail.
  have hb := I₉.bnd
  have rF4 : InRegions (s₄.vg.rd ++ s₄.vg.wr) F 32 :=
    ⟨_, List.mem_append_right _ (by rw [I₉.wr, S_wr]; exact List.mem_cons_self), by simp [Region.Contains]; omega⟩
  have wR4 : ∀ c, c + 32 ≤ 288 → InRegions s₄.vg.wr (R + BitVec.ofNat 64 c) 32 := fun c hc => by
    rw [I₉.wr, S_wr]
    exact in_sub ⟨_, List.mem_cons_of_mem _ rR, by simp [Region.Contains]⟩ c 32 (by omega) hR
  have wR40 : InRegions s₄.vg.wr R 32 := by
    rw [I₉.wr, S_wr]; exact in_sub0 ⟨_, List.mem_cons_of_mem _ rR, by simp [Region.Contains]⟩ 32 (by omega)
  have rdi4 : s₄.vg.gpr .rdi = R + 128#64 := by
    rw [I₉.gpr .rdi (by decide), S_gpr .rdi (by decide), Md_gpr .rdi (by decide) (by decide)]; exact P_rdi
  obtain ⟨s₅, hx₅, w0, w1, w2, w3, w4, w5, w6, w7, w8, hm5, o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31, o32, o33, o34, o35, ⟨D, hD⟩, g5, rd5, wr5, lo5⟩ :=
    tailN_ok s₄ R F (lanes s₄.vg) (fwOf s₄ F) rdi4 I₉.rsp (xmm_lanes s₄.vg) (ymmHi_lanes s₄.vg) (fun _ _ => rfl)
      (by simp [fwOf]) rF4 wR4 wR40 (I₉.l14 0 (by norm_num)) (I₉.l14 1 (by norm_num)) (I₉.l14 2 (by norm_num))
      (I₉.l14 3 (by norm_num)) (I₉.l15 0 (by norm_num)) (I₉.l15 1 (by norm_num)) (I₉.l15 2 (by norm_num))
      (I₉.l15 3 (by norm_num)) (I₉.l12 1 (by norm_num) (by norm_num)) (I₉.l12 2 (by norm_num) (by norm_num))
      (I₉.l12 3 (by norm_num) (by norm_num)) I₉.r9.symm (bg_r9 := hb.bg_r9) (bf_8 := hb.bf_8) (bf_16 := hb.bf_16) (bf_24 := hb.bf_24) (bx1_0 := hb.bx1_0) (bx1_1 := hb.bx1_1) (bx1_2 := hb.bx1_2) (bx1_3 := hb.bx1_3) (bx2_0 := hb.bx2_0) (bx2_1 := hb.bx2_1) (bx2_2 := hb.bx2_2) (bx2_3 := hb.bx2_3) (bx3_0 := hb.bx3_0) (bx3_1 := hb.bx3_1) (bx3_2 := hb.bx3_2) (bx3_3 := hb.bx3_3) (bx4_0 := hb.bx4_0) (bx4_1 := hb.bx4_1) (bx4_2 := hb.bx4_2) (bx4_3 := hb.bx4_3) (bx5_0 := hb.bx5_0) (bx5_1 := hb.bx5_1) (bx5_2 := hb.bx5_2) (bx5_3 := hb.bx5_3) (bx6_0 := hb.bx6_0) (bx6_1 := hb.bx6_1) (bx6_2 := hb.bx6_2) (bx6_3 := hb.bx6_3) (bx7_0 := hb.bx7_0) (bx7_1 := hb.bx7_1) (bx7_2 := hb.bx7_2) (bx7_3 := hb.bx7_3) (bx8_0 := hb.bx8_0) (bx8_1 := hb.bx8_1) (bx8_2 := hb.bx8_2) (bx8_3 := hb.bx8_3)
  -- The epilogue.
  have rbp5 : s₅.vg.gpr .rbp = sp0 := by
    rw [g5, I₉.gpr .rbp (by decide), S_gpr .rbp (by decide), Md_gpr .rbp (by decide) (by decide)]; exact P_rbp
  obtain ⟨s₆, hx₆, e_sp, e_ax, e15, e14, e13, e12, ebp, ebx, eg, ewr, emem, erd, elo⟩ :=
    epi_ok s₅ F sp0 (n + (sp0.toNat - sp2.toNat) + (sp2.toNat - F.toNat)) rest (by rw [g5]; exact I₉.rsp) rbp5
      (by rw [wr5, I₉.wr, S_wr]) (by omega) (by omega)
  have htail : execBlock I Rind.X86_64.RsazMul.tail s₄ = some (s₆, trN R F ++ epiTrace sp0) := by
    rw [tail_split]; exact execBlock_app hx₅ hx₆
  refine ⟨s₆, Exec.seq (Exec.block hx₁) (Exec.seq hx₂ (Exec.seq (Exec.block hx₃) (Exec.seq hx₄ (Exec.block htail)))),
    ?_⟩
  -- Memory, stage by stage.
  have m5 : s₅.vg.mem = writesRev s₄.vg.mem R [w8, w7, w6, w5, w4, w3, w2, w1, w0] := by rw [hm5, chain_eq]
  have k65 : ∀ y : Addr, y.toNat + 1024 ≤ sp0.toNat ∨ sp0.toNat ≤ y.toNat → s₆.vg.mem y = s₅.vg.mem y := by
    intro y hy; rw [emem]; exact lose_keep _ _ _ _ _ (by bv_omega)
  have k54 : ∀ y : Addr, 288 ≤ (y - R).toNat → s₅.vg.mem y = s₄.vg.mem y := fun y hy => by
    rw [m5]; exact writesRev_other _ _ _ _ (by norm_num) (by simpa using hy)
  have k43 : ∀ y : Addr, 32 ≤ (y - F).toNat → s₄.vg.mem y = s₃.vg.mem y := I₉.mem
  have k32 : ∀ y : Addr, 32 ≤ (y - F).toNat → 32 ≤ (y - (R + 288#64)).toNat → s₃.vg.mem y = s₂.vg.mem y :=
    fun y h1 h2 => by
      rw [S_mem, writeW_other _ _ _ _ (by simpa using h2), writeW_other _ _ _ _ (by simpa using h1)]
  have wo : ∀ k, k < 36 → word320 s₆.vg.mem R (8 * k) =
      qword256 ([w8, w7, w6, w5, w4, w3, w2, w1, w0].reverse.getD (k / 4) 0) (k % 4) := by
    intro k hk
    have hk8 : (BitVec.ofNat 64 (8 * k)).toNat = 8 * k := by rw [BitVec.toNat_ofNat]; omega
    rw [word320, ite_eq_left (by omega), readW_congr s₅.vg.mem _ _ _ (fun j hj => k65 _ (by
        have : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat]; omega
        bv_omega)), m5, writesRev_read _ _ _ (by norm_num) k (by simp; omega)]
  have top5 : ∀ x : Addr, sp0.toNat ≤ x.toNat + 48 → x.toNat + 8 ≤ sp0.toNat →
      s₅.vg.mem.readW x 64 = s₁.vg.mem.readW x 64 := by
    intro x c1 c2; apply readW_congr; intro j hj
    have : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat]; omega
    rw [k54 _ (by bv_omega), k43 _ (by bv_omega), k32 _ (by bv_omega) (by bv_omega), Md_mem _ (by bv_omega)]
  obtain ⟨v15, v14, v13, v12, vbp, vbx⟩ := pushes_saved' s.vg.mem sp0 s.vg.gpr (by omega)
  rw [← P_mem] at v15 v14 v13 v12 vbp vbx
  refine ⟨fun k hk => ?_, fun k h1 h2 => ?_, ?_, fun y hy1 hy2 => ?_, fun g hg => ?_, ?_, ?_, ?_⟩
  · rw [hRd, wo k hk]
    interval_cases k
    exacts [o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14, o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28, o29, o30, o31, o32, o33, o34, o35]
  · rw [hRd, word320, ite_eq_left (by omega), readW_congr s₃.vg.mem _ _ _ (fun j hj => ?_)]
    · rw [S_mem]
      have e : R + BitVec.ofNat 64 (8 * k) = R + 288#64 + BitVec.ofNat 64 (8 * (k - 36)) := by
        rw [show (288#64 : BitVec 64) = BitVec.ofNat 64 288 from rfl, off_off]; congr 2; omega
      rw [e, readW_writeW256 _ _ _ _ (by omega)]; simp [qword256]
    · have : (BitVec.ofNat 64 j).toNat = j := by rw [BitVec.toNat_ofNat]; omega
      have : (BitVec.ofNat 64 (8 * k)).toNat = 8 * k := by rw [BitVec.toNat_ofNat]; omega
      rw [k65 _ (by bv_omega), k54 _ (by bv_omega), k43 _ (by bv_omega)]
  · obtain ⟨Q, hQ, hV⟩ := I₉.val
    have lA : limbs (word320 s₃.vg.mem A) 36 = limbs (word320 s.vg.mem A) 36 :=
      limbs_congr 36 (fun k _ => wA _ (by omega))
    have lB : limbs (word320 s₃.vg.mem Bp) (4 * 9) = limbs (word320 s.vg.mem Bp) 36 :=
      limbs_congr 36 (fun k _ => wB _ (by omega))
    have lN : limbs (word320 s₃.vg.mem N) 36 = limbs (word320 s.vg.mem m) 36 :=
      limbs_congr 36 (fun k _ => wN _ (by omega))
    rw [lA, lB, lN, prod] at hV
    rw [show 116 * 9 = 1044 by rfl] at hQ hV
    have hrev : [w8, w7, w6, w5, w4, w3, w2, w1, w0].reverse = [w0, w1, w2, w3, w4, w5, w6, w7, w8] := rfl
    have hsum : limbs (word320 s₆.vg.mem R) 36 + 2 ^ 1044 * D = V0 (lanes s₄.vg) s₄.vg.gpr (fwOf s₄ F) := by
      rw [← hD, limbs_congr (g := fun c => qword256 ([w0, w1, w2, w3, w4, w5, w6, w7, w8].getD (c / 8 / 4) 0)
        (c / 8 % 4)) 36 (fun k hk => by rw [wo k hk, hrev]; simp only [Nat.mul_div_cancel_left k (by norm_num : 0 < 8)])]
      simp only [limbs, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, List.getD_cons_succ, List.getD_cons_zero,
        pow_zero, mul_one, zero_add]
      ring
    have hm : limbs (word320 s.vg.mem m) 36 * Q ≤ limbs (word320 s.vg.mem m) 36 * 2 ^ 1044 :=
      Nat.mul_le_mul_left _ hQ.le
    have h2 : V0 (lanes s₄.vg) s₄.vg.gpr (fwOf s₄ F) * 2 ^ 1044 < 2 ^ 1044 * 2 ^ 1044 := by
      rw [hV, ← pow_add]; exact lt_of_le_of_lt (Nat.add_le_add_left hm _) hlt
    have hlt9 := Nat.lt_of_mul_lt_mul_right h2
    have hD0 : D = 0 := by
      rcases Nat.eq_zero_or_pos D with h0 | h0
      · exact h0
      · exfalso
        have : 2 ^ 1044 ≤ 2 ^ 1044 * D := Nat.le_mul_of_pos_right _ h0
        omega
    rw [hD0, Nat.mul_zero, Nat.add_zero] at hsum
    refine ⟨Q, hQ, ?_⟩
    rw [hRd, hmc, hsum, hV]
  · rw [hRd] at hy1
    rw [hsp0] at hy2
    rw [k65 _ hy2, k54 _ (by omega), k43 _ (by bv_omega), k32 _ (by bv_omega) (by bv_omega), Md_mem _ (by omega),
      far1 _ (by omega)]
  · cases g
    all_goals first
      | (exfalso; exact hg (by decide))
      | (rw [e_sp, hsp0])
      | (rw [ebx, top5 _ (by bv_omega) (by bv_omega), vbx])
      | (rw [ebp, top5 _ (by bv_omega) (by bv_omega), vbp])
      | (rw [e12, top5 _ (by bv_omega) (by bv_omega), v12])
      | (rw [e13, top5 _ (by bv_omega) (by bv_omega), v13])
      | (rw [e14, top5 _ (by bv_omega) (by bv_omega), v14])
      | (rw [e15, top5 _ (by bv_omega) (by bv_omega), v15])
      | (rw [eg .r8 (by decide), g5, I₉.gpr .r8 (by decide), S_gpr .r8 (by decide), Md_gpr .r8 (by decide) (by decide),
          P_gpr .r8 (by decide)])
  · rw [erd, rd5, I₉.rd, S_rd, Md_rd, P_rd]
  · rw [ewr, hwr]; simp only [List.cons.injEq, Region.mk.injEq, and_true, true_and]; omega
  · rw [elo, lo5, I₉.lo, S_lo, Md_lo, P_lo]

/-- Some stack the routine's contract holds of. -/
def PreAny (s : S) : Prop := ∃ n rest, Pre s n rest

/-- The routine's public inputs: its pointers and the stack pointer. Not the arrays' values, nor `k`. -/
def Pub (s₁ s₂ : S) : Prop :=
  s₁.vg.gpr .rdi = s₂.vg.gpr .rdi ∧ s₁.vg.gpr .rsi = s₂.vg.gpr .rsi ∧ s₁.vg.gpr .rdx = s₂.vg.gpr .rdx ∧
    s₁.vg.gpr .rcx = s₂.vg.gpr .rcx ∧ s₁.vg.gpr .rsp = s₂.vg.gpr .rsp

/-- The routine's trace depends only on its public inputs. -/
theorem constant_time : ConstantTime I PreAny Pub Rind.X86_64.RsazMul.prog := by
  intro s₁ s₂ t₁ t₂ s₁' s₂' ⟨n₁, r₁, h₁⟩ ⟨n₂, r₂, h₂⟩ ⟨edi, esi, edx, ecx, esp⟩ x₁ x₂
  obtain ⟨_, y₁, -⟩ := rsaz_1024_mul_avx2_correct s₁ n₁ r₁ h₁
  obtain ⟨_, y₂, -⟩ := rsaz_1024_mul_avx2_correct s₂ n₂ r₂ h₂
  rw [(exec_det x₁ y₁).1, (exec_det x₂ y₂).1]
  simp only [trace, edi, esi, edx, ecx, esp]

end rind.x86_64.rsaz_mul

/-- info: 'rind.x86_64.rsaz_mul.rsaz_1024_mul_avx2_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.rsaz_mul.rsaz_1024_mul_avx2_correct

/-- info: 'rind.x86_64.rsaz_mul.constant_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.rsaz_mul.constant_time
