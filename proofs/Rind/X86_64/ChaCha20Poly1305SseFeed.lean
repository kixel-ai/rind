module
public import Rind.X86_64.ChaCha20Poly1305Xor
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.spec
open rind.spec.chacha20stream (bump bump_get bump_length clampW keyBlock)
open Rind.X86_64.ChaCha20Poly1305

/-! Feed-forward and the Poly1305 key in the SSE4.1 paths for up to 128 bytes. -/

namespace rind.x86_64.chacha20poly1305asm

private theorem row_bump_key (st : List chacha20.Word) (h : st.length = 16) (n j : Nat) (hj : j < 3) :
    row (bump st n) j = row st j := by
  simp only [row, bump_get st h]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem counter_add_one (st : List chacha20.Word) (h : st.length = 16) :
    XBinOp.eval .paddd (row (bump st 1) 3) (ofDwords 1 0 0 0) = row (bump st 2) 3 := by
  simp only [row, Nat.reduceMul, Nat.reduceAdd, paddd_W, bump_get st h,
    show (13 : Nat) ≠ 12 by decide, show (14 : Nat) ≠ 12 by decide, show (15 : Nat) ≠ 12 by decide,
    ↓reduceIte, show ∀ x : BitVec 32, x + 0 = x from BitVec.add_zero, BitVec.add_assoc]
  rfl

private theorem ea_frame (g : VG.X86_64.State) (d : Int) :
    g.ea (m .rbp d) = g.gpr .rbp + BitVec.ofInt 64 d := rfl

private theorem gpr_setXmm (g : VG.X86_64.State) (r : XReg) (val : BitVec 128) :
    (g.setXmm r val).gpr = g.gpr := rfl

private theorem rd_setXmm (g : VG.X86_64.State) (r : XReg) (val : BitVec 128) :
    (g.setXmm r val).rd = g.rd := rfl

private theorem wr_setXmm (g : VG.X86_64.State) (r : XReg) (val : BitVec 128) :
    (g.setXmm r val).wr = g.wr := rfl

private theorem mem_setXmm (g : VG.X86_64.State) (r : XReg) (val : BitVec 128) :
    (g.setXmm r val).mem = g.mem := rfl

private theorem syms_setReg (g : VG.X86_64.State) (r : Reg) (val : BitVec 64) :
    (g.setReg r val).syms = g.syms := rfl

private theorem mx_setXmm (g : VG.X86_64.State) (d : XReg) (v : BitVec 128) :
    (g.setXmm d v).mxcsr = g.mxcsr := rfl

private theorem mx_setReg (g : VG.X86_64.State) (d : Reg) (v : BitVec 64) :
    (g.setReg d v).mxcsr = g.mxcsr := rfl

private theorem mx_setMem (g : VG.X86_64.State) (m : Mem) :
    (setMem g m).mxcsr = g.mxcsr := rfl

private theorem syms_setMem (g : VG.X86_64.State) (m : Mem) :
    (setMem g m).syms = g.syms := rfl

private theorem store128_eq (g : VG.X86_64.State) (a : Addr) (val : BitVec 128) :
    g.store128 a val = if InRegions g.wr a 16 then some (setMem g (g.mem.writeW a val)) else none := rfl

private theorem pand_eq (a b : BitVec 128) : XBinOp.eval .pand a b = a &&& b := rfl

/-- The constants and stack slots used by the short SSE4.1 feed-forward block. -/
structure SseShortFeedPre (g : VG.X86_64.State) (st : List chacha20.Word) : Prop where
  sigma : g.load128 (kAt g.syms 0) = some (row st 0)
  one : g.load128 (kAt g.syms 112) = some (ofDwords 1 0 0 0)
  clamp : g.load128 (kAt g.syms 160) = some clampW
  aligned : ∀ d ∈ ([0, 112, 160] : List Int), (kAt g.syms d).toNat % 16 = 0
  slot0 : InRegions g.wr (g.gpr .rbp) 16
  slot16 : InRegions g.wr (g.gpr .rbp + 16) 16
  align0 : (g.gpr .rbp).toNat % 16 = 0
  align16 : (g.gpr .rbp + 16).toNat % 16 = 0
  key0 : g.xmm .xmm7 = row st 1
  key1 : g.xmm .xmm11 = row st 2
  counter : g.xmm .xmm15 = row (bump st 1) 3

set_option maxHeartbeats 2000000 in
/-- Seal and open permute which round registers supply block zero and the
two data blocks. After feed-forward the data rows hold the block
function, and the first two rows of block zero supply the Poly1305 key. -/
theorem sse_short_feed (isSeal : Bool) (s : S) (st : List chacha20.Word) (h : st.length = 16)
    (hp : SseShortFeedPre s.vg st)
    (h0 : Rows s.vg (if isSeal then .xmm2 else .xmm0) (if isSeal then .xmm6 else .xmm4)
      (if isSeal then .xmm10 else .xmm8) (if isSeal then .xmm14 else .xmm12) (chacha20.innerBlock^[10] st))
    (h1 : Rows s.vg (if isSeal then .xmm0 else .xmm1) (if isSeal then .xmm4 else .xmm5)
      (if isSeal then .xmm8 else .xmm9) (if isSeal then .xmm12 else .xmm13) (chacha20.innerBlock^[10] (bump st 1)))
    (h2 : Rows s.vg (if isSeal then .xmm1 else .xmm2) (if isSeal then .xmm5 else .xmm6)
      (if isSeal then .xmm9 else .xmm10) (if isSeal then .xmm13 else .xmm14) (chacha20.innerBlock^[10] (bump st 2))) :
    ∃ out, execBlock I (if isSeal then SealSse.upTo128Rounds_1 else OpenSse.upTo128Rounds_1) s =
      some (out, [.addr (kAt s.vg.syms 0), .addr (kAt s.vg.syms 0), .addr (kAt s.vg.syms 0),
        .addr (kAt s.vg.syms 112), .addr (kAt s.vg.syms 160), .addr (s.vg.gpr .rbp), .addr (s.vg.gpr .rbp + 16)]) ∧
    Rows out.vg (if isSeal then .xmm0 else .xmm1) (if isSeal then .xmm4 else .xmm5)
      (if isSeal then .xmm8 else .xmm9) (if isSeal then .xmm12 else .xmm13) (keyBlock (bump st 1)) ∧
    Rows out.vg (if isSeal then .xmm1 else .xmm2) (if isSeal then .xmm5 else .xmm6)
      (if isSeal then .xmm9 else .xmm10) (if isSeal then .xmm13 else .xmm14) (keyBlock (bump st 2)) ∧
    out.vg.mem = (s.vg.mem.writeW (s.vg.gpr .rbp) (row (keyBlock st) 0 &&& clampW)).writeW
      (s.vg.gpr .rbp + 16) (row (keyBlock st) 1) ∧
    out.vg.gpr = s.vg.gpr ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧
      out.vg.syms = s.vg.syms ∧ out.lo = s.lo ∧ out.vg.mxcsr = s.vg.mxcsr := by
  obtain ⟨hs, ho, hc, ha, hw0, hw16, ha0, ha16, hk0, hk1, hctr⟩ := hp
  have haS := ha 0 (by decide)
  have haO := ha 112 (by decide)
  have haC := ha 160 (by decide)
  have hlen (j : Nat) : (bump st j).length = 16 := (bump_length _ _).trans h
  have feedKey (j l : Nat) (hl : l < 3) :
      XBinOp.eval .paddd (row (chacha20.innerBlock^[10] (bump st j)) l) (row st l) =
        row (keyBlock (bump st j)) l := by
    rw [← row_bump_key st h j l hl, paddd_keyBlock _ (hlen j) l (by omega)]
  have feedCounter (j : Nat) :
      XBinOp.eval .paddd (row (chacha20.innerBlock^[10] (bump st j)) 3) (row (bump st j) 3) =
        row (keyBlock (bump st j)) 3 := paddd_keyBlock _ (hlen j) 3 (by decide)
  cases isSeal <;> (
    simp only [Bool.false_eq_true, ↓reduceIte, Rows] at h0 h1 h2 ⊢
    obtain ⟨a0, a1, _, _⟩ := h0
    obtain ⟨b0, b1, b2, b3⟩ := h1
    obtain ⟨c0, c1, c2, c3⟩ := h2
    refine ⟨?_, ?_, ?_⟩
    pick_goal 2
    · rw [execBlock_acc]
      vec_run [SealSse.upTo128Rounds_1, OpenSse.upTo128Rounds_1, hs, ho, hc, haS, haO, haC, ha0, ha16,
        hw0, hw16, ea_frame, show BitVec.ofInt 64 0 = 0 from rfl, show BitVec.ofInt 64 16 = 16 from rfl,
        add_zero', gpr_setXmm, wr_setXmm, mem_setXmm, gpr_setMem, wr_setMem, mem_setMem, xmm_setMem,
        store128_eq, pand_eq, reduceCtorEq, readSrc, srcAddrs, a0, a1, b0, b1, b2, b3, c0, c1, c2, c3,
        hk0, hk1, hctr, counter_add_one st h, paddd_keyBlock _ h 0 (by decide), paddd_keyBlock _ h 1 (by decide),
        feedKey 1 0 (by decide), feedKey 1 1 (by decide), feedKey 1 2 (by decide),
        feedKey 2 0 (by decide), feedKey 2 1 (by decide), feedKey 2 2 (by decide), feedCounter]
      apply congrArg some
      rfl
    · refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?gpr, ?_, ?_, ?_, ?_, ?_⟩
      case gpr =>
        funext r
        by_cases hr : r = .r8 <;>
          simp only [gpr_setReg, gpr_setXmm, gpr_setMem, hr, ↓reduceIte]
      all_goals simp only [xmm_setReg, xmm_setMem, xmm_setXmm, mem_setReg, mem_setMem, rd_setReg,
        mx_setXmm, mx_setReg, mx_setMem, syms_setReg, syms_setXmm, syms_setMem,
        wr_setReg, rd_setMem, wr_setMem, rd_setXmm, wr_setXmm, reduceCtorEq, ↓reduceIte])

private theorem regs_upTo128RoundsOut_iter (j : Nat) (g : VG.X86_64.State) :
    (upTo128RoundsOut^[j] g).rd = g.rd ∧ (upTo128RoundsOut^[j] g).wr = g.wr :=
  ⟨iter_eq_of (f := upTo128RoundsOut) State.rd (fun a => by
      have h := congrArg State.rd (novec_upTo128RoundsOut a)
      exact h) j g,
    iter_eq_of (f := upTo128RoundsOut) State.wr (fun a => by
      have h := congrArg State.wr (novec_upTo128RoundsOut a)
      exact h) j g⟩

set_option maxHeartbeats 1500000 in
/-- The rounds leave the constants, stack slots, and saved rows for feed-forward available. -/
theorem SseShortFeedPre.rounds (j : Nat) {g : VG.X86_64.State} {st : List chacha20.Word}
    (pre : SseShortFeedPre g st) : SseShortFeedPre (upTo128RoundsOut^[j] g) st := by
  obtain ⟨hbp, hmem, hsyms⟩ := frame_iter novec_upTo128RoundsOut j g .rbp (by decide)
  obtain ⟨hrd, hwr⟩ := regs_upTo128RoundsOut_iter j g
  have hload (a : Addr) : (upTo128RoundsOut^[j] g).load128 a = g.load128 a := by
    simp only [State.load128, hrd, hwr, hmem]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsyms, hload]; exact pre.sigma
  · rw [hsyms, hload]; exact pre.one
  · rw [hsyms, hload]; exact pre.clamp
  · rw [hsyms]; exact pre.aligned
  · rw [hwr, hbp]; exact pre.slot0
  · rw [hwr, hbp]; exact pre.slot16
  · rw [hbp]; exact pre.align0
  · rw [hbp]; exact pre.align16
  · rw [xmm_upTo128RoundsOut_iter j g _ (by decide)]; exact pre.key0
  · rw [xmm_upTo128RoundsOut_iter j g _ (by decide)]; exact pre.key1
  · rw [xmm_upTo128RoundsOut_iter j g _ (by decide)]; exact pre.counter

set_option maxHeartbeats 1500000 in
/-- The two short SSE4.1 paths run ten double rounds, finish the data
blocks' keystream, and save the one-time Poly1305 key. -/
theorem sse_short_rounds_feed (isSeal : Bool) (s : S) (st : List chacha20.Word) (h : st.length = 16)
    (hm : Masks s.vg) (h10 : s.vg.gpr .r10 = 10) (hp : SseShortFeedPre s.vg st)
    (h0 : Rows s.vg (if isSeal then .xmm2 else .xmm0) (if isSeal then .xmm6 else .xmm4)
      (if isSeal then .xmm10 else .xmm8) (if isSeal then .xmm14 else .xmm12) st)
    (h1 : Rows s.vg (if isSeal then .xmm0 else .xmm1) (if isSeal then .xmm4 else .xmm5)
      (if isSeal then .xmm8 else .xmm9) (if isSeal then .xmm12 else .xmm13) (bump st 1))
    (h2 : Rows s.vg (if isSeal then .xmm1 else .xmm2) (if isSeal then .xmm5 else .xmm6)
      (if isSeal then .xmm9 else .xmm10) (if isSeal then .xmm13 else .xmm14) (bump st 2)) :
    ∃ out tr,
      Exec I (.seq (.loop (.block (if isSeal then SealSse.upTo128Rounds else OpenSse.upTo128Rounds)) (.vg .ne))
        (.block (if isSeal then SealSse.upTo128Rounds_1 else OpenSse.upTo128Rounds_1))) s tr out ∧
      Rows out.vg (if isSeal then .xmm0 else .xmm1) (if isSeal then .xmm4 else .xmm5)
        (if isSeal then .xmm8 else .xmm9) (if isSeal then .xmm12 else .xmm13) (keyBlock (bump st 1)) ∧
      Rows out.vg (if isSeal then .xmm1 else .xmm2) (if isSeal then .xmm5 else .xmm6)
        (if isSeal then .xmm9 else .xmm10) (if isSeal then .xmm13 else .xmm14) (keyBlock (bump st 2)) ∧
      out.vg.mem = (s.vg.mem.writeW (s.vg.gpr .rbp) (row (keyBlock st) 0 &&& clampW)).writeW
        (s.vg.gpr .rbp + 16) (row (keyBlock st) 1) ∧
      (∀ r ≠ .r10, out.vg.gpr r = s.vg.gpr r) ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧
      out.vg.syms = s.vg.syms ∧ out.lo = s.lo ∧ out.vg.mxcsr = s.vg.mxcsr := by
  let t := { s with vg := upTo128RoundsOut^[10] s.vg }
  have hx : Exec I (.loop (.block (if isSeal then SealSse.upTo128Rounds else OpenSse.upTo128Rounds)) (.vg .ne)) s
      (loopTrace (fun _ => rounds3Trace s.vg) 1 0 9) t := by
    cases isSeal <;> exact upTo128Rounds_loop s hm h10
  have hlen (j : Nat) : (bump st j).length = 16 := (bump_length _ _).trans h
  have hrows : Rows t.vg (if isSeal then .xmm2 else .xmm0) (if isSeal then .xmm6 else .xmm4)
        (if isSeal then .xmm10 else .xmm8) (if isSeal then .xmm14 else .xmm12) (chacha20.innerBlock^[10] st) ∧
      Rows t.vg (if isSeal then .xmm0 else .xmm1) (if isSeal then .xmm4 else .xmm5)
        (if isSeal then .xmm8 else .xmm9) (if isSeal then .xmm12 else .xmm13)
        (chacha20.innerBlock^[10] (bump st 1)) ∧
      Rows t.vg (if isSeal then .xmm1 else .xmm2) (if isSeal then .xmm5 else .xmm6)
        (if isSeal then .xmm9 else .xmm10) (if isSeal then .xmm13 else .xmm14)
        (chacha20.innerBlock^[10] (bump st 2)) := by
    cases isSeal
    · exact rows_upTo128RoundsOut_iter s.vg st _ _ h (hlen 1) (hlen 2) h0 h1 h2 10
    · obtain ⟨a, b, c⟩ := rows_upTo128RoundsOut_iter s.vg _ _ st (hlen 1) (hlen 2) h h1 h2 h0 10
      exact ⟨c, a, b⟩
  obtain ⟨a, b, c⟩ := hrows
  obtain ⟨out, hy, hA, hB, hmem, hgpr, hrd, hwr, syms, lo, mx⟩ := sse_short_feed isSeal t st h (hp.rounds 10) a b c
  have f (r : Reg) (hr : r ≠ .r10) := frame_iter novec_upTo128RoundsOut 10 s.vg r hr
  have hbp := f .rbp (by decide)
  refine ⟨out, _, .seq hx (.block hy), hA, hB, ?_, ?_, ?_, ?_, syms.trans hbp.2.2, lo, ?_⟩
  · exact hmem.trans (by rw [hbp.1, hbp.2.1])
  · intro r hr; exact (congrFun hgpr r).trans (f r hr).1
  · exact hrd.trans (regs_upTo128RoundsOut_iter 10 s.vg).1
  · exact hwr.trans (regs_upTo128RoundsOut_iter 10 s.vg).2
  · exact mx.trans (iter_eq_of (f := upTo128RoundsOut) State.mxcsr
      (fun g => by have h := congrArg State.mxcsr (novec_upTo128RoundsOut g); exact h) 10 s.vg)

private theorem counter_start (st : List chacha20.Word) (h : st.length = 16) :
    XBinOp.eval .paddd (row st 3) (ofDwords 1 0 0 0) = row (bump st 1) 3 := by
  simp only [row, Nat.reduceMul, Nat.reduceAdd, paddd_W, bump_get st h,
    show (13 : Nat) ≠ 12 by decide, show (14 : Nat) ≠ 12 by decide, show (15 : Nat) ≠ 12 by decide,
    ↓reduceIte, show ∀ x : BitVec 32, x + 0 = x from BitVec.add_zero]
  rfl

private theorem ea_data (g : VG.X86_64.State) (d : Int) :
    g.ea (m .r9 d) = g.gpr .r9 + BitVec.ofInt 64 d := rfl

set_option maxHeartbeats 1200000 in
/-- The short SSE4.1 setup loads the initial ChaCha20 state, increments
its counter for the two data blocks, and saves the rows used after the rounds. -/
theorem sse_short_setup (isSeal : Bool) (s : S) (st : List chacha20.Word) (h : st.length = 16)
    (hs : s.vg.load128 (kAt s.vg.syms 0) = some (row st 0))
    (ho : s.vg.load128 (kAt s.vg.syms 112) = some (ofDwords 1 0 0 0))
    (has : (kAt s.vg.syms 0).toNat % 16 = 0)
    (hao : (kAt s.vg.syms 112).toNat % 16 = 0)
    (hk0 : s.vg.load128 (s.vg.gpr .r9) = some (row st 1))
    (hk1 : s.vg.load128 (s.vg.gpr .r9 + 16) = some (row st 2))
    (hc : s.vg.load128 (s.vg.gpr .r9 + 32) = some (row st 3)) :
    ∃ out, execBlock I (if isSeal then SealSse.upTo128 else OpenSse.upTo128) s =
      some (out, [.addr (kAt s.vg.syms 0), .addr (s.vg.gpr .r9), .addr (s.vg.gpr .r9 + 16),
        .addr (s.vg.gpr .r9 + 32), .addr (kAt s.vg.syms 112), .addr (kAt s.vg.syms 112)]) ∧
    Rows out.vg (if isSeal then .xmm2 else .xmm0) (if isSeal then .xmm6 else .xmm4)
      (if isSeal then .xmm10 else .xmm8) (if isSeal then .xmm14 else .xmm12) st ∧
    Rows out.vg (if isSeal then .xmm0 else .xmm1) (if isSeal then .xmm4 else .xmm5)
      (if isSeal then .xmm8 else .xmm9) (if isSeal then .xmm12 else .xmm13) (bump st 1) ∧
    Rows out.vg (if isSeal then .xmm1 else .xmm2) (if isSeal then .xmm5 else .xmm6)
      (if isSeal then .xmm9 else .xmm10) (if isSeal then .xmm13 else .xmm14) (bump st 2) ∧
    out.vg.gpr .r10 = 10 ∧ out.vg.xmm .xmm7 = row st 1 ∧ out.vg.xmm .xmm11 = row st 2 ∧
    out.vg.xmm .xmm15 = row (bump st 1) 3 ∧ out.vg.mem = s.vg.mem ∧ out.vg.syms = s.vg.syms ∧
    out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr ∧ (∀ r ≠ .r10, out.vg.gpr r = s.vg.gpr r) ∧
    out.lo = s.lo ∧ out.vg.mxcsr = s.vg.mxcsr := by
  cases isSeal <;> (
    simp only [Bool.false_eq_true, ↓reduceIte, Rows]
    refine ⟨?_, ?_, ?_⟩
    pick_goal 2
    · rw [execBlock_acc]
      vec_run [SealSse.upTo128, OpenSse.upTo128, hs, ho, has, hao, hk0, hk1, hc, ea_data, add_zero',
        show BitVec.ofInt 64 0 = 0 from rfl, show BitVec.ofInt 64 16 = 16 from rfl,
        show BitVec.ofInt 64 32 = 32 from rfl, gpr_setXmm, readSrc, srcAddrs, reduceCtorEq,
        counter_start st h, counter_add_one st h]
      apply congrArg some
      rfl
    · refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?regs, ?_, ?_⟩
      case regs =>
        intro r hr
        simp only [gpr_setReg, gpr_setXmm, hr, ↓reduceIte]
      all_goals
        simp only [gpr_setReg, xmm_setReg, xmm_setXmm, mem_setReg, mem_setXmm, rd_setReg,
          wr_setReg, rd_setXmm, wr_setXmm, mx_setXmm, mx_setReg, syms_setReg, syms_setXmm, reduceCtorEq, ↓reduceIte,
          row_bump_key st h 1 0 (by decide), row_bump_key st h 1 1 (by decide), row_bump_key st h 1 2 (by decide),
          row_bump_key st h 2 0 (by decide), row_bump_key st h 2 1 (by decide), row_bump_key st h 2 2 (by decide)]
      decide)

end rind.x86_64.chacha20poly1305asm
