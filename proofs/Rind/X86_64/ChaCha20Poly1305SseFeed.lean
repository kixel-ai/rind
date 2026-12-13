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
    out.vg.gpr = s.vg.gpr ∧ out.vg.rd = s.vg.rd ∧ out.vg.wr = s.vg.wr := by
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
    · refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?gpr, ?_, ?_⟩
      case gpr =>
        funext r
        by_cases hr : r = .r8 <;>
          simp only [gpr_setReg, gpr_setXmm, gpr_setMem, hr, ↓reduceIte]
      all_goals simp only [xmm_setReg, xmm_setMem, xmm_setXmm, mem_setReg, mem_setMem, rd_setReg,
        wr_setReg, rd_setMem, wr_setMem, rd_setXmm, wr_setXmm, reduceCtorEq, ↓reduceIte])

end rind.x86_64.chacha20poly1305asm
