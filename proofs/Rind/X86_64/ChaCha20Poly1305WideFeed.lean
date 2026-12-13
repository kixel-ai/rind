module
public import Rind.X86_64.ChaCha20Poly1305SseLoops
public import Rind.X86_64.ChaCha20Poly1305Xor
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.spec
open rind.spec.chacha20stream (bump bump_get bump_length keyBlock)
open Rind.X86_64.ChaCha20Poly1305

/-!
# Feed-forward after the fused loops

The same sixteen additions occur at every full-width exit on a backend.
The constant and key are common to all blocks. The stack holds the last
row of each initial state in reverse order, with two states per AVX2 slot.
-/

namespace rind.x86_64.chacha20poly1305asm.WideFeed

abbrev Block := List chacha20.Word

/-- The common SSE4.1 feed-forward sequence. -/
def sse := SealSse.mainRounds_2.take 16

/-- The common AVX2 feed-forward sequence. -/
def avx := SealAvx2.tail512RoundsAnd2xhash_2.take 16

example : OpenSse.mainLoopRounds_2.take 16 = sse ∧ OpenSse.tail256Hash_1.take 16 = sse ∧
    OpenAvx2.mainLoopRounds_1.take 16 = avx ∧ OpenAvx2.tail512Done.take 16 = avx ∧
    SealAvx2.mainLoopRoundsEntry_1.take 16 = avx := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The first state uses counter i + 1, after i data blocks. -/
def four (g : State) (st : Block) (i : Nat) (f : Block → Block) :=
  Rows4 g (f (bump st (i + 1))) (f (bump st (i + 2))) (f (bump st (i + 3))) (f (bump st (i + 4)))

def eight (g : State) (st : Block) (i : Nat) (f : Block → Block) :=
  Rows8 g (f (bump st (i + 1))) (f (bump st (i + 2))) (f (bump st (i + 3))) (f (bump st (i + 4)))
    (f (bump st (i + 5))) (f (bump st (i + 6))) (f (bump st (i + 7))) (f (bump st (i + 8)))

private theorem size {st : Block} (h : st.length = 16) (i : Nat) : (bump st i).length = 16 :=
  (bump_length st i).trans h

private theorem feed {st : Block} (h : st.length = 16) (n j : Nat) (hj : j < 3) :
    XBinOp.eval .paddd (row (chacha20.innerBlock^[10] (bump st n)) j) (row st j) =
      row (keyBlock (bump st n)) j := by
  have eq : row (bump st n) j = row st j := by
    simp only [row, bump_get st h]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [← eq, paddd_keyBlock _ (size h n) j (by omega)]

private theorem last {st : Block} (h : st.length = 16) (n : Nat) :
    XBinOp.eval .paddd (row (chacha20.innerBlock^[10] (bump st n)) 3) (row (bump st n) 3) =
      row (keyBlock (bump st n)) 3 := paddd_keyBlock _ (size h n) _ (by decide)

/-- The two SSE schedules use the same round output, even with different scratch registers. -/
theorem sse_rows {s t : S} {st : Block} {i : Nat} (h : st.length = 16) (initial : four s.vg st i id)
    (frame : Interleave.SseFrame s 10 t) : four t.vg st i (chacha20.innerBlock^[10]) := by
  unfold four Rows4 Rows
  rw [frame.xmm]
  exact rows_initRoundsSseOut_iter s.vg _ _ _ _ (size h _) (size h _) (size h _) (size h _) initial 10

theorem avx_rows {s t : S} {st : Block} {i : Nat} (h : st.length = 16) (initial : eight s.vg st i id)
    (vec : t = Interleave.mix t (Interleave.vectors s 10)) : eight t.vg st i (chacha20.innerBlock^[10]) := by
  rw [vec]
  exact rows_initRoundsAvx2Out_iter s.vg _ _ _ _ _ _ _ _ (size h _) (size h _) (size h _) (size h _)
    (size h _) (size h _) (size h _) (size h _) initial 10

structure SseSlots (g : State) (st : Block) (i : Nat) : Prop where
  sigma : g.load128 (kAt g.syms 0) = some (row st 0)
  aligned : (kAt g.syms 0).toNat % 16 = 0
  key0 : g.load128 (spillAt g 48) = some (row st 1)
  key1 : g.load128 (spillAt g 64) = some (row st 2)
  ctr1 : g.load128 (spillAt g 144) = some (row (bump st (i + 1)) 3)
  ctr2 : g.load128 (spillAt g 128) = some (row (bump st (i + 2)) 3)
  ctr3 : g.load128 (spillAt g 112) = some (row (bump st (i + 3)) 3)
  ctr4 : g.load128 (spillAt g 96) = some (row (bump st (i + 4)) 3)
  align : ∀ d ∈ ([48, 64, 96, 112, 128, 144] : List Int), (spillAt g d).toNat % 16 = 0

set_option maxHeartbeats 600000 in
/-- Add the original rows to the four rounded states, preserving memory and the scalar state. -/
theorem sse_feed (s : S) (st : Block) (i : Nat) (h : st.length = 16)
    (slots : SseSlots s.vg st i) (rows : four s.vg st i (chacha20.innerBlock^[10])) :
    ∃ t w, execBlock I sse s = some (t, w) ∧ four t.vg st i keyBlock ∧
      novec t.vg = novec s.vg ∧ t.vg.ymmHi = s.vg.ymmHi ∧ t.vg.zmmHi = s.vg.zmmHi ∧ t.lo = s.lo ∧ t.k = s.k := by
  obtain ⟨⟨a, b, c, d⟩, ⟨e, f, g, j⟩, ⟨l, m, n, o⟩, ⟨p, q, r, u⟩⟩ := rows
  obtain ⟨sigma, al, k0, k1, c1, c2, c3, c4, align⟩ := slots
  simp only [execBlock_acc]
  vec_run [sse, SealSse.mainRounds_2, List.take_succ_cons, List.take_zero, ea_op_rbp, gpr_setXmm,
    spillAt_fold, sigma, al, k0, k1, c1, c2, c3, c4, align 48 (by decide), align 64 (by decide),
    align 96 (by decide), align 112 (by decide), align 128 (by decide), align 144 (by decide),
    reduceCtorEq, a, b, c, d, e, f, g, j, l, m, n, o, p, q, r, u,
    fun n => feed h n 0 (by decide), fun n => feed h n 1 (by decide), fun n => feed h n 2 (by decide), last h]
  refine ⟨_, _, rfl, ?_⟩
  simp only [four, Rows4, Rows, xmm_setXmm, novec_setXmm, ymmHi_setXmm, zmmHi_setXmm, reduceCtorEq,
    ↓reduceIte, and_self]

end rind.x86_64.chacha20poly1305asm.WideFeed

/-- info: 'rind.x86_64.chacha20poly1305asm.WideFeed.sse_feed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.WideFeed.sse_feed
