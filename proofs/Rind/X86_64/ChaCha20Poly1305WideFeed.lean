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

/-- Both lanes share the key. Each counter slot holds two consecutive blocks. -/
structure AvxSlots (g : State) (st : Block) (i : Nat) : Prop where
  sigma : g.load256 (kAt g.syms 0) = some (row st 0 ++ row st 0)
  key0 : g.load256 (spillAt g 64) = some (row st 1 ++ row st 1)
  key1 : g.load256 (spillAt g 96) = some (row st 2 ++ row st 2)
  ctr1 : g.load256 (spillAt g 256) = some (row (bump st (i + 2)) 3 ++ row (bump st (i + 1)) 3)
  ctr2 : g.load256 (spillAt g 224) = some (row (bump st (i + 4)) 3 ++ row (bump st (i + 3)) 3)
  ctr3 : g.load256 (spillAt g 192) = some (row (bump st (i + 6)) 3 ++ row (bump st (i + 5)) 3)
  ctr4 : g.load256 (spillAt g 160) = some (row (bump st (i + 8)) 3 ++ row (bump st (i + 7)) 3)

private def packed (a b c d : XReg) (off : Int) : List Ins :=
  [.vbinSym .vpaddd .l256 a a (k 0),
   .vg (.vbinLoad .vpaddd .l256 b b (m .rbp 64)),
   .vg (.vbinLoad .vpaddd .l256 c c (m .rbp 96)),
   .vg (.vbinLoad .vpaddd .l256 d d (m .rbp off))]

private structure Keeps (s t : S) (rs : List XReg) : Prop where
  scalar : novec t.vg = novec s.vg
  lo : t.lo = s.lo
  k : t.k = s.k
  other : ∀ r ∉ rs, t.vg.xmm r = s.vg.xmm r ∧ t.vg.ymmHi r = s.vg.ymmHi r ∧ t.vg.zmmHi r = s.vg.zmmHi r

private theorem Keeps.rows {s t : S} {rs : List XReg} (f : Keeps s t rs)
    {a b c d : XReg} {x y : Block} (r : Rows2 s.vg a b c d x y)
    (sep : a ∉ rs ∧ b ∉ rs ∧ c ∉ rs ∧ d ∉ rs) : Rows2 t.vg a b c d x y := by
  obtain ⟨ha, hb, hc, hd⟩ := sep
  simp only [Rows2, Rows, (f.other a ha).1, (f.other a ha).2.1, (f.other b hb).1, (f.other b hb).2.1,
    (f.other c hc).1, (f.other c hc).2.1, (f.other d hd).1, (f.other d hd).2.1]
  exact r

/-- Feed forward one pair without exposing the nested register writes to the next pair. -/
private theorem packed_eq {s : S} {g : State} {st : Block} {i j : Nat} {a b c d : XReg} (off : Int)
    (ne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
    (h : st.length = 16) (frame : novec s.vg = novec g)
    (sigma : g.load256 (kAt g.syms 0) = some (row st 0 ++ row st 0))
    (k0 : g.load256 (spillAt g 64) = some (row st 1 ++ row st 1))
    (k1 : g.load256 (spillAt g 96) = some (row st 2 ++ row st 2))
    (ctr : g.load256 (spillAt g off) = some (row (bump st j) 3 ++ row (bump st i) 3))
    (rows : Rows2 s.vg a b c d (chacha20.innerBlock^[10] (bump st i)) (chacha20.innerBlock^[10] (bump st j))) :
    ∃ t w, execBlock I (packed a b c d off) s = some (t, w) ∧
      Rows2 t.vg a b c d (keyBlock (bump st i)) (keyBlock (bump st j)) ∧ Keeps s t [a, b, c, d] := by
  have ld : s.vg.load256 = g.load256 := by
    change (novec s.vg).load256 = (novec g).load256
    rw [frame]
  have bp : ∀ n, spillAt s.vg n = spillAt g n := by
    change ∀ n, spillAt (novec s.vg) n = spillAt (novec g) n
    rw [frame]; exact fun _ => rfl
  have sy : s.vg.syms = g.syms := by
    change (novec s.vg).syms = (novec g).syms
    rw [frame]
  obtain ⟨ab, ac, ad, bc, bd, cd⟩ := ne
  obtain ⟨⟨A, B, C, D⟩, A', B', C', D'⟩ := rows
  simp only [execBlock_acc]
  vec_run [packed, ea_rbp, gpr_setV, spillAt_fold, bp, sy, ld, sigma, k0, k1, ctr, append_lo, append_hi,
    ab.symm, ac.symm, ad.symm, bc.symm, bd.symm, cd.symm, A, B, C, D, A', B', C', D',
    fun n => feed h n 0 (by decide), fun n => feed h n 1 (by decide), fun n => feed h n 2 (by decide), last h]
  refine ⟨_, _, rfl, ?_, rfl, rfl, rfl, ?_⟩
  · simp only [Rows2, Rows, xmm_setV, ymmHi_setV256, ab, ac, ad, bc, bd, cd, ↓reduceIte, and_self]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, not_or, not_false_eq_true] at hr
    simp only [xmm_setV, ymmHi_setV256, zmmHi_setV, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, ↓reduceIte, and_self]

open rind.x86_64.polyhashad (execBlock_append_of)

/-- The sixteen packed additions produce eight consecutive ChaCha20 blocks. -/
theorem avx_feed (s : S) (st : Block) (i : Nat) (h : st.length = 16)
    (slots : AvxSlots s.vg st i) (rows : eight s.vg st i (chacha20.innerBlock^[10])) :
    ∃ t w, execBlock I avx s = some (t, w) ∧ eight t.vg st i keyBlock ∧
      novec t.vg = novec s.vg ∧ t.lo = s.lo ∧ t.k = s.k := by
  have code : avx = packed .xmm3 .xmm7 .xmm11 .xmm15 256 ++ packed .xmm2 .xmm6 .xmm10 .xmm14 224 ++
      packed .xmm1 .xmm5 .xmm9 .xmm13 192 ++ packed .xmm0 .xmm4 .xmm8 .xmm12 160 := rfl
  obtain ⟨r₁, r₂, r₃, r₄⟩ := rows
  obtain ⟨sigma, k0, k1, c₁, c₂, c₃, c₄⟩ := slots
  obtain ⟨u, _, e₁, a, f₁⟩ := packed_eq 256 (by decide) h rfl sigma k0 k1 c₁ r₁
  obtain ⟨v, _, e₂, b, f₂⟩ := packed_eq 224 (by decide) h f₁.scalar sigma k0 k1 c₂ (f₁.rows r₂ (by decide))
  have n := f₂.scalar.trans f₁.scalar
  obtain ⟨w, _, e₃, c, f₃⟩ := packed_eq 192 (by decide) h n sigma k0 k1 c₃
    (f₂.rows (f₁.rows r₃ (by decide)) (by decide))
  have n' := f₃.scalar.trans n
  obtain ⟨t, _, e₄, d, f₄⟩ := packed_eq 160 (by decide) h n' sigma k0 k1 c₄
    (f₃.rows (f₂.rows (f₁.rows r₄ (by decide)) (by decide)) (by decide))
  rw [code]
  exact ⟨t, _, execBlock_append_of (execBlock_append_of (execBlock_append_of e₁ e₂) e₃) e₄,
    ⟨f₄.rows (f₃.rows (f₂.rows a (by decide)) (by decide)) (by decide),
      f₄.rows (f₃.rows b (by decide)) (by decide), f₄.rows c (by decide), d⟩,
    f₄.scalar.trans n', f₄.lo.trans (f₃.lo.trans (f₂.lo.trans f₁.lo)),
    f₄.k.trans (f₃.k.trans (f₂.k.trans f₁.k))⟩

end rind.x86_64.chacha20poly1305asm.WideFeed

/-- info: 'rind.x86_64.chacha20poly1305asm.WideFeed.sse_feed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.WideFeed.sse_feed

/-- info: 'rind.x86_64.chacha20poly1305asm.WideFeed.avx_feed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.WideFeed.avx_feed
