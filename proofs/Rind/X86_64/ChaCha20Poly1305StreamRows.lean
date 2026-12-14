module
public import Rind.X86_64.ChaCha20Poly1305BufferFinish
public import Rind.X86_64.ChaCha20Poly1305OpenLast
public import Rind.X86_64.ChaCha20Poly1305TailRows
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.spec
open rind.spec.chacha20stream (bump keyBlock ksOf ksOf_chunk length_ksOf)
open Rind.X86_64.ChaCha20Poly1305

/-!
# From feed-forward lanes to stream order

Each AVX2 register holds the same row of two blocks. The last five
instructions transpose them into consecutive 32-byte chunks. A chunk
can only name the second block if the message reaches that block.
-/

namespace rind.x86_64.chacha20poly1305asm.OpenXor

open WideFeed (Block)
open Interleave.Small (get words Blocks groups paired)

def order (avx : Bool) : List Ins := if avx then OpenAvx2.tail128Rounds_2.drop 4 else []

example : SealAvx2.tail128RoundsAnd2xhash_2.drop 4 = order true ∧
    (OpenAvx2.tail256Done.drop 20).take 5 = order true ∧
    (OpenAvx2.tail384Done.drop 36).take 5 = order true := ⟨rfl, rfl, rfl⟩

/-- The last one or two blocks of a batch before permutation. -/
def GroupRows (avx : Bool) (g : State) (st : Block) (i : Nat) : Prop :=
  ∀ hi : Bool, (hi → avx) → get hi .first g = words (keyBlock (bump st (i + 1 + hi.toNat)))

variable {avx : Bool} {g : State} {st : Block} {i n : Nat} {b : Buffer} {s t : S}

theorem last_group {d : Interleave.Small.Width} (h : Blocks d g st i keyBlock) :
    GroupRows (paired d) g st (i + ((groups d).length - 1) * (if paired d then 2 else 1)) :=
  fun hi ok => h .first (by cases d <;> simp [groups]) hi ok

theorem wide_sse (h : WideFeed.four g st i keyBlock) : GroupRows false g st (i + 3) := by
  intro hi ok
  cases hi
  · obtain ⟨a, b, c, d⟩ := h.2.2.2
    exact Prod.ext a (Prod.ext b (Prod.ext c d))
  · contradiction

theorem wide_avx (h : WideFeed.eight g st i keyBlock) : GroupRows true g st (i + 6) := by
  intro hi _
  obtain ⟨⟨a, b, c, d⟩, e, f, g, h⟩ := h.2.2.2
  cases hi
  · exact Prod.ext a (Prod.ext b (Prod.ext c d))
  · exact Prod.ext e (Prod.ext f (Prod.ext g h))

theorem chunk32 (len : st.length = 16) (hi : i < n) (k : Nat) (hk : k < 2) :
    let z := keyBlock (bump st (i + 1))
    (row z (2 * k + 1) ++ row z (2 * k)).toLEBytes =
      ((ksOf st n).drop (64 * i + 32 * k)).take 32 := by
  dsimp only
  rw [bytes_pair, show 32 = 16 + 16 by decide, List.take_add, List.drop_drop,
    show 64 * i + (16 + 16) * k + 16 = 64 * i + 16 * (2 * k + 1) by omega,
    show 64 * i + (16 + 16) * k = 64 * i + 16 * (2 * k) by omega,
    ksOf_chunk _ len _ _ _ hi (by omega), ksOf_chunk _ len _ _ _ hi (by omega)]
  rfl

private theorem sse (h : GroupRows false g st i) (len : st.length = 16) (ks : b.ks = ksOf st n) :
    Rows false b (64 * i) g := by
  intro k hk live
  have bound := b.enough
  rw [ks, length_ksOf _ len] at bound
  have eq := h false (by simp)
  simp only [Interleave.Small.get, Bool.false_eq_true, ↓reduceIte, Interleave.Small.lane, Interleave.Group.apply, words,
    Prod.mk.injEq, Bool.toNat_false, Nat.add_zero] at eq
  change (g.xmm (reg k)).toLEBytes = (b.ks.drop (64 * i + 16 * k)).take 16
  rw [ks, ksOf_chunk _ len _ _ _ (by omega) hk]
  interval_cases k
  · exact congrArg BitVec.toLEBytes eq.1
  · exact congrArg BitVec.toLEBytes eq.2.1
  · exact congrArg BitVec.toLEBytes eq.2.2.1
  · exact congrArg BitVec.toLEBytes eq.2.2.2

private theorem avx_rows (h : GroupRows true g st i) (len : st.length = 16) (ks : b.ks = ksOf st n)
    (a : t.vg.ymm .xmm0 = g.xmm .xmm4 ++ g.xmm .xmm0)
    (c : t.vg.ymm .xmm4 = g.xmm .xmm12 ++ g.xmm .xmm8)
    (d : t.vg.ymm .xmm8 = g.ymmHi .xmm4 ++ g.ymmHi .xmm0)
    (e : t.vg.ymm .xmm12 = g.ymmHi .xmm12 ++ g.ymmHi .xmm8) : Rows true b (64 * i) t.vg := by
  have bound := b.enough
  rw [ks, length_ksOf _ len] at bound
  have lo := h false (by simp)
  have hi := h true (by simp)
  simp only [Interleave.Small.get, Bool.false_eq_true, ↓reduceIte, Interleave.Small.lane, Interleave.Group.apply, words,
    Prod.mk.injEq, Bool.toNat_false, Bool.toNat_true, Nat.add_zero] at lo hi
  intro k hk live
  change 64 * i + 32 * k < b.len at live
  change (t.vg.ymm (reg k)).toLEBytes = (b.ks.drop (64 * i + 32 * k)).take 32
  rw [ks]
  interval_cases k
  · rw [reg, a, lo.1, lo.2.1]; exact chunk32 len (by omega) 0 (by decide)
  · rw [reg, c, lo.2.2.1, lo.2.2.2]; exact chunk32 len (by omega) 1 (by decide)
  · rw [reg, d, hi.1, hi.2.1, show 64 * i + 32 * 2 = 64 * (i + 1) + 32 * 0 by omega]
    exact chunk32 len (by omega) 0 (by decide)
  · rw [show reg 3 = .xmm12 from rfl, e, hi.2.2.1, hi.2.2.2, show 64 * i + 32 * 3 = 64 * (i + 1) + 32 * 1 by omega]
    exact chunk32 len (by omega) 1 (by decide)

/-- Permute the last group into the order used by the final vector loop. -/
theorem arrange (h : GroupRows avx s.vg st i) (len : st.length = 16) (ks : b.ks = ksOf st n)
    : ∃ t, execBlock I (order avx) s = some (t, []) ∧ Buffer.Keeps s t ∧
      t.vg.gpr = s.vg.gpr ∧ t.vg.mem = s.vg.mem ∧ Rows avx b (64 * i) t.vg := by
  cases avx
  · exact ⟨s, rfl, .refl _, rfl, rfl, sse h len ks⟩
  · refine ⟨?_, ?run, ?_⟩
    case run => rfl
    exact ⟨⟨fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl,
      avx_rows h len ks rfl rfl rfl rfl⟩

def suffix (avx : Bool) : Prog I := .seq (.seq (code avx) (last avx)) (Finish.code false avx)

theorem finish_open {j : Nat} (inv : Inv avx b s (64 * i) t) (le : 64 * i ≤ b.len)
    {kp r0 r1 : Addr} {key aad : List VG.Byte} {rest : List Region}
    (done : b.Done s.vg.mem j) (frame : b.Frame s kp r0 r1 key aad rest) (acc : Acc s (b.accValue false r0 r1 aad)) :
    ∃ u w, Exec I (suffix avx) t w u ∧ b.Returned false s u key aad rest := by
  obtain ⟨u, _, e, out⟩ := correct inv frame.writable le (by omega)
  have f := frame.after done out.cursor.done out.keep.control
  obtain ⟨z, _, run, ret⟩ := Buffer.finish false avx out.cursor out.key f (by simp) (out.keep.acc acc)
  exact ⟨z, _, Exec.seq e run, ret.before frame.stack done out.cursor.done out.keep.control⟩

/-- Open's last feed-forward group through the tag and stack release. -/
theorem from_rows (h : GroupRows avx s.vg st i) (len : st.length = 16) (ks : b.ks = ksOf st n)
    (c : b.Cursor (64 * i) s) (le : 64 * i ≤ b.len) (left : b.len ≤ 64 * i + width avx * 4)
    {kp r0 r1 : Addr} {key aad : List VG.Byte} {rest : List Region}
    (frame : b.Frame s kp r0 r1 key aad rest) (acc : Acc s (b.accValue false r0 r1 aad)) :
    ∃ t w, Exec I (.seq (.block (order avx)) (suffix avx)) s w t ∧ b.Returned false s t key aad rest := by
  obtain ⟨u, perm, keep, regs, mem, rows⟩ := arrange h len ks
  have cur : b.Cursor (64 * i) u := by
    exact ⟨by rw [regs]; exact c.src, by rw [regs]; exact c.dst, by rw [regs]; exact c.len,
      by rw [mem]; exact c.done⟩
  obtain ⟨t, _, e, ret⟩ := finish_open (avx := avx) (t := u) ⟨keep, cur, rows, left⟩ le c.done frame acc
  exact ⟨t, _, Exec.seq (Exec.block perm) e, ret⟩

end rind.x86_64.chacha20poly1305asm.OpenXor

/-- info: 'rind.x86_64.chacha20poly1305asm.OpenXor.from_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.OpenXor.from_rows
