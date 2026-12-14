module
public import Rind.X86_64.ChaCha20Poly1305WideFrame
public import Rind.X86_64.ChaCha20Poly1305OpenExit
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec
open rind.spec.chacha20stream (ksOf)
open Rind.X86_64.ChaCha20Poly1305

/-!
# Widest open tails

The AVX2 hash cursor advances in R8. SSE4.1 indexes from the original
RSI instead. Both leave the input and output pointers at the same byte
for the in-place stores.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.OpenExit

open WideFeed (Block)
open WideInit (Ready Changes)
open Small.OpenTail (unitBytes)

def init (p : Bool) := if p then OpenAvx2.tail512 else OpenSse.tail256

def rounds (p : Bool) : Prog I :=
  if p then seqs [.loop AvxTail.openBody (.vg .ne), .block OpenAvx2.tail512RoundsAndX1hash_2, AvxTail.rest]
  else SseTail.code

variable {s t u : S} {p : Bool} {b : Buffer} {st : Block} {i n : Nat} {kp r0 r1 : Addr}
  {key aad : List VG.Byte} {rest : List Region}

private theorem prepare (h : Ready p s b st i kp r0 r1 key aad rest)
    (c : b.Cursor (64*i) s) (acc : Acc s (b.openPrefix (64*i) r0 r1 aad)) :
    ∃ u, execBlock I ((init p).drop (WideInit.code p).length) s = some (u,[]) ∧
      Ready p u b st i kp r0 r1 key aad rest ∧ b.Cursor (64*i) u ∧
      Acc u (b.openPrefix (64*i) r0 r1 aad) ∧ Buffer.Control s u ∧
      (if p then u.vg.gpr .rcx = 0 ∧ u.vg.gpr .r8 = u.vg.gpr .rsi else u.vg.gpr .r8 = 0) := by
  cases p
  all_goals
    refine ⟨?_, ?_, ?_⟩
    pick_goal 2
    · rfl
    refine ⟨⟨⟨h.layout.base,h.layout.aligned,h.layout.table⟩, ?frame, ?table, h.len, h.rows, ?slots,
      h.src,h.left,h.done,h.le⟩, ⟨c.src,c.dst,c.len,c.done⟩, ⟨acc.lt,acc.mod⟩, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, ?_⟩
    case frame => exact h.frame.after h.done h.done ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    case table => exact h.table.after ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ h.done h.done
    case slots => exact Changes.slots (s := s) ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,.inl rfl⟩ h.layout h.slots
  · exact BitVec.xor_self
  · exact ⟨BitVec.xor_self,rfl⟩

private theorem run_rounds (h : Ready p s b st i kp r0 r1 key aad rest)
    (c : b.Cursor (64*i) s) (acc : Acc s (b.openPrefix (64*i) r0 r1 aad))
    (start : if p then s.vg.gpr .rcx = 0 ∧ s.vg.gpr .r8 = s.vg.gpr .rsi else s.vg.gpr .r8 = 0)
    (lo : 3 * unitBytes p < (s.vg.gpr .rbx).toNat) (hi : (s.vg.gpr .rbx).toNat ≤ 4 * unitBytes p) :
    ∃ u, Runs (rounds p) s u ∧ Changes p s u ∧
      WideStore.Rows p u.vg st i (chacha20.innerBlock^[10]) ∧ u.vg.gpr .rsi = s.vg.gpr .rsi ∧
      u.vg.gpr .rdi = s.vg.gpr .rdi ∧ u.vg.gpr .rbx = s.vg.gpr .rbx ∧
      Acc u (b.accValue false r0 r1 aad) := by
  have fit : 64*i+16*((s.vg.gpr .rbx).toNat/16) ≤ b.len := by have := h.le; rw [h.left]; omega
  have k := h.frame.slots
  cases p
  · obtain ⟨u, _, e, f, keep, _, _, a⟩ := SseTail.correct s r0 r1 (by rw [k.r.rbp]; exact k.r)
      k.lo k.hi _ acc (h.table.masks .s192) (WideStore.spill h.layout h.frame) start lo hi
      (by rw [h.src]; exact h.sse_input fit)
    rw [Buffer.open_hash c h.le] at a
    exact ⟨u, ⟨_,e⟩, WideInit.sse_changes f (keep _ (by decide)), WideFeed.sse_rows h.len h.rows f,
      keep _ (by decide), keep _ (by decide), keep _ (by decide), a⟩
  · change s.vg.gpr .rcx = 0 ∧ s.vg.gpr .r8 = s.vg.gpr .rsi at start
    have ptr : s.vg.gpr (cursor false) = b.atByte (64*i) := start.2.trans h.src
    obtain ⟨u, _, e, f, _⟩ := AvxTail.open_correct (h.avx_setup ptr fit) acc start.1 lo hi
    have a := f.acc
    rw [show s.vg.gpr (cursor false) = s.vg.gpr .rsi from start.2, Buffer.open_hash c h.le] at a
    exact ⟨u, ⟨_,e⟩, WideInit.avx_changes f.frame (f.keep _ (by decide)),
      WideFeed.avx_rows h.len h.rows f.frame.vec, f.keep _ (by decide), f.keep _ (by decide),
      f.keep _ (by decide), a⟩

private theorem join (first : Runs (.block (init p)) s u) (loop : Runs (rounds p) u t)
    {z : S} (stores : Runs (.block (WideStore.code p false)) t z) : Runs (wide p) s z := by
  cases p
  all_goals
    simp only [rounds, SseTail.code, seqs, Bool.false_eq_true, ↓reduceIte] at loop
    obtain ⟨_, a, bc⟩ := loop.split
    obtain ⟨_, b', c⟩ := bc.split
    exact first.seq (a.seq (b'.seq (c.seq stores)))

theorem largest (h : StateAt p s b st i kp r0 r1 key aad rest) (ks : b.ks = ksOf st n)
    (lo : 3 * unitBytes p < (s.vg.gpr .rbx).toNat) (hi : (s.vg.gpr .rbx).toNat ≤ 4 * unitBytes p) :
    ∃ t, Runs (.seq (wide p) (OpenXor.suffix p)) s t ∧ b.Returned false s t key aad rest := by
  obtain ⟨u, _, e, scratch, regs, hu⟩ := WideInit.setup h.batch
  have stack := h.batch.frame.stack
  have c : (b.refresh s u).Cursor (64*i) u := ⟨hu.src, by rw [regs]; exact h.dst, hu.left, hu.done⟩
  have a : Acc u ((b.refresh s u).openPrefix (64*i) r0 r1 aad) := by
    have eq : (b.refresh s u).openPrefix (64*i) r0 r1 aad = b.openPrefix (64*i) r0 r1 aad := by
      unfold Buffer.openPrefix
      rw [show (b.refresh s u).ptr = b.ptr from rfl, ← poly1305.bytesAt_take (b.refresh s u).mem b.ptr h.batch.le, Buffer.refresh_input stack u,
        poly1305.bytesAt_take _ _ h.batch.le]
    rw [eq]
    constructor <;> rw [regs]
    · exact h.acc.lt
    · exact h.acc.mod
  obtain ⟨v, prep, hv, cv, av, ctrl, start⟩ := prepare hu c a
  have len : (v.vg.gpr .rbx).toNat = (s.vg.gpr .rbx).toNat := hv.left.trans h.batch.len.symm
  obtain ⟨w, run, f, rows, src, dst, rem, acc⟩ := run_rounds hv cv av start
    (by rw [len]; exact lo) (by rw [len]; exact hi)
  have sw := f.scratch hv.layout
  have cw : ((b.refresh s u).refresh v w).Cursor (64*i) w :=
    ⟨src.trans cv.src, dst.trans cv.dst, by rw [rem]; exact cv.len, cv.done.refresh hv.frame.stack sw⟩
  have aw : Acc w (((b.refresh s u).refresh v w).accValue false r0 r1 aad) := by
    rw [Buffer.accValue, Buffer.refresh_ct hv.frame.stack]; exact acc
  rw [h.batch.len] at lo hi
  have le := h.batch.le
  obtain ⟨t, finish, ret⟩ := WideStore.open_end cw (hv.layout.after f.toControl) (hv.frame.refresh sw)
    (p := p) (by change _ ≤ b.len; cases p <;> simp [WideStore.count, unitBytes] at lo ⊢ <;> omega)
    (by change b.len ≤ _; cases p <;> simp [WideStore.count, unitBytes, OpenXor.width] at hi ⊢ <;> omega)
    hv.len (n := n) ks (f.slots hv.layout hv.slots) rows aw
  obtain ⟨_, stores, suffix⟩ := finish.split
  have first : Runs (.block (init p)) s v := by
    have eq : init p = WideInit.code p ++ (init p).drop (WideInit.code p).length := by cases p <;> rfl
    rw [eq]
    exact ⟨_, Exec.block (execBlock_append_of e prep)⟩
  have back := (ret.refresh hv.frame.stack sw).before hu.frame.stack hu.done hv.done ctrl
  exact ⟨t, (join first run stores).seq suffix, back.refresh stack scratch⟩

theorem dispatch (h : StateAt p s b st i kp r0 r1 key aad rest) (ks : b.ks = ksOf st n)
    (bound : (s.vg.gpr .rbx).toNat ≤ 4 * unitBytes p) :
    ∃ t, Runs (.seq (nonempty p) (Finish.code false p)) s t ∧ b.Returned false s t key aad rest := by
  by_cases big : 3 * unitBytes p < (s.vg.gpr .rbx).toNat
  · have flag := Small.OpenTail.compare s (3 * unitBytes p) (by cases p <;> decide)
    rw [decide_eq_true big] at flag
    obtain ⟨t, run, ret⟩ := largest (h.tested (3 * unitBytes p)) ks big bound
    exact ⟨t, rejoin flag run, Small.OpenTail.returned_test ret⟩
  exact small h ks (Nat.le_of_not_gt big)

theorem through_return (h : StateAt p s b st i kp r0 r1 key aad rest) (ks : b.ks = ksOf st n)
    (bound : (s.vg.gpr .rbx).toNat ≤ 4 * unitBytes p) :
    ∃ t, Runs (.seq (code p) (Finish.code false p)) s t ∧ b.Returned false s t key aad rest := by
  obtain ⟨u, e, flag, ctrl, a⟩ := h.checked
  have back {t} (ret : b.Returned false u t key aad rest) :=
    ret.before h.batch.frame.stack h.batch.done a.batch.done ctrl
  by_cases eq : b.len = 64*i
  · rw [decide_eq_true eq] at flag
    obtain ⟨t, finish, ret⟩ := empty a eq
    exact ⟨t, Runs.seq ⟨_, Exec.seq (Exec.block e) (Exec.iteT flag (Exec.block rfl))⟩ finish, back ret⟩
  rw [decide_eq_false eq] at flag
  obtain ⟨t, run, ret⟩ := dispatch a ks (by rw [a.batch.len, ← h.batch.len]; exact bound)
  obtain ⟨_, ⟨_, body⟩, finish⟩ := run.split
  exact ⟨t, Runs.seq ⟨_, Exec.seq (Exec.block e) (Exec.iteF flag body)⟩ finish, back ret⟩

end rind.x86_64.chacha20poly1305asm.Interleave.OpenExit

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.OpenExit.through_return' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr12_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr4_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr8_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb16._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb8._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pxor_W._native.bv_decide.ax_1_43,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12a._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12b._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7a._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7b._native.bv_decide.ax_1_45] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.OpenExit.through_return
