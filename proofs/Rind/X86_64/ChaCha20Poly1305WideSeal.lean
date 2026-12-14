module
public import Rind.X86_64.ChaCha20Poly1305WideFrame
public import Rind.X86_64.ChaCha20Poly1305Handoff
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec
open rind.spec.chacha20stream (ksOf)
open Rind.X86_64.ChaCha20Poly1305

/-!
# Catching up with the preceding seal batch

Setup leaves both counts intact. The ten rounds close the outstanding
hash gap and bring RDI back to RSI. The first and subsequent batches
differ only in that gap and the counts derived from it.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal

open WideFeed (Block)
open WideInit (Changes)
open SealHash (value)

variable {p initial : Bool} {s t : S} {b : Buffer} {st : Block} {i j n : Nat}
  {kp r0 r1 : Addr} {key aad : List VG.Byte} {rest : List Region}

theorem Queued.after_setup (q : Queued p initial s b i j r0 r1 aad)
    (stack : Mem.Sep (s.vg.gpr .rsp) 376 b.ptr b.len) (regs : t.vg.gpr = s.vg.gpr) :
    Queued p initial t (b.refresh s t) i j r0 r1 aad := by
  refine ⟨by rw [regs]; exact q.dst, q.bytes, ?_, by rw [regs]; exact q.cnt, by rw [regs]; exact q.r8⟩
  rw [value, Buffer.refresh_output stack]
  constructor <;> rw [regs]
  · exact q.acc.lt
  · exact q.acc.mod

def wideRounds (p : Bool) : Prog I :=
  if p then .loop (seqs [.loop (seqs [.block SealAvx2.testqRcxRcx,
    .ite .le (.block []) (.block SealAvx2.tail512RoundsAnd3xhash),
    .block SealAvx2.tail512RoundsAnd2xhash]) .g, .block SealAvx2.tail512RoundsAnd2xhash_1]) .ge
  else Sse.main true

def extraHashes (p initial : Bool) := gap p initial / 16 - (if p then 20 else 10)

private theorem run (h : WideInit.Ready p s b st i kp r0 r1 key aad rest)
    (q : Queued p initial s b i j r0 r1 aad) :
    let n := gap p initial / 16
    ∃ t, Runs (wideRounds p) s t ∧ Changes p s t ∧
      WideStore.Rows p t.vg st i (chacha20.innerBlock^[10]) ∧ t.vg.gpr .rsi = s.vg.gpr .rsi ∧
      t.vg.gpr .rbx = s.vg.gpr .rbx ∧ t.vg.gpr .rdi = s.vg.gpr .rdi + BitVec.ofNat 64 (16*n) ∧
      Acc t (hashed s (s.vg.gpr .rdi) r0 r1 (value b r0 r1 aad j) n) := by
  dsimp only
  have bytes := q.bytes
  have le := h.le
  cases p
  · let m := 10 - extraHashes false initial
    have eq : gap false initial / 16 = 20 - m := by cases initial <;> rfl
    have fit : j + 16*(20-m) ≤ b.len := by
      rw [← eq, show 16 * (gap false initial / 16) = gap false initial by cases initial <;> rfl, bytes]
      exact le
    have k := h.frame.slots
    have setup : Sse.Setup true s r0 r1 m :=
      ⟨by cases initial <;> decide, by simp, by rw [k.r.rbp]; exact k.r,
        k.lo, k.hi, h.table.masks .s192, WideStore.spill h.layout h.frame,
        by change ∀ l < 20-m, SseInput s.vg (s.vg.gpr .rdi + BitVec.ofNat 64 (16*l)); rw [q.dst]; exact h.sse_input fit⟩
    have cnt : s.vg.gpr .rcx = BitVec.ofNat 64 (10-m) := by rw [q.cnt]; cases initial <;> rfl
    obtain ⟨t, _, e, f, keep, ptr, _, _, a⟩ := Sse.main_loop setup q.acc q.r8 (fun _ => cnt)
    rw [eq]
    exact ⟨t, ⟨_,e⟩, WideInit.sse_changes f (keep _ (by decide)), WideFeed.sse_rows h.len h.rows f,
      keep _ (by decide), keep _ (by decide), ptr, a⟩
  · let m := extraHashes true initial
    have eq : gap true initial / 16 = 20 + m := by cases initial <;> rfl
    have fit : j + 16*(20+m) ≤ b.len := by
      rw [← eq, show 16 * (gap true initial / 16) = gap true initial by cases initial <;> rfl, bytes]
      exact le
    have setup := h.avx_setup (isSeal := true) q.dst fit
    obtain ⟨t, _, e, f, _, _⟩ := AvxTail.seal_rounds setup (by cases initial <;> decide) q.acc q.cnt q.r8
    rw [eq]
    exact ⟨t, ⟨_,e⟩, WideInit.avx_changes f.frame (f.keep _ (by decide)),
      WideFeed.avx_rows h.len h.rows f.frame.vec, f.keep _ (by decide), f.keep _ (by decide), f.ptr, f.acc⟩

theorem catch_up (h : WideInit.Ready p s b st i kp r0 r1 key aad rest)
    (q : Queued p initial s b i j r0 r1 aad) :
    ∃ t, Runs (wideRounds p) s t ∧ Buffer.Scratch s t ∧
      WideStore.Rows p t.vg st i (chacha20.innerBlock^[10]) ∧ WideStore.Slots p t.vg st i ∧
      (b.refresh s t).Cursor (64*i) t ∧ Acc t (value (b.refresh s t) r0 r1 aad (64*i)) := by
  obtain ⟨t, e, f, rows, src, len, ptr, a⟩ := run h q
  have scratch := f.scratch h.layout
  have bytes : j + 16*(gap p initial / 16) = 64*i := by
    rw [← q.bytes]; cases p <;> cases initial <;> rfl
  refine ⟨t, e, scratch, rows, f.slots h.layout h.slots, ⟨src.trans h.src, ?_, by rw [len]; exact h.left,
    h.done.refresh h.frame.stack scratch⟩, ?_⟩
  · rw [ptr, q.dst]
    change b.atByte j + _ = b.atByte (64*i)
    rw [Buffer.atByte, Buffer.atByte, ← bytes, BitVec.ofNat_add, BitVec.add_assoc]
  · rw [q.dst, SealHash.hash_prefix h.done h.le (le_refl _) bytes (by omega)] at a
    rw [value, Buffer.refresh_output h.frame.stack]
    exact a

def avxBranch : Prog I := .seq (.seq (.block SealAvx2.tail512) (wideRounds true))
  (.block SealAvx2.tail512RoundsAnd2xhash_2)

def avxExit : Prog I := seqs [.block SealAvx2.cmpq384Rbx, .ite .a avxBranch (arms true)]

private theorem avx_largest (h : Boundary true s b st i kp r0 r1 key aad rest)
    (q : Queued true initial s b i j r0 r1 aad) (ks : b.ks = ksOf st n)
    (lo : 384 < (s.vg.gpr .rbx).toNat) (hi : (s.vg.gpr .rbx).toNat ≤ 512) :
    ∃ t, Runs (.seq avxBranch (SealHash.suffix true)) s t ∧ b.Returned true s t key aad rest := by
  obtain ⟨v, _, e, f, regs, hv⟩ := WideInit.setup h
  obtain ⟨u, run, g, rows, slots, c, acc⟩ := catch_up hv (q.after_setup h.frame.stack regs)
  have table := hv.table.refresh hv.layout g
  have l := hv.layout.after g.toControl
  rw [h.len] at lo hi
  have le := h.le
  obtain ⟨t, finish, ret⟩ := WideStore.seal_avx c l (hv.frame.refresh g)
    (by change _ ≤ b.len; omega) (by change b.len ≤ _; omega) h.size (n := n) ks slots rows acc (table.mask l)
  obtain ⟨_, stores, suffix⟩ := finish.split
  have start : Runs (.block SealAvx2.tail512) s v := ⟨_, Exec.block e⟩
  exact ⟨t, ((start.seq run).seq stores).seq suffix, (ret.refresh hv.frame.stack g).refresh h.frame.stack f⟩

theorem avx_exit (h : Boundary true s b st i kp r0 r1 key aad rest)
    (q : Queued true initial s b i j r0 r1 aad) (ks : b.ks = ksOf st n)
    (hi : (s.vg.gpr .rbx).toNat ≤ 512) :
    ∃ t, Runs (.seq avxExit (SealHash.suffix true)) s t ∧ b.Returned true s t key aad rest := by
  let u := OpenTail.test s 384
  have cmp : execBlock I SealAvx2.cmpq384Rbx s = some (u,[]) := rfl
  have flag := OpenTail.compare s 384 (by decide)
  have hu : Boundary true u b st i kp r0 r1 key aad rest :=
    h.same ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl rfl
  have qu : Queued true initial u b i j r0 r1 aad :=
    ⟨q.dst,q.bytes,⟨q.acc.lt,q.acc.mod⟩,q.cnt,q.r8⟩
  by_cases big : 384 < (s.vg.gpr .rbx).toNat
  · rw [decide_eq_true big] at flag
    obtain ⟨t, run, ret⟩ := avx_largest hu qu ks big hi
    obtain ⟨_, ⟨_, body⟩, suffix⟩ := run.split
    exact ⟨t, Runs.seq ⟨_, Exec.seq (Exec.block cmp) (Exec.iteT flag body)⟩ suffix, OpenTail.returned_test ret⟩
  · rw [decide_eq_false big] at flag
    obtain ⟨t, run, ret⟩ := qu.finish hu ks (Nat.le_of_not_gt big)
    obtain ⟨_, ⟨_, body⟩, suffix⟩ := run.split
    exact ⟨t, Runs.seq ⟨_, Exec.seq (Exec.block cmp) (Exec.iteF flag body)⟩ suffix, OpenTail.returned_test ret⟩

def sseBody : Prog I := seqs [.block SealSse.mainLoop, wideRounds false, WideStore.lastSse]

theorem sse_last (h : Boundary false s b st i kp r0 r1 key aad rest)
    (q : Queued false initial s b i j r0 r1 aad) (ks : b.ks = ksOf st n)
    (lo : 192 < (s.vg.gpr .rbx).toNat) (hi : (s.vg.gpr .rbx).toNat ≤ 256) :
    ∃ z t, Runs sseBody s z ∧ I.eval .g z = some false ∧
      Runs (.seq WideStore.exitSse (SealHash.suffix false)) z t ∧ b.Returned true s t key aad rest := by
  obtain ⟨v, _, e, f, regs, hv⟩ := WideInit.setup h
  obtain ⟨u, run, g, rows, slots, c, acc⟩ := catch_up hv (q.after_setup h.frame.stack regs)
  have table := hv.table.refresh hv.layout g
  have l := hv.layout.after g.toControl
  rw [h.len] at lo hi
  have le := h.le
  obtain ⟨z, t, stores, flag, finish, ret⟩ := WideStore.seal_sse c l (hv.frame.refresh g)
    (by change _ < b.len; omega) (by change b.len ≤ _; omega) h.size (n := n) ks slots rows acc (table.mask l)
  have start : Runs (.block SealSse.mainLoop) s v := ⟨_, Exec.block e⟩
  exact ⟨z, t, start.seq (run.seq stores), flag, finish, (ret.refresh hv.frame.stack g).refresh h.frame.stack f⟩

end rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal.avx_exit' depends on axioms: [propext,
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
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal.avx_exit

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal.sse_last' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr12_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr4_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr8_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb16._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb8._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pxor_W._native.bv_decide.ax_1_43,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12b._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7b._native.bv_decide.ax_1_45] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal.sse_last
