module
public import Rind.X86_64.ChaCha20Poly1305SseNext
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad
open rind.spec.chacha20stream (ksOf)
open Rind.X86_64.ChaCha20Poly1305

/-!
# The SSE4.1 seal outer loop

A final iteration can leave 193–256 bytes in the current batch, or
store all 256 bytes and leave at most 192 for the smaller dispatch.
Every taken back edge consumes exactly four blocks.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal

open WideFeed (Block)
open OpenTail (test)

variable {s t : S} {b : Buffer} {st : Block} {i j n : Nat} {initial : Bool}
  {kp r0 r1 : Addr} {key aad : List VG.Byte} {rest : List Region}

theorem sse_next (h : Boundary false s b st i kp r0 r1 key aad rest)
    (q : Queued false initial s b i j r0 r1 aad) (ks : b.ks = ksOf st n)
    (lo : 256 < (s.vg.gpr .rbx).toNat) (limit : b.len < 2^63) :
    ∃ b' t, Runs sseBody s t ∧ Boundary false t b' st (i+4) kp r0 r1 key aad rest ∧
      Queued false false t b' (i+4) (64*i) r0 r1 aad ∧ b'.ks = b.ks ∧ b'.len = b.len ∧
      Back true b s b' t key aad rest ∧ I.eval .g t = some (decide (192 < (t.vg.gpr .rbx).toNat)) := by
  obtain ⟨v, _, e, f, regs, hv⟩ := WideInit.setup h
  obtain ⟨u, run, g, rows, slots, c, acc⟩ := catch_up hv (q.after_setup h.frame.stack regs)
  have table := hv.table.refresh hv.layout g
  have l := hv.layout.after g.toControl
  rw [h.len] at lo
  obtain ⟨b', t, stores, nt, qt, keyeq, len, back, flag⟩ := store_four c l (hv.frame.refresh g) table
    (by change _ < b.len; omega) limit h.sigma h.size (n := n) ks slots rows acc
  have start : Runs (.block SealSse.mainLoop) s v := ⟨_, Exec.block e⟩
  exact ⟨b', t, start.seq (run.seq stores), nt, qt, keyeq, len,
    fun z ret => ((back z ret).refresh hv.frame.stack g).refresh h.frame.stack f, flag⟩

private theorem small_exit (h : Boundary false s b st i kp r0 r1 key aad rest)
    (q : Queued false initial s b i j r0 r1 aad) (ks : b.ks = ksOf st n)
    (hi : (s.vg.gpr .rbx).toNat ≤ 192) :
    ∃ t, Runs (.seq WideStore.exitSse (SealHash.suffix false)) s t ∧
      b.Returned true s t key aad rest := by
  let u := test s 192
  have cmp : execBlock I SealSse.cmpq192Rbx s = some (u,[]) := rfl
  have flag := OpenTail.compare s 192 (by decide)
  rw [decide_eq_false (Nat.not_lt.mpr hi)] at flag
  have hu : Boundary false u b st i kp r0 r1 key aad rest :=
    h.same ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl rfl
  have qu : Queued false initial u b i j r0 r1 aad :=
    ⟨q.dst,q.bytes,⟨q.acc.lt,q.acc.mod⟩,q.cnt,q.r8⟩
  obtain ⟨t, run, ret⟩ := qu.finish hu ks hi
  obtain ⟨_, ⟨_, body⟩, suffix⟩ := run.split
  exact ⟨t, Runs.seq ⟨_, Exec.seq (Exec.block cmp) (Exec.iteF flag body)⟩ suffix, OpenTail.returned_test ret⟩

theorem outer {s : S} {b : Buffer} {i j : Nat} {initial : Bool}
    (h : Boundary false s b st i kp r0 r1 key aad rest)
    (q : Queued false initial s b i j r0 r1 aad) (ks : b.ks = ksOf st n)
    (lo : 192 < (s.vg.gpr .rbx).toNat) (limit : b.len < 2^63) :
    ∃ z t, Runs (.loop sseBody .g) s z ∧ Runs (.seq WideStore.exitSse (SealHash.suffix false)) z t ∧
      b.Returned true s t key aad rest := by
  by_cases big : 256 < (s.vg.gpr .rbx).toNat
  · obtain ⟨b', v, ⟨_, e⟩, hv, qv, keyeq, len, back, flag⟩ := sse_next h q ks big limit
    by_cases more : 192 < (v.vg.gpr .rbx).toNat
    · rw [decide_eq_true more] at flag
      obtain ⟨z, t, ⟨_, run⟩, finish, ret⟩ := outer hv qv (keyeq.trans ks) more (by rw [len]; exact limit)
      exact ⟨z, t, ⟨_, Exec.loopNext e flag run⟩, finish, back t ret⟩
    · rw [decide_eq_false more] at flag
      obtain ⟨t, finish, ret⟩ := small_exit hv qv (keyeq.trans ks) (Nat.le_of_not_gt more)
      exact ⟨v, t, ⟨_, Exec.loopExit e flag⟩, finish, back t ret⟩
  · obtain ⟨z, t, ⟨_, e⟩, flag, finish, ret⟩ := sse_last h q ks lo (Nat.le_of_not_gt big)
    exact ⟨z, t, ⟨_, Exec.loopExit e flag⟩, finish, ret⟩
termination_by b.len - 64*i
decreasing_by rw [h.len] at big; omega

def chooseTail : Prog I := .ite .a (.block SealSse.mainRounds_3) (arms false)

def afterInit : Prog I := seqs [.block SealSse.mainInit_2,
  .ite .be (.block []) (.seq (.loop sseBody .g) (.block SealSse.cmpq192Rbx)), chooseTail]

/-- After the first 192 bytes, execute all remaining batches and either
tail. No upper bound on the number of loop iterations is assumed. -/
theorem through_batches (h : Boundary false s b st i kp r0 r1 key aad rest)
    (q : Queued false initial s b i j r0 r1 aad) (ks : b.ks = ksOf st n) (limit : b.len < 2^63) :
    ∃ t, Runs (.seq afterInit (SealHash.suffix false)) s t ∧ b.Returned true s t key aad rest := by
  let u := test s 192
  have cmp : execBlock I SealSse.mainInit_2 s = some (u,[]) := rfl
  have flag := below s 192 (by decide)
  by_cases short : (s.vg.gpr .rbx).toNat ≤ 192
  · rw [decide_eq_true short] at flag
    obtain ⟨t, run, ret⟩ := small_exit h q ks short
    obtain ⟨_, exit, finish⟩ := run.split
    obtain ⟨v, ⟨_, first⟩, tail⟩ := Runs.split (a := .block SealSse.cmpq192Rbx) (b := chooseTail) exit
    cases first with
    | block e =>
      have eq : u = v := (Prod.mk.inj (Option.some.inj (cmp.symm.trans e))).1
      subst v
      have skip : Runs (.ite .be (.block []) (.seq (.loop sseBody .g) (.block SealSse.cmpq192Rbx))) u u :=
        ⟨_, Exec.iteT flag (Exec.block rfl)⟩
      exact ⟨t, (Runs.seq ⟨_, Exec.block cmp⟩ (skip.seq tail)).seq finish, ret⟩
  rw [decide_eq_false short] at flag
  have hu : Boundary false u b st i kp r0 r1 key aad rest :=
    h.same ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl rfl
  have qu : Queued false initial u b i j r0 r1 aad :=
    ⟨q.dst,q.bytes,⟨q.acc.lt,q.acc.mod⟩,q.cnt,q.r8⟩
  obtain ⟨z, t, loop, run, ret⟩ := outer hu qu ks (Nat.lt_of_not_ge short) limit
  obtain ⟨_, exit, finish⟩ := run.split
  obtain ⟨_, last, tail⟩ := Runs.split (a := .block SealSse.cmpq192Rbx) (b := chooseTail) exit
  obtain ⟨_, body⟩ := loop.seq last
  exact ⟨t, (Runs.seq ⟨_, Exec.block cmp⟩ (Runs.seq ⟨_, Exec.iteF flag body⟩ tail)).seq finish,
    OpenTail.returned_test ret⟩

end rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal.through_batches' depends on axioms: [propext,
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
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal.through_batches
