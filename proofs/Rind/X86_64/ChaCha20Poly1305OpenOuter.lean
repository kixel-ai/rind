module
public import Rind.X86_64.ChaCha20Poly1305OpenIteration
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad
open rind.spec.chacha20stream (ksOf)
open Rind.X86_64.ChaCha20Poly1305

/-!
# Open from the first batch comparison to return

Both unsigned tests include equality on the loop side. A complete
last batch therefore reaches the zero-length exit of the tail.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.OpenExit

open WideFeed (Block)
open Small.OpenTail (test unitBytes returned_test)

variable {s u t : S} {p : Bool} {b : Buffer} {st : Block} {i n : Nat} {kp r0 r1 : Addr}
  {key aad : List VG.Byte} {rest : List Region}

def cmp (p : Bool) := if p then OpenAvx2.mainLoop else OpenSse.mainLoop

def body (p : Bool) : Prog I :=
  if p then seqs [.block (setup p), mainRounds p, .block (post p), .block (cmp p)]
  else .seq (batch p) (.block (cmp p))

def batches (p : Bool) : Prog I :=
  .seq (.block (cmp p)) (.ite (.vg .b) (.block []) (.loop (body p) (.vg .ae)))

def afterInit (p : Bool) : Prog I := .seq (batches p) (code p)

theorem openSse_eq : openSse = open OpenSse in
    seqs [.block prologue, .block entry_1,
      .ite .be (seqs [.block upTo128, .loop (.block upTo128Rounds) (.vg .ne),
        seqs [.block upTo128Rounds_1, Rind.X86_64.PolyHashAd.prog],
        OpenXor.vectorLoop false upTo128XorHash_1])
        (seqs [.block entry_2, .loop (.block initRounds) (.vg .ne),
          seqs [.block initRounds_1, Rind.X86_64.PolyHashAd.prog], afterInit false]),
      Finish.code false false] := rfl

theorem openAvx2_eq : openAvx2 = open OpenAvx2 in
    seqs [.block prologue, .block begin, .block cmpq320Rbx,
      .ite .be (seqs [.block cmpq192Rbx,
        .ite .be (seqs [.block upTo192, .loop (.block upTo192Rounds) (.vg .ne), .block upTo192Rounds_1])
          (seqs [.block upTo320, .loop (.block upTo320Rounds) (.vg .ne), .block upTo320Rounds_1]),
        seqs [.block short, Rind.X86_64.PolyHashAd.prog], OpenXor.vectorLoop true shortHashAndXorLoop_1,
        .block shortTail32, .ite (.vg .b) (.block []) (.block shortTail32_1), .block shortTail32Exit])
        (seqs [.block begin_2, .loop (.block initRounds) (.vg .ne),
          seqs [.block initRounds_1, Rind.X86_64.PolyHashAd.prog, .block initRoundsAfterAd_1],
          .loop (.block initHash) (.vg .ne), .block initHash_1, afterInit true]),
      Finish.code false true] := rfl

private theorem join (run : Runs (batch p) s u) (last : Runs (.block (cmp p)) u t) :
    Runs (body p) s t := by
  cases p
  · exact run.seq last
  obtain ⟨_, entry, rest⟩ := Runs.split (a := .block (setup true))
    (b := .seq (mainRounds true) (.block (post true))) run
  obtain ⟨_, loop, store⟩ := rest.split
  exact entry.seq (loop.seq (store.seq last))

private theorem compare (h : StateAt p s b st i kp r0 r1 key aad rest) :
    let u := test s (64*blocks p)
    execBlock I (cmp p) s = some (u,[]) ∧
      I.eval (.vg .b) u = some (decide (b.len < 64*(i+blocks p))) ∧
      I.eval (.vg .ae) u = some (decide (64*(i+blocks p) ≤ b.len)) := by
  intro u
  have c : u.vg.cf = some (decide (b.len < 64*(i+blocks p))) := by
    change some (decide ((s.vg.gpr .rbx).toNat < (BitVec.ofNat 64 (64*blocks p)).toNat)) = _
    have val : (BitVec.ofNat 64 (64*blocks p)).toNat = 64*blocks p := by cases p <;> rfl
    have le := h.batch.le
    rw [val,h.batch.len,Nat.mul_add]
    simp only [show b.len - 64*i < 64*blocks p ↔ b.len < 64*i+64*blocks p by omega]
  refine ⟨by cases p <;> rfl, c, ?_⟩
  rw [eval_ae, c]
  simp

private theorem exit (h : StateAt p s b st i kp r0 r1 key aad rest) (ks : b.ks = ksOf st n)
    (small : b.len < 64*(i+blocks p)) :
    ∃ t, Runs (.seq (code p) (Finish.code false p)) (test s (64*blocks p)) t ∧
      b.Returned false s t key aad rest := by
  have a := h.tested (64*blocks p)
  have bound : ((test s (64*blocks p)).vg.gpr .rbx).toNat ≤ 4*unitBytes p := by
    rw [a.batch.len]
    cases p <;> simp [unitBytes,blocks] at small ⊢ <;> omega
  obtain ⟨t, run, ret⟩ := through_return a ks bound
  exact ⟨t,run,returned_test ret⟩

private theorem outer {s : S} {b : Buffer} {i : Nat}
    (h : StateAt p s b st i kp r0 r1 key aad rest) (ks : b.ks = ksOf st n)
    (fit : 64*(i+blocks p) ≤ b.len) :
    ∃ u t, Runs (.loop (body p) (.vg .ae)) s u ∧ Runs (.seq (code p) (Finish.code false p)) u t ∧
      b.Returned false s t key aad rest := by
  obtain ⟨v,b',run,next⟩ := iteration h ks fit
  obtain ⟨cmpRun, _, flag⟩ := compare next.state
  obtain ⟨_, e⟩ := join run ⟨_,Exec.block cmpRun⟩
  by_cases more : 64*(i+blocks p+blocks p) ≤ b'.len
  · rw [decide_eq_true more] at flag
    obtain ⟨u,t,⟨_,loop⟩,finish,ret⟩ := outer (next.state.tested (64*blocks p)) (next.ks.trans ks) more
    exact ⟨u,t,⟨_,Exec.loopNext e flag loop⟩,finish,next.back t (returned_test ret)⟩
  rw [decide_eq_false more] at flag
  obtain ⟨t,finish,ret⟩ := exit next.state (next.ks.trans ks) (Nat.lt_of_not_ge more)
  exact ⟨_,t,⟨_,Exec.loopExit e flag⟩,finish,next.back t ret⟩
termination_by b.len - 64*i
decreasing_by
  have pos : 0 < blocks p := by cases p <;> decide
  rw [next.len]
  omega

theorem through_batches (h : StateAt p s b st i kp r0 r1 key aad rest) (ks : b.ks = ksOf st n) :
    ∃ t, Runs (.seq (afterInit p) (Finish.code false p)) s t ∧ b.Returned false s t key aad rest := by
  obtain ⟨e,flag,_⟩ := compare h
  by_cases small : b.len < 64*(i+blocks p)
  · rw [decide_eq_true small] at flag
    obtain ⟨t,run,ret⟩ := exit h ks small
    obtain ⟨_,tail,finish⟩ := run.split
    have skip : Runs (batches p) s (test s (64*blocks p)) :=
      ⟨_,Exec.seq (Exec.block e) (Exec.iteT flag (Exec.block rfl))⟩
    exact ⟨t,(skip.seq tail).seq finish,ret⟩
  rw [decide_eq_false small] at flag
  obtain ⟨u,t,⟨_,loop⟩,run,ret⟩ := outer (h.tested (64*blocks p)) ks (Nat.le_of_not_gt small)
  obtain ⟨_,tail,finish⟩ := run.split
  have full : Runs (batches p) s u := ⟨_,Exec.seq (Exec.block e) (Exec.iteF flag loop)⟩
  exact ⟨t,(full.seq tail).seq finish,returned_test ret⟩

end rind.x86_64.chacha20poly1305asm.Interleave.OpenExit

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.OpenExit.through_batches' depends on axioms: [propext,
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
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.OpenExit.through_batches
