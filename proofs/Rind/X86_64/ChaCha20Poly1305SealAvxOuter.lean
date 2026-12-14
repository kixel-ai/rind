module
public import Rind.X86_64.ChaCha20Poly1305SealPipeline
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad
open rind.spec.chacha20stream (ksOf)
open Rind.X86_64.ChaCha20Poly1305
open Rind.X86_64.ChaCha20Poly1305.SealAvx2

/-!
# AVX2 seal's outer loop

A taken back edge executes the start of the following batch.
At exit, two more hashes leave 480 bytes of pending ciphertext.
Skipping the loop leaves the initial 448 bytes instead.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal.Pipeline

open WideFeed (Block)
open SealHash (value)

variable {s t : S} {b : Buffer} {st : Block} {i j n : Nat} {initial : Bool}
  {kp r0 r1 : Addr} {key aad : List VG.Byte} {rest : List Region}

def body : Prog I := seqs [sealLoop, .block mainLoopRoundsEntry_1, .ite .le (.block []) (lead false)]

def loop : Prog I := seqs [lead true,.loop body .g,.block mainLoopRoundsEntry_2]

def afterFirst : Prog I := seqs [.block cmpq512Rbx,.ite .be (.block []) loop,avxExit]

private theorem exit (h : Boundary true s b st (i+8) kp r0 r1 key aad rest)
    (dst : s.vg.gpr .rdi = b.atByte (64*i)) (acc : Acc s (value b r0 r1 aad (64*i)))
    (ks : b.ks = ksOf st n) (small : (s.vg.gpr .rbx).toNat ≤ 512) :
    ∃ v t, Runs (.block mainLoopRoundsEntry_2) s v ∧ Runs (.seq avxExit (SealHash.suffix true)) v t ∧
      b.Returned true s t key aad rest := by
  obtain ⟨v, _, e, hv, q, ctrl⟩ := next_avx h dst (by omega) acc
  obtain ⟨t, run, ret⟩ := avx_exit hv q ks (by rw [hv.len,← h.len]; exact small)
  exact ⟨v,t,⟨_,Exec.block e⟩,run,ret.before h.frame.stack h.done hv.done ctrl⟩

private theorem outer {s : S} {b : Buffer} {i j : Nat} {initial : Bool}
    (h : Boundary true s b st i kp r0 r1 key aad rest)
    (dst : s.vg.gpr .rdi = b.atByte j) (acc : Acc s (value b r0 r1 aad j))
    (bytes : j+16*count initial+32 = 64*i) (fit : 64*i+512 < b.len) (limit : b.len < 2^63)
    (ks : b.ks = ksOf st n) :
    ∃ v u w t, Runs (lead initial) s v ∧ (initial = false → I.eval .g v = some true) ∧
      Runs (.loop body .g) v u ∧ Runs (.block mainLoopRoundsEntry_2) u w ∧
      Runs (.seq avxExit (SealHash.suffix true)) w t ∧ b.Returned true s t key aad rest := by
  obtain ⟨v,x,b',first,flag,run,next⟩ := iteration h dst acc bytes fit limit ks
  obtain ⟨_,⟨_,rounds⟩,⟨_,store⟩⟩ := run.split
  have stop := next.stop
  by_cases small : (x.vg.gpr .rbx).toNat ≤ 512
  · rw [decide_eq_true small] at stop
    have last := next.more
    rw [decide_eq_false (Nat.not_lt.mpr small)] at last
    obtain ⟨w,t,e,finish,ret⟩ := exit next.batch next.dst next.acc (next.ks.trans ks) small
    have done : Runs (.loop body .g) v x := ⟨_, Exec.loopExit
      (Exec.seq rounds (Exec.seq store (Exec.iteT stop (Exec.block rfl)))) last⟩
    exact ⟨v,x,w,t,first,flag,done,e,finish,next.back t ret⟩
  rw [decide_eq_false small] at stop
  rw [next.batch.len] at small
  obtain ⟨y,u,w,t,⟨_,head⟩,again,⟨_,rest⟩,e,finish,ret⟩ :=
    outer (initial := false) next.batch next.dst next.acc (by change 64*i+480+32 = _; omega)
      (by omega) (by rw [next.len]; exact limit) (next.ks.trans ks)
  have more : Runs (.loop body .g) v u := ⟨_, Exec.loopNext
    (Exec.seq rounds (Exec.seq store (Exec.iteF stop head))) (again rfl) rest⟩
  exact ⟨v,u,w,t,first,flag,more,e,finish,next.back t ret⟩
termination_by b.len - 64*i
decreasing_by rw [next.len]; omega

theorem through_batches (h : Boundary true s b st i kp r0 r1 key aad rest)
    (q : Queued true true s b i j r0 r1 aad) (ks : b.ks = ksOf st n) (limit : b.len < 2^63) :
    ∃ t, Runs (.seq afterFirst (SealHash.suffix true)) s t ∧ b.Returned true s t key aad rest := by
  let u := OpenTail.test s 512
  have e : execBlock I cmpq512Rbx s = some (u,[]) := rfl
  have flag := below s 512 (by decide)
  have hu : Boundary true u b st i kp r0 r1 key aad rest :=
    h.same ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl rfl rfl
  have qu : Queued true true u b i j r0 r1 aad := ⟨q.dst,q.bytes,⟨q.acc.lt,q.acc.mod⟩,q.cnt,q.r8⟩
  by_cases small : (s.vg.gpr .rbx).toNat ≤ 512
  · rw [decide_eq_true small] at flag
    obtain ⟨t,run,ret⟩ := avx_exit hu qu ks small
    obtain ⟨_,tail,finish⟩ := run.split
    have skip : Runs (.ite .be (.block []) loop) u u := ⟨_,Exec.iteT flag (Exec.block rfl)⟩
    exact ⟨t,(Runs.seq ⟨_,Exec.block e⟩ (skip.seq tail)).seq finish,OpenTail.returned_test ret⟩
  rw [decide_eq_false small] at flag
  rw [h.len] at small
  obtain ⟨_,_,_,t,first,_,run,last,endRun,ret⟩ :=
    outer (initial := true) hu qu.dst qu.acc qu.bytes (by omega) limit ks
  obtain ⟨_,tail,finish⟩ := endRun.split
  obtain ⟨_,exec⟩ := first.seq (run.seq last)
  have long : Runs (.ite .be (.block []) loop) u _ := ⟨_,Exec.iteF flag exec⟩
  exact ⟨t,(Runs.seq ⟨_,Exec.block e⟩ (long.seq tail)).seq finish,OpenTail.returned_test ret⟩

end rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal.Pipeline

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal.Pipeline.through_batches' depends on axioms: [propext,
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
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal.Pipeline.through_batches
