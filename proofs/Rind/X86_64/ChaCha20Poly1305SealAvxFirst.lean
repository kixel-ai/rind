module
public import Rind.X86_64.ChaCha20Poly1305SealFirstPairs
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad
open rind.spec.chacha20stream (ksOf)
open Rind.X86_64.ChaCha20Poly1305
open Rind.X86_64.ChaCha20Poly1305.SealAvx2

/-!
# AVX2 seal after the initial AAD hash

The last pair of the initial batch can feed the variable-length
XOR directly. Otherwise it completes 448 bytes of pending output.
-/

namespace rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal.Pipeline

open WideFeed (Block)
open SealHash (value)

variable {s t : S} {b : Buffer} {st : Block} {n : Nat}
  {kp r0 r1 : Addr} {key aad : List VG.Byte} {rest : List Region}

def branch : Prog I := .ite .be (.block []) (.seq (.block initRounds_2) afterFirst)

def initialCode : Prog I := .seq (.block initRoundsAfterAd_1) branch

private theorem seven (h : Batch.At b 0 320 s 320) (rows : OpenXor.Rows true b 320 s.vg)
    (fit : 448 < b.len) (acc : Acc s (value b r0 r1 aad 0)) :
    ∃ t, Runs (.block initRounds_2) s t ∧ Buffer.Control s t ∧ b.Done t.vg.mem 448 ∧
      t.vg.gpr .rsi = b.atByte 448 ∧ (t.vg.gpr .rbx).toNat = b.len - 448 ∧
      Queued true true t b 7 0 r0 r1 aad := by
  let rs := [XReg.xmm0,.xmm4,.xmm8,.xmm12]
  have chunks : Batch.Chunks true b.ks 320 (OpenXor.data true s.vg) 0 rs := by
    have live (k : Nat) (hk : k < 4) := rows k hk (by change 320 + 32*k < b.len; omega)
    exact ⟨live 0 (by decide),live 1 (by decide),live 2 (by decide),live 3 (by decide),trivial⟩
  obtain ⟨u,_,read,hu,f,_,out⟩ := Batch.read_all (k := 0) h rs (by decide) (by decide) fit.le chunks
  obtain ⟨v,_,write,hv,g,_⟩ := Batch.write (avx := true) hu rs fit.le out
  obtain ⟨t,e,k,mem,src,rem,q⟩ := Advance.finish (b := b) (s := v) (i := 7) (j := 0) .firstAvx
    hv.src hv.dst hv.len fit.le rfl ((f.trans g).acc acc)
  exact ⟨t,⟨_,Exec.block (execBlock_append_of (execBlock_append_of read write) e)⟩,
    (f.trans g).control.trans k,by rw [mem]; exact hv.done,src,rem,q⟩

theorem after_ad (c : b.Cursor 0 s) (layout : Layout s) (table : Table s b)
    (frame : b.Frame s kp r0 r1 key aad rest) (prev : Previous true s.vg st 7)
    (sigma : row st 0 = Table.lane 0) (len : st.length = 16) (ks : b.ks = ksOf st n)
    (one : Batch.Chunks true b.ks 0 (OpenXor.data true s.vg) 0 firstRegs)
    (rows : Batch.Available true s.vg st 1 [.third,.second]) (acc : Acc s (value b r0 r1 aad 0))
    (lo : 320 < b.len) (limit : b.len < 2^63) :
    ∃ z, Runs (.seq initialCode (SealHash.suffix true)) s z ∧ b.Returned true s z key aad rest := by
  obtain ⟨t,start,h,f,keep,live,cnt,flag⟩ := initial (Batch.start c frame.writable) lo len ks one rows
  by_cases small : b.len ≤ 448
  · rw [decide_eq_true small] at flag
    have pending : SealHash.Pending true b s r0 r1 aad 320 0 t :=
      ⟨f,h.src,h.dst,h.len,by rw [cnt]; rfl,h.done,by decide,keep _ acc,
        SealHash.Stream.of_rows live small⟩
    obtain ⟨z,_,run,ret⟩ := pending.finish frame c.done lo.le (by decide) (by decide)
      (fun pos => (table.mask layout pos).toMask)
    exact ⟨z,(start.seq ⟨_,Exec.iteT flag (Exec.block rfl)⟩).seq ⟨_,run⟩,ret⟩
  rw [decide_eq_false small] at flag
  obtain ⟨u,store,g,done,src,rem,q⟩ := seven h live (Nat.lt_of_not_ge small) (keep _ acc)
  have ctrl := f.trans g
  have batch : Boundary true u b st 7 kp r0 r1 key aad rest :=
    ⟨layout.after ctrl,table.after ctrl c.done done,frame.after c.done done ctrl,
      prev.after layout frame.stack ctrl c.done done,sigma,len,by omega,src,rem,done⟩
  obtain ⟨z,run,ret⟩ := through_batches batch q ks limit
  obtain ⟨_,more,last⟩ := run.split
  obtain ⟨_,all⟩ := store.seq more
  exact ⟨z,(start.seq ⟨_,Exec.iteF flag all⟩).seq last,ret.before frame.stack c.done done ctrl⟩

def shortPath : Prog I := seqs [.block cmpq192Rbx,
  .ite .be (seqs [.block upTo192,.loop (.block upTo192Rounds) (.vg .ne),.block upTo192Rounds_1])
    (seqs [.block upTo320,.loop (.block upTo320Rounds) (.vg .ne),.block upTo320Rounds_1]),
  seqs [.block short,Rind.X86_64.PolyHashAd.prog,.block shortAfterAd]]

def longPath : Prog I := seqs [.block begin_2,.loop (.block initRounds) (.vg .ne),
  seqs [.block initRounds_1,Rind.X86_64.PolyHashAd.prog,.block initRoundsAfterAd_1],branch]

def suffix : Prog I := seqs [.block shortHashRemainder,
  .ite (.vg .b) (.block []) (.loop (seqs [.block shortHashRemainder_1,.block cmpq16Rcx]) (.vg .ae)),
  .block shortLoop,.ite (.vg .b) (.block []) (.loop (seqs [.block shortLoop_1,.block cmpq32Rbx]) (.vg .ae)),
  .block shortTail,.ite (.vg .b) (.block []) (.block shortTail_1),.block SealAvx2.exit, Finish.code true true]

theorem sealAvx2_eq : sealAvx2 = seqs [.block prologue,.block begin,.block cmpq320Rbx,
    .ite .be shortPath longPath,suffix] := rfl

theorem rejoin_suffix (run : Runs (SealHash.suffix true) s t) : Runs suffix s t := by
  obtain ⟨_,pending,rest⟩ := Runs.split (a := SealHash.Pending.code true)
    (b := .seq (SealHash.xorCode true) (Finish.code true true)) run
  obtain ⟨_,xor,finish⟩ := rest.split
  obtain ⟨_,vectors,last⟩ := Runs.split (a := OpenXor.vectorLoop true (SealHash.body true))
    (b := SealHash.last true) xor
  unfold SealHash.Pending.code at pending
  unfold OpenXor.vectorLoop at vectors
  simp only [SealHash.last, seqs] at pending vectors last
  obtain ⟨_,a,b⟩ := pending.split
  obtain ⟨_,c,d⟩ := vectors.split
  obtain ⟨_,e,f⟩ := last.split
  obtain ⟨_,g,h⟩ := f.split
  exact a.seq (b.seq (c.seq (d.seq (e.seq (g.seq (h.seq finish))))))

theorem short_after_ad (c : b.Cursor 0 s) (frame : b.Frame s kp r0 r1 key aad rest)
    (mask : 0 < b.len % 16 → SealHash.Mask b s) (acc : Acc s (value b r0 r1 aad 0))
    (rows : SealHash.Stream true b s 0 (.xmm0 :: SealHash.rest true)) :
    ∃ u z, Runs (.block shortAfterAd) s u ∧ Runs suffix u z ∧ b.Returned true s z key aad rest := by
  have start : ∃ u, execBlock I shortAfterAd s = some (u,[]) ∧
      SealHash.Pending true b s r0 r1 aad 0 0 u := by
    refine ⟨?_,?_,?_⟩
    pick_goal 2
    · rfl
    refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,c.src,c.dst,c.len,?_,c.done,rfl,⟨acc.lt,acc.mod⟩,?_⟩
    · change (s.vg.gpr .rcx ^^^ s.vg.gpr .rcx).toNat = _
      rw [BitVec.xor_self]; rfl
    · exact rows.congr (fun _ _ => rfl)
  obtain ⟨u,e,h⟩ := start
  obtain ⟨z,_,run,ret⟩ := h.finish frame c.done (Nat.zero_le _) le_rfl rfl mask
  exact ⟨u,z,⟨_,Exec.block e⟩,rejoin_suffix ⟨_,run⟩,ret⟩

theorem rejoin {u v w z : S} (setup : Runs (.block begin_2) s t)
    (rounds : Runs (.loop (.block initRounds) (.vg .ne)) t u)
    (feed : Runs (.block initRounds_1) u v) (ad : Runs Rind.X86_64.PolyHashAd.prog v w)
    (run : Runs (.seq initialCode (SealHash.suffix true)) w z) :
    Runs (.seq longPath suffix) s z := by
  obtain ⟨_,start,last⟩ := run.split
  obtain ⟨_,first,choose⟩ := Runs.split (a := .block initRoundsAfterAd_1) (b := branch) start
  exact (setup.seq (rounds.seq ((feed.seq (ad.seq first)).seq choose))).seq (rejoin_suffix last)

end rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal.Pipeline

/-- info: 'rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal.Pipeline.after_ad' depends on axioms: [propext,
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
#print axioms rind.x86_64.chacha20poly1305asm.Interleave.Small.Seal.Pipeline.after_ad
