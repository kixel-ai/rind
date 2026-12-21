module
public import Rind.X86_64.ChaCha20Poly1305AvxKey
public import Rind.X86_64.ChaCha20Poly1305OpenFirst
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.polyhashad rind.spec
open rind.spec.chacha20stream (bump keyBlock ksOf clampW)
open rind.spec.poly1305 (padBlocks leNum)
open VG.Spec.Poly1305 (bytesAt)
open rind.chacha20poly1305mem
open Rind.X86_64.ChaCha20Poly1305

namespace rind.x86_64.chacha20poly1305asm.Entry

open WideFeed (Block)

variable {s t u : S} {b : Buffer} {st : Block} {n : Nat} {kp r0 r1 : Addr}
  {key aad : List VG.Byte} {rest : List Region}

/-!
# AVX2 open above 320 bytes

The initial pair supplies the Poly1305 key and the first two YMM
chunks. The saved counter pair starts the main loop at block two.
-/

open Rind.X86_64.ChaCha20Poly1305.OpenAvx2
open Interleave.OpenExit (firstRegs afterInit avx_after_ad)

def avxOpenSaves : List Slot := [(64,.xmm4),(96,.xmm8),(160,.xmm12)]

theorem avx_open_start (h : Start s b aad rest) (len : st.length = 16) (pair : Pair s.vg st) :
    ∃ t, Runs (.block begin_2) s t ∧ Setup s t ∧ t.vg.gpr .r10 = 10 ∧
      first true t.vg st id ∧ Previous true t.vg st 1 := by
  obtain ⟨t,_,e,f,ten,lo,hi,saved,_⟩ := save h true avxOpenSaves (by unfold Valid; decide) (by decide)
  have p : Pair t.vg st := by unfold Pair Rows2 Rows; rw [lo,hi]; exact pair
  have ht := h.after f
  refine ⟨t,⟨_,Exec.block e⟩,f,ten,⟨p.1,fun _ => p.2⟩,by decide,ht.load256 (by decide) ?_,
    ht.load256 (by decide) ?_,ht.load256 (by decide) ?_⟩
  · refine (saved (64,.xmm4) (by decide)).trans ?_
    change t.vg.ymm .xmm4 = _
    rw [State.ymm,p.1.2.1,p.2.2.1,fixed len 1 1 (by decide)]
  · refine (saved (96,.xmm8) (by decide)).trans ?_
    change t.vg.ymm .xmm8 = _
    rw [State.ymm,p.1.2.2.1,p.2.2.2.1,fixed len 1 2 (by decide)]
  · refine (saved (160,.xmm12) (by decide)).trans ?_
    change t.vg.ymm .xmm12 = row (bump st 1) 3 ++ row (bump st 0) 3
    rw [State.ymm,p.1.2.2.2,p.2.2.2.2,bump_zero _ len]

def FirstData (g : State) (st : Block) (a c : XReg) :=
  let y := keyBlock (bump st 1)
  g.ymm a = row y 1 ++ row y 0 ∧ g.ymm c = row y 3 ++ row y 2

theorem first_chunks {a c : XReg} (live : FirstData s.vg st a c) (len : st.length = 16)
    (fit : 64 ≤ b.len) (ks : b.ks = ksOf st n) :
    Batch.Chunks true b.ks 0 (OpenXor.data true s.vg) 0 [a,c] := by
  have le := b.enough
  rw [ks,chacha20stream.length_ksOf _ len] at le
  have pos : 0 < n := by omega
  rw [ks]
  exact ⟨(congrArg BitVec.toLEBytes live.1).trans (OpenXor.chunk32 len pos 0 (by decide)),
    (congrArg BitVec.toLEBytes live.2).trans (OpenXor.chunk32 len pos 1 (by decide)),trivial⟩

def openPack : List Ins :=
  [v (.vperm2i128 .xmm0 .xmm4 .xmm0 19),v (.vperm2i128 .xmm4 .xmm12 .xmm8 19),.vg (.mov .r8 (.reg .r8))]

theorem avx_open_feed (h : Start s b aad rest) (len : st.length = 16) (sigma : row st 0 = Table.lane 0)
    (prev : Previous true s.vg st 1) (rows : first true s.vg st (chacha20.innerBlock^[10])) :
    ∃ t, Runs (.block initRounds_1) s t ∧ KeyWrite s t st ∧ FirstData t.vg st .xmm0 .xmm4 := by
  have constant : s.vg.load256 (kAt s.vg.syms 0) = some (row st 0 ++ row st 0) := by
    rw [sigma]; exact h.table.pair 0 (by decide)
  have init : Rows2 s.vg .xmm0 .xmm4 .xmm8 .xmm12 (chacha20.innerBlock^[10] (bump st 0))
      (chacha20.innerBlock^[10] (bump st 1)) := by
    rw [bump_zero _ len]; exact ⟨rows.1,rows.2 rfl⟩
  obtain ⟨v,_,e,live,k⟩ := WideFeed.packed_eq (i := 0) (j := 1) (g := s.vg) 160 (by decide) len rfl
    constant prev.2.1 prev.2.2.1 prev.2.2.2 init
  have f := Setup.vec k.scalar k.lo
  have mem : v.vg.mem = s.vg.mem := by have z := congrArg State.mem k.scalar; exact z
  rw [bump_zero _ len] at live
  obtain ⟨u,_,run,key,keep⟩ := key_first (h.after f) live.1.1 live.1.2.1
  have pack : ∃ t, execBlock I openPack u = some (t,[]) ∧ Setup u t ∧ t.vg.mem = u.vg.mem ∧
      FirstData t.vg st .xmm0 .xmm4 := by
    refine ⟨?_,?_,?_⟩
    pick_goal 2
    · rfl
    refine ⟨Setup.same ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ ?_ rfl,rfl,?_,?_⟩
    · intro r _
      change (if r = .r8 then u.vg.gpr .r8 else u.vg.gpr r) = _
      split
      · subst r; rfl
      · rfl
    · change (u.vg.ymmHi .xmm4 ++ u.vg.ymmHi .xmm0 : BitVec 256) = row (keyBlock (bump st 1)) 1 ++ row (keyBlock (bump st 1)) 0
      rw [(keep .xmm4 (by decide)).2,(keep .xmm0 (by decide)).2,live.2.1,live.2.2.1]
    · change (u.vg.ymmHi .xmm12 ++ u.vg.ymmHi .xmm8 : BitVec 256) = row (keyBlock (bump st 1)) 3 ++ row (keyBlock (bump st 1)) 2
      rw [(keep .xmm12 (by decide)).2,(keep .xmm8 (by decide)).2,live.2.2.2.1,live.2.2.2.2]
  obtain ⟨t,move,g,m,out⟩ := pack
  exact ⟨t,⟨_,Exec.block (execBlock_append_of (execBlock_append_of e run) move)⟩,
    (key.before f mem).after g m,out⟩

def avxOpenLong : Prog I := seqs [.block begin_2,.loop (.block initRounds) (.vg .ne),
  seqs [.block initRounds_1,Rind.X86_64.PolyHashAd.prog,.block initRoundsAfterAd_1],
  .loop (.block initHash) (.vg .ne),.block initHash_1,afterInit true]

theorem avx_open (h : Start s b aad rest) (len : st.length = 16) (sigma : row st 0 = Table.lane 0)
    (pair : Pair s.vg st) (ks : b.ks = ksOf st n) (fit : 64 ≤ b.len) :
    ∃ z, Runs (.seq avxOpenLong (Finish.code false true)) s z ∧ b.Returned false s z (otk st) aad rest := by
  obtain ⟨v,setup,f,ten,init,prev⟩ := avx_open_start h len pair
  obtain ⟨u,loop,g,mem,rows⟩ := open_rounds true len ((h.after f).table.masks .a128) ten init
  have atU := previous prev g.toControl (by intros; rw [mem])
  obtain ⟨t,feed,l,live⟩ := avx_open_feed (h.after (f.trans g)) len sigma atU rows
  have atT := previous atU l.toControl l.outside
  have full := (f.trans g).trans l.toSetup
  have ht := h.after full
  have frame := ht.frame l.stored len
  obtain ⟨w,ad,k,c,fr,a,_⟩ := hash_ad ht.cursor frame ht.ad
  have atW := previous atT k.toControl (by intros; rw [k.mem])
  have data : FirstData w.vg st .xmm0 .xmm4 := by
    unfold FirstData State.ymm
    rw [k.loVec,k.hiVec]
    exact live
  obtain ⟨_,z,firstBlock,run,ret⟩ := avx_after_ad c (ht.layout.after k.toControl)
    (ht.table.after k.toControl ht.cursor.done c.done) fr atW sigma len ks fit a (first_chunks data len fit ks)
  obtain ⟨_,batches,finish⟩ := run.split
  exact ⟨z,(setup.seq (loop.seq ((feed.seq (ad.seq firstBlock)).seq batches))).seq finish,
    h.returned full (ret.before frame.stack ht.cursor.done c.done k.toControl)⟩

end rind.x86_64.chacha20poly1305asm.Entry
