module
public import Rind.X86_64.ChaCha20Poly1305Entry
public import Rind.X86_64.ChaCha20Poly1305SseFeed
public import Rind.X86_64.ChaCha20Poly1305ShortOpen
public import Rind.X86_64.ChaCha20Poly1305SealFirst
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
# SSE4.1 up to 128 bytes

The two directions use different register groups for the key block.
Both store its first two rows on the frame before hashing the AAD.
-/

def sseSetup (isSeal : Bool) := if isSeal then SealSse.upTo128 else OpenSse.upTo128
def sseRounds (isSeal : Bool) := if isSeal then SealSse.upTo128Rounds else OpenSse.upTo128Rounds
def sseFeed (isSeal : Bool) := if isSeal then SealSse.upTo128Rounds_1 else OpenSse.upTo128Rounds_1

def sseRegs (isSeal : Bool) : List XReg :=
  if isSeal then .xmm0 :: SealHash.rest false else Interleave.ShortOpen.head false :: Interleave.ShortOpen.rest false

def Two (isSeal : Bool) (g : State) (st : Block) : Prop :=
  Rows g (if isSeal then .xmm0 else .xmm1) (if isSeal then .xmm4 else .xmm5)
    (if isSeal then .xmm8 else .xmm9) (if isSeal then .xmm12 else .xmm13) (keyBlock (bump st 1)) ∧
  Rows g (if isSeal then .xmm1 else .xmm2) (if isSeal then .xmm5 else .xmm6)
    (if isSeal then .xmm9 else .xmm10) (if isSeal then .xmm13 else .xmm14) (keyBlock (bump st 2))

theorem sse_key (isSeal : Bool) (h : Start s b aad rest) (d : Data s.vg st) :
    ∃ v t, Runs (.block (sseSetup isSeal)) s v ∧
      Runs (.seq (.loop (.block (sseRounds isSeal)) (.vg .ne)) (.block (sseFeed isSeal))) v t ∧
      Setup s t ∧ Stored t.vg.mem (t.vg.gpr .rbp) st ∧ Two isSeal t.vg st := by
  have sigma : s.vg.load128 (kAt s.vg.syms 0) = some (row st 0) := by
    rw [d.sigma]; exact h.table.load 0 (by decide)
  have one : s.vg.load128 (kAt s.vg.syms 112) = some (ofDwords 1 0 0 0) := h.table.load 7 (by decide)
  obtain ⟨v,e,a,c,f,ten,key0,key1,ctr,mem,syms,rd,wr,gpr,lo,mx⟩ :=
    sse_short_setup isSeal s st d.len sigma one (h.table.align _ _ (.inl rfl) (by decide))
      (h.table.align _ _ (.inl rfl) (by decide)) d.key0 d.key1 d.nonce
  have ctrl : Buffer.Control s v := ⟨gpr _ (by decide),gpr _ (by decide),rd,wr,syms,lo,mx⟩
  have prep := Setup.same ctrl gpr mem
  have hv := h.after prep
  have feed : SseShortFeedPre v.vg st := by
    refine ⟨by rw [d.sigma]; exact hv.table.load 0 (by decide),hv.table.load 7 (by decide),
      hv.table.load 10 (by decide),?_,by simpa using hv.slot 0 16 (by decide),hv.slot 16 16 (by decide),
      ?_,?_,key0,key1,ctr⟩
    · intro o ho
      apply hv.table.align _ _ (.inl rfl)
      simp at ho
      rcases ho with rfl | rfl | rfl <;> decide
    · have := hv.layout.aligned; omega
    · have := hv.layout.aligned; bv_omega
  obtain ⟨t,_,run,x,y,m,g,read,write,stat,l,z⟩ := sse_short_rounds_feed isSeal v st d.len
    (hv.table.masks .s64) ten feed a c f
  have keep : Buffer.Control v t := ⟨g _ (by decide),g _ (by decide),read,write,stat,l,z⟩
  refine ⟨v,t,⟨_,Exec.block e⟩,⟨_,run⟩,prep.trans (Setup.key_store keep g hv.layout ?_),?_,x,y⟩
  · intro q hq
    rw [m]
    exact (Mem.write_apply (by bv_omega)).trans (Mem.write_apply (by bv_omega))
  · rw [keep.bp,m]
    exact sse_stored _ _ _

theorem sse_stream {isSeal : Bool} (rows : Two isSeal t.vg st) (len : st.length = 16)
    (ks : b.ks = ksOf st n) (short : b.len ≤ 128) :
    SealHash.Stream false b t 0 (sseRegs isSeal) := by
  have bound := b.enough
  rw [ks,chacha20stream.length_ksOf _ len] at bound
  have chunk (i k : Nat) (hk : k < 4) (live : 64*i+16*k < b.len) :
      (row (keyBlock (bump st (i+1))) k).toLEBytes = (b.ks.drop (64*i+16*k)).take 16 := by
    rw [ks]
    exact (chacha20stream.ksOf_chunk _ len n i k (by omega) hk).symm
  obtain ⟨⟨a,b',c,d⟩,e,f,g,h⟩ := rows
  cases isSeal <;>
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,short⟩ <;>
    intro live <;> change (t.vg.xmm _).toLEBytes = _ <;>
    first
    | exact (congrArg BitVec.toLEBytes a).trans (chunk 0 0 (by decide) live)
    | exact (congrArg BitVec.toLEBytes b').trans (chunk 0 1 (by decide) live)
    | exact (congrArg BitVec.toLEBytes c).trans (chunk 0 2 (by decide) live)
    | exact (congrArg BitVec.toLEBytes d).trans (chunk 0 3 (by decide) live)
    | exact (congrArg BitVec.toLEBytes e).trans (chunk 1 0 (by decide) live)
    | exact (congrArg BitVec.toLEBytes f).trans (chunk 1 1 (by decide) live)
    | exact (congrArg BitVec.toLEBytes g).trans (chunk 1 2 (by decide) live)
    | exact (congrArg BitVec.toLEBytes h).trans (chunk 1 3 (by decide) live)

def sseShort (isSeal : Bool) : Prog I :=
  if isSeal then .seq Interleave.Small.Seal.shortSse Interleave.Small.Seal.finishSse
  else .seq (seqs [.block OpenSse.upTo128,.loop (.block OpenSse.upTo128Rounds) (.vg .ne),
    seqs [.block OpenSse.upTo128Rounds_1,Rind.X86_64.PolyHashAd.prog],
    OpenXor.vectorLoop false OpenSse.upTo128XorHash_1]) (Finish.code false false)

theorem sse_short (isSeal : Bool) (h : Start s b aad rest) (d : Data s.vg st)
    (ks : b.ks = ksOf st n) (short : b.len ≤ 128) :
    ∃ z, Runs (sseShort isSeal) s z ∧ b.Returned isSeal s z (otk st) aad rest := by
  obtain ⟨v,t,setup,rounds,f,stored,rows⟩ := sse_key isSeal h d
  have ht := h.after f
  have frame := ht.frame stored d.len
  obtain ⟨u,ad,g,c,fr,openAcc,sealAcc⟩ := hash_ad ht.cursor frame ht.ad
  have live : Two isSeal u.vg st := by
    unfold Two Rows
    rw [g.loVec]
    exact rows
  have stream := sse_stream (b := reset b t) live d.len ks short
  obtain ⟨_,loop,feed⟩ := rounds.split
  have before {isSeal : Bool} {z : S} (ret : (reset b t).Returned isSeal u z (otk st) aad rest) :
      b.Returned isSeal s z (otk st) aad rest :=
    h.returned f (ret.before frame.stack ht.cursor.done c.done g.toControl)
  cases isSeal
  · obtain ⟨z,run,ret⟩ := Interleave.ShortOpen.after_ad false c fr openAcc stream
    obtain ⟨_,vectors,finish⟩ := run.split
    exact ⟨z,(setup.seq (loop.seq ((feed.seq ad).seq vectors))).seq finish,before ret⟩
  · have table := ht.table.after g.toControl ht.cursor.done c.done
    obtain ⟨z,run,ret⟩ := Interleave.Small.Seal.short_after_ad c fr
      (fun pos => (table.mask (ht.layout.after g.toControl) pos).toMask) sealAcc stream
    exact ⟨z,(setup.seq (loop.seq (feed.seq ad))).seq run,before ret⟩

end rind.x86_64.chacha20poly1305asm.Entry

/-- info: 'rind.x86_64.chacha20poly1305asm.Entry.sse_short' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr12_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr4_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.palignr8_W._native.bv_decide.ax_1_7,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb16._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pshufb8._native.bv_decide.ax_1_48,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.pxor_W._native.bv_decide.ax_1_43,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot12a._native.bv_decide.ax_1_45,
 _private.Rind.X86_64.ChaCha20Poly1305Lanes.0.rind.x86_64.chacha20poly1305asm.rot7a._native.bv_decide.ax_1_45] -/
#guard_msgs in
#print axioms rind.x86_64.chacha20poly1305asm.Entry.sse_short
