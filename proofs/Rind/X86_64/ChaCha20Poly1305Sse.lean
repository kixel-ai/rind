module
public import Rind.X86_64.ChaCha20Poly1305SseInit
public import Rind.X86_64.ChaCha20Poly1305SseShort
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
# Both SSE4.1 programs after the shared prologue

The comparison is unsigned, with 128 bytes on the short path. Each
branch finishes its data loop before the shared suffix executes.
-/

open Interleave.Small.OpenTail (test returned_test)
open Interleave.Small.Seal (longSse shortSse finishSse below)

theorem sse_seal (h : Start s b aad rest) (d : Data s.vg st) (ks : b.ks = ksOf st n)
    (large : 128 < b.len) (bound : b.len < 2^63) :
    ∃ z, Runs (.seq longSse finishSse) s z ∧ b.Returned true s z (otk st) aad rest := by
  obtain ⟨v,setup,f,ten,rows,slots⟩ := sse_start h d
  obtain ⟨u,loop,g,rolled,saved⟩ := sse_rounds (h.after f) d.len ten rows slots
  obtain ⟨t,feed,l,stored,prev,live⟩ := sse_seal_feed (h.after (f.trans g)) d.len rolled saved
  have full := (f.trans g).trans l
  have ht := h.after full
  have frame := ht.frame stored d.len
  obtain ⟨w,ad,k,c,fr,_,a⟩ := hash_ad ht.cursor frame ht.ad
  have out : Interleave.Small.Blocks .s192 w.vg st 0 keyBlock := by
    intro r hr hi ok
    rw [Interleave.Small.get,k.loVec,k.hiVec]
    exact live r hr hi ok
  obtain ⟨z,run,ret⟩ := Interleave.Small.Seal.after_ad c (ht.layout.after k.toControl)
    (ht.table.after k.toControl ht.cursor.done c.done) fr (previous prev k.toControl (by intros; rw [k.mem]))
    d.sigma d.len ks out a large bound
  exact ⟨z,Interleave.Small.Seal.rejoin setup loop feed ad run,
    h.returned full (ret.before frame.stack ht.cursor.done c.done k.toControl)⟩

def shortOpenSse : Prog I := seqs [.block OpenSse.upTo128,.loop (.block OpenSse.upTo128Rounds) (.vg .ne),
  seqs [.block OpenSse.upTo128Rounds_1,Rind.X86_64.PolyHashAd.prog],
  OpenXor.vectorLoop false OpenSse.upTo128XorHash_1]

def sseBody (isSeal : Bool) : Prog I :=
  if isSeal then seqs [.block SealSse.entry_1,.ite .be shortSse longSse,finishSse]
  else seqs [.block OpenSse.entry_1,.ite .be shortOpenSse openLong,Finish.code false false]

theorem sse_eq (isSeal : Bool) : (if isSeal then sealSse else openSse) =
    .seq (.block SealSse.prologue) (sseBody isSeal) := by cases isSeal <;> rfl

theorem Start.tested (h : Start s b aad rest) (k : Nat) : Start (test s k) b aad rest :=
  ⟨⟨h.layout.base,h.layout.aligned,h.layout.table⟩,
    ⟨h.table.aligned,h.table.read,h.table.word,h.table.sep⟩,
    ⟨h.cursor.src,h.cursor.dst,h.cursor.len,h.cursor.done⟩,⟨h.ad.size,h.ad.read,h.ad.bytes⟩,
    h.lengths,h.writable,h.wr,h.stack,h.adSep,h.bound⟩

theorem Data.tested (d : Data s.vg st) (k : Nat) : Data (test s k).vg st :=
  ⟨d.len,d.sigma,d.key0,d.key1,d.nonce⟩

theorem choose {x y tail : Prog I} {ops : List Ins} {k : Nat} (e : execBlock I ops s = some (test s k,[]))
    (flag : I.eval .be (test s k) = some true) (run : Runs (.seq x tail) (test s k) t) :
    Runs (seqs [.block ops,.ite .be x y,tail]) s t := by
  obtain ⟨_,⟨_,a⟩,⟨_,c⟩⟩ := run.split
  exact ⟨_,Exec.seq (Exec.block e) (Exec.seq (Exec.iteT flag a) c)⟩

theorem skip {x y tail : Prog I} {ops : List Ins} {k : Nat} (e : execBlock I ops s = some (test s k,[]))
    (flag : I.eval .be (test s k) = some false) (run : Runs (.seq y tail) (test s k) t) :
    Runs (seqs [.block ops,.ite .be x y,tail]) s t := by
  obtain ⟨_,⟨_,a⟩,⟨_,c⟩⟩ := run.split
  exact ⟨_,Exec.seq (Exec.block e) (Exec.seq (Exec.iteF flag a) c)⟩

theorem sse (isSeal : Bool) (h : Start s b aad rest) (d : Data s.vg st) (ks : b.ks = ksOf st n)
    (bound : b.len < 2^63) :
    ∃ z, Runs (sseBody isSeal) s z ∧ b.Returned isSeal s z (otk st) aad rest := by
  have e : execBlock I SealSse.entry_1 s = some (test s 128,[]) := rfl
  have flag := below s 128 (by decide)
  rw [h.cursor.len,Nat.sub_zero] at flag
  have ht := h.tested 128
  have dt := d.tested (s := s) 128
  by_cases short : b.len ≤ 128
  · rw [decide_eq_true short] at flag
    obtain ⟨z,run,ret⟩ := sse_short isSeal ht dt ks short
    refine ⟨z,?_,returned_test ret⟩
    cases isSeal
    · exact choose (x := shortOpenSse) (y := openLong) (tail := Finish.code false false) e flag run
    · exact choose (x := shortSse) (y := longSse) (tail := finishSse) e flag run
  rw [decide_eq_false short] at flag
  cases isSeal
  · obtain ⟨z,run,ret⟩ := sse_open ht dt ks
    exact ⟨z,skip (x := shortOpenSse) e flag run,returned_test ret⟩
  · obtain ⟨z,run,ret⟩ := sse_seal ht dt ks (by omega) bound
    exact ⟨z,skip (x := shortSse) e flag run,returned_test ret⟩

end rind.x86_64.chacha20poly1305asm.Entry

/-- info: 'rind.x86_64.chacha20poly1305asm.Entry.sse' depends on axioms: [propext,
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
#print axioms rind.x86_64.chacha20poly1305asm.Entry.sse
