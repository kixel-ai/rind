module
public import Rind.X86_64.ChaCha20Poly1305AvxInit
public import Rind.X86_64.ChaCha20Poly1305SealAvxFirst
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
# AVX2 seal above 320 bytes

The first register group splits into the one-time key and the first
64 data bytes. The other three pairs survive the key store and AAD.
-/

open Interleave.Small.Seal.Pipeline

theorem move_size (s : S) :
    ∃ t, execBlock I SealAvx2.short s = some (t,[]) ∧ Setup s t ∧ t.vg.mem = s.vg.mem ∧
      t.vg.xmm = s.vg.xmm ∧ t.vg.ymmHi = s.vg.ymmHi := by
  refine ⟨?_,?_,?_⟩
  pick_goal 2
  · rfl
  refine ⟨Setup.same ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ ?_ rfl,rfl,rfl,rfl⟩
  intro r _
  change (if r = .r8 then s.vg.gpr .r8 else s.vg.gpr r) = _
  split
  · subst r; rfl
  · rfl

def sealPack := (SealAvx2.initRounds_1.drop 16).take 3

theorem avx_pack (h : Start s b aad rest) (rows : eight s.vg st keyBlock) :
    ∃ t w, execBlock I (sealPack ++ clampCode .xmm15 ++ SealAvx2.short) s = some (t,w) ∧
      KeyWrite s t st ∧ FirstData t.vg st .xmm3 .xmm11 ∧ Batch.Available true t.vg st 1 [.third,.second] := by
  obtain ⟨a,x,y,z⟩ := rows
  let g := s.vg.setV .l256 .xmm11 (s.vg.ymmHi .xmm11) (s.vg.ymmHi .xmm15)
  let g' := g.setV .l256 .xmm15 (s.vg.xmm .xmm3) (s.vg.xmm .xmm7)
  let u := {s with vg := g'.setV .l256 .xmm3 (s.vg.ymmHi .xmm3) (s.vg.ymmHi .xmm7)}
  have pack : execBlock I sealPack s = some (u,[]) := rfl
  have f : Setup s u := Setup.vec rfl rfl
  obtain ⟨v,_,e,key,keep⟩ := avx_clamp (st := st) (h.after f) .xmm15 a.1.1 a.1.2.1
  obtain ⟨t,move,g,m,lo,hi⟩ := move_size v
  refine ⟨t,_,execBlock_append_of (execBlock_append_of pack e) move,(key.before f rfl).after g m,?_,?_⟩
  · unfold FirstData State.ymm
    rw [lo,hi,(keep .xmm3 (by decide)).1,(keep .xmm3 (by decide)).2,
      (keep .xmm11 (by decide)).1,(keep .xmm11 (by decide)).2]
    exact ⟨congrArg₂ (fun a b : BitVec 128 => a ++ b) a.2.2.1 a.2.1,
      congrArg₂ (fun a b : BitVec 128 => a ++ b) a.2.2.2.2 a.2.2.2.1⟩
  · have rest : Interleave.Small.Blocks .a384 t.vg st 1 keyBlock := by
      intro r _ high _
      rw [Interleave.Small.get,lo,hi]
      cases high <;> cases r
      · exact Prod.ext (((keep _ (by decide)).1).trans z.1.1) (Prod.ext (((keep _ (by decide)).1).trans z.1.2.1)
          (Prod.ext (((keep _ (by decide)).1).trans z.1.2.2.1) (((keep _ (by decide)).1).trans z.1.2.2.2)))
      · exact Prod.ext (((keep _ (by decide)).1).trans y.1.1) (Prod.ext (((keep _ (by decide)).1).trans y.1.2.1)
          (Prod.ext (((keep _ (by decide)).1).trans y.1.2.2.1) (((keep _ (by decide)).1).trans y.1.2.2.2)))
      · exact Prod.ext (((keep _ (by decide)).1).trans x.1.1) (Prod.ext (((keep _ (by decide)).1).trans x.1.2.1)
          (Prod.ext (((keep _ (by decide)).1).trans x.1.2.2.1) (((keep _ (by decide)).1).trans x.1.2.2.2)))
      · exact Prod.ext (((keep _ (by decide)).2).trans z.2.1) (Prod.ext (((keep _ (by decide)).2).trans z.2.2.1)
          (Prod.ext (((keep _ (by decide)).2).trans z.2.2.2.1) (((keep _ (by decide)).2).trans z.2.2.2.2)))
      · exact Prod.ext (((keep _ (by decide)).2).trans y.2.1) (Prod.ext (((keep _ (by decide)).2).trans y.2.2.1)
          (Prod.ext (((keep _ (by decide)).2).trans y.2.2.2.1) (((keep _ (by decide)).2).trans y.2.2.2.2)))
      · exact Prod.ext (((keep _ (by decide)).2).trans x.2.1) (Prod.ext (((keep _ (by decide)).2).trans x.2.2.1)
          (Prod.ext (((keep _ (by decide)).2).trans x.2.2.2.1) (((keep _ (by decide)).2).trans x.2.2.2.2)))
    exact Batch.available rest


theorem avx_seal_feed (h : Start s b aad rest) (len : st.length = 16)
    (rows : WideFeed.eight s.vg st base (chacha20.innerBlock^[10])) (slots : WideFeed.AvxSlots s.vg st base) :
    ∃ t, Runs (.block SealAvx2.initRounds_1) s t ∧ KeyWrite s t st ∧ Previous true t.vg st 7 ∧
      FirstData t.vg st .xmm3 .xmm11 ∧ Batch.Available true t.vg st 1 [.third,.second] := by
  obtain ⟨v,_,e,live,k,g,m⟩ := WideStore.add (p := true) (i := base) len slots rows
  have f := Setup.same k.control (fun r _ => congrFun g r) m
  change WideFeed.eight v.vg st base keyBlock at live
  rw [eight_eq _ len] at live
  obtain ⟨t,_,run,key,one,rest⟩ := avx_pack (h.after f) live
  have prev : Previous true s.vg st 7 := by
    have last := slots.ctr4
    rw [offset st 6,offset st 7] at last
    exact ⟨by decide,slots.key0,slots.key1,last⟩
  have full := key.before f m
  exact ⟨t,⟨_,Exec.block (execBlock_append_of e run)⟩,full,previous prev full.toControl full.outside,one,rest⟩

theorem avx_seal (h : Start s b aad rest) (len : st.length = 16) (sigma : row st 0 = Table.lane 0)
    (pair : Pair s.vg st) (ks : b.ks = ksOf st n) (large : 320 < b.len) (bound : b.len < 2^63) :
    ∃ z, Runs (.seq longPath suffix) s z ∧ b.Returned true s z (otk st) aad rest := by
  obtain ⟨v,setup,f,ten,rows,slots⟩ := avx_start h len sigma pair
  obtain ⟨u,loop,g,rolled,saved⟩ := avx_rounds (h.after f) len ten rows slots
  obtain ⟨t,feed,l,prev,one,live⟩ := avx_seal_feed (h.after (f.trans g)) len rolled saved
  have full := (f.trans g).trans l.toSetup
  have ht := h.after full
  have frame := ht.frame l.stored len
  obtain ⟨w,ad,k,c,fr,_,a⟩ := hash_ad ht.cursor frame ht.ad
  have data : FirstData w.vg st .xmm3 .xmm11 := by
    unfold FirstData State.ymm
    rw [k.loVec,k.hiVec]
    exact one
  obtain ⟨z,run,ret⟩ := after_ad c (ht.layout.after k.toControl)
    (ht.table.after k.toControl ht.cursor.done c.done) fr (previous prev k.toControl (by intros; rw [k.mem]))
    sigma len ks (first_chunks data len (by change 64 ≤ b.len; omega) ks) (k.available live) a large bound
  exact ⟨z,rejoin setup loop feed ad run,h.returned full (ret.before frame.stack ht.cursor.done c.done k.toControl)⟩

end rind.x86_64.chacha20poly1305asm.Entry
