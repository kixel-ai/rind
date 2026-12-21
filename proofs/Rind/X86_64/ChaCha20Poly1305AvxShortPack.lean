module
public import Rind.X86_64.ChaCha20Poly1305AvxShortFeed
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
# Short AVX2 byte order

Each permutation joins two consecutive rows of one block. The
first low lane went to the one-time key, so data starts at lane one.
-/

open Rind.X86_64.ChaCha20Poly1305.SealAvx2

private theorem low0 (a b : Nat → BitVec 128) : perm2Lanes a b 2 0 = b 0 := rfl
private theorem low1 (a b : Nat → BitVec 128) : perm2Lanes a b 2 1 = a 0 := rfl
private theorem high0 (a b : Nat → BitVec 128) : perm2Lanes a b 19 0 = b 1 := rfl
private theorem high1 (a b : Nat → BitVec 128) : perm2Lanes a b 19 1 = a 1 := rfl

def packShort (three : Bool) :=
  if three then upTo320Rounds_1.drop 15 else upTo192Rounds_1.drop 11

def doubleRow (st : Block) (i k : Nat) :=
  let y := keyBlock (bump st (i+1))
  row y (2*k+1) ++ row y (2*k)

def Packed (three : Bool) (g : State) (st : Block) :=
  g.ymm .xmm0 = doubleRow st 0 0 ∧ g.ymm .xmm4 = doubleRow st 0 1 ∧
  g.ymm .xmm8 = doubleRow st 1 0 ∧ g.ymm .xmm12 = doubleRow st 1 1 ∧
  g.ymm .xmm1 = doubleRow st 2 0 ∧ g.ymm .xmm5 = doubleRow st 2 1 ∧
  (three → g.ymm .xmm9 = doubleRow st 3 0 ∧ g.ymm .xmm13 = doubleRow st 3 1 ∧
    g.ymm .xmm2 = doubleRow st 4 0 ∧ g.ymm .xmm6 = doubleRow st 4 1)

theorem permute (three : Bool) (rows : shortRows three s.vg st keyBlock) :
    ∃ t, execBlock I (packShort three) s = some (t,[]) ∧ novec t.vg = novec s.vg ∧
      t.lo = s.lo ∧ Packed three t.vg st := by
  rw [execBlock_acc]
  cases three <;>
    vec_run [packShort,upTo192Rounds_1,upTo320Rounds_1,List.drop_succ_cons,List.drop_zero,
      low0,low1,high0,high1,reduceCtorEq,Bool.false_eq_true] <;>
    refine ⟨_,rfl,?_,rfl,?_⟩
  all_goals simp only [novec_setV]
  all_goals simp only [Packed,State.ymm,xmm_setV,ymmHi_setV256,reduceCtorEq,↓reduceIte]
  all_goals
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · exact congrArg₂ (fun a b : BitVec 128 => a ++ b) rows.1.2.2.1 rows.1.2.1
    · exact congrArg₂ (fun a b : BitVec 128 => a ++ b) rows.1.2.2.2.2 rows.1.2.2.2.1
    · exact congrArg₂ (fun a b : BitVec 128 => a ++ b) rows.2.1.1.2.1 rows.2.1.1.1
    · exact congrArg₂ (fun a b : BitVec 128 => a ++ b) rows.2.1.1.2.2.2 rows.2.1.1.2.2.1
    · exact congrArg₂ (fun a b : BitVec 128 => a ++ b) rows.2.1.2.2.1 rows.2.1.2.1
    · exact congrArg₂ (fun a b : BitVec 128 => a ++ b) rows.2.1.2.2.2.2 rows.2.1.2.2.2.1
  · intro ok; contradiction
  · intro _
    have out := rows.2.2 rfl
    exact ⟨congrArg₂ (fun a b : BitVec 128 => a ++ b) out.1.2.1 out.1.1,
        congrArg₂ (fun a b : BitVec 128 => a ++ b) out.1.2.2.2 out.1.2.2.1,
        congrArg₂ (fun a b : BitVec 128 => a ++ b) out.2.2.1 out.2.1,
        congrArg₂ (fun a b : BitVec 128 => a ++ b) out.2.2.2.2 out.2.2.2.1⟩


theorem short_pack (three : Bool) (h : Start s b aad rest) (len : st.length = 16)
    (rows : shortRows three s.vg st keyBlock) :
    ∃ t w, execBlock I (keyFirst ++ packShort three) s = some (t,w) ∧ KeyWrite s t st ∧ Packed three t.vg st := by
  have first := rows.1
  rw [bump_zero _ len] at first
  obtain ⟨u,_,e,key,keep⟩ := key_first h first.1.1 first.1.2.1
  have out : shortRows three u.vg st keyBlock := by
    have same (a b c d : XReg) (ne : a ≠ .xmm3 ∧ b ≠ .xmm3 ∧ c ≠ .xmm3 ∧ d ≠ .xmm3)
        (x y : Block) (p : Rows2 s.vg a b c d x y) : Rows2 u.vg a b c d x y := by
      unfold Rows2 Rows
      rw [(keep a ne.1).1,(keep b ne.2.1).1,(keep c ne.2.2.1).1,(keep d ne.2.2.2).1,
        (keep a ne.1).2,(keep b ne.2.1).2,(keep c ne.2.2.1).2,(keep d ne.2.2.2).2]
      exact p
    exact ⟨same _ _ _ _ (by decide) _ _ rows.1,same _ _ _ _ (by decide) _ _ rows.2.1,
      fun ok => same _ _ _ _ (by decide) _ _ (rows.2.2 ok)⟩
  obtain ⟨t,run,nv,lo,live⟩ := permute three out
  exact ⟨t,_,execBlock_append_of e run,key.after (Setup.vec nv lo) (by have m := congrArg State.mem nv; exact m),live⟩

theorem avx_stream {three : Bool} (live : Packed three s.vg st) (len : st.length = 16)
    (ks : b.ks = ksOf st n) (limit : b.len ≤ if three then 320 else 192) :
    SealHash.Stream true b s 0 (.xmm0 :: SealHash.rest true) := by
  have bound := b.enough
  rw [ks,chacha20stream.length_ksOf _ len] at bound
  have chunk (i k : Nat) (hk : k < 2) (x : XReg) (eq : s.vg.ymm x = doubleRow st i k)
      (fit : 64*i+32*k < b.len) :
      (OpenXor.data true s.vg x).toLEBytes = (b.ks.drop (64*i+32*k)).take 32 := by
    rw [ks]
    exact (congrArg BitVec.toLEBytes eq).trans (OpenXor.chunk32 len (by omega) k hk)
  obtain ⟨a,c,d,e,f,g,more⟩ := live
  refine ⟨chunk 0 0 (by decide) _ a,chunk 0 1 (by decide) _ c,chunk 1 0 (by decide) _ d,
    chunk 1 1 (by decide) _ e,chunk 2 0 (by decide) _ f,chunk 2 1 (by decide) _ g,?_⟩
  cases three
  · exact SealHash.Stream.past true s [.xmm9,.xmm13,.xmm2,.xmm6] limit
  · obtain ⟨j,k,l,m⟩ := more rfl
    exact ⟨chunk 3 0 (by decide) _ j,chunk 3 1 (by decide) _ k,chunk 4 0 (by decide) _ l,
      chunk 4 1 (by decide) _ m,limit⟩

end rind.x86_64.chacha20poly1305asm.Entry
