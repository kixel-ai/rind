module
public import Rind.X86_64.ChaCha20Poly1305AvxLoad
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
# The packed one-time key

The mask clamps the low half and leaves the high half intact.
A single 32-byte store ends exactly where the length words start.
-/

def clampCode (a : XReg) : List Ins :=
  [.vbinSym .vpand .l256 a a (k 160),.vmovdqaStore .l256 (m .rbp 0) a]

structure KeyWrite (s t : S) (st : Block) : Prop extends Setup s t where
  stored : Stored t.vg.mem (t.vg.gpr .rbp) st
  outside : ∀ q, 32 ≤ (q - s.vg.gpr .rbp).toNat → t.vg.mem q = s.vg.mem q

theorem KeyWrite.after (h : KeyWrite s t st) (f : Setup t u) (mem : u.vg.mem = t.vg.mem) :
    KeyWrite s u st :=
  ⟨h.toSetup.trans f,by rw [mem,f.bp]; exact h.stored,by rw [mem]; exact h.outside⟩

theorem KeyWrite.before (h : KeyWrite t u st) (f : Setup s t) (mem : t.vg.mem = s.vg.mem) :
    KeyWrite s u st :=
  ⟨f.trans h.toSetup,h.stored,by rw [← mem,← f.bp]; exact h.outside⟩

theorem avx_clamp (h : Start s b aad rest) (a : XReg)
    (low : s.vg.xmm a = row (keyBlock st) 0) (high : s.vg.ymmHi a = pad st) :
    ∃ t w, execBlock I (clampCode a) s = some (t,w) ∧ KeyWrite s t st ∧
      ∀ x ≠ a, t.vg.xmm x = s.vg.xmm x ∧ t.vg.ymmHi x = s.vg.ymmHi x := by
  have mask : s.vg.load256 (kAt s.vg.syms 160) = some (BitVec.allOnes 128 ++ clampW) :=
    h.table.pair 10 (by decide)
  have al := h.layout.align 0 32 (.inr rfl) (by decide)
  have wr : InRegions s.vg.wr (spillAt s.vg 0) 32 := h.slot _ _ (by decide)
  have pand (x y : BitVec 128) : XBinOp.eval .pand x y = x &&& y := rfl
  let bp := s.vg.gpr .rbp
  let mem := s.vg.mem.writeW bp (pad st ++ r st)
  let t : S := {s with vg := (s.vg.withMem mem).setV .l256 a (r st) (pad st)}
  have run : ∃ w, execBlock I (clampCode a) s = some (t,w) := by
    rw [execBlock_acc]
    vec_run [clampCode,mask,ea_rbp,gpr_setV,spillAt_fold,al,store256_setV,store256_ok,wr,
      State.ymm,low,high,append_lo,append_hi,pand,BitVec.and_allOnes]
    rw [show spillAt s.vg 0 = bp from BitVec.add_zero _]
    exact ⟨_,rfl⟩
  have outside (q : Addr) (hq : 32 ≤ (q-bp).toNat) : t.vg.mem q = s.vg.mem q :=
    Mem.write_apply (Nat.not_lt.mpr hq)
  obtain ⟨_,e⟩ := run
  refine ⟨t,_,e,⟨Setup.key_store ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (fun _ _ => rfl) h.layout outside,
    avx_stored s.vg.mem bp st,outside⟩,?_⟩
  intro x hx
  simp [t,xmm_withMem,ymmHi_withMem,xmm_setV,ymmHi_setV256,hx]

def keyFirst : List Ins :=
  [v (.vperm2i128 .xmm3 .xmm4 .xmm0 2)] ++ clampCode .xmm3

theorem key_first (h : Start s b aad rest) (low : s.vg.xmm .xmm0 = row (keyBlock st) 0)
    (high : s.vg.xmm .xmm4 = row (keyBlock st) 1) :
    ∃ t w, execBlock I keyFirst s = some (t,w) ∧ KeyWrite s t st ∧
      ∀ x ≠ XReg.xmm3, t.vg.xmm x = s.vg.xmm x ∧ t.vg.ymmHi x = s.vg.ymmHi x := by
  let u : S := {s with vg := s.vg.setV .l256 .xmm3 (s.vg.xmm .xmm0) (s.vg.xmm .xmm4)}
  have e : execBlock I [v (.vperm2i128 .xmm3 .xmm4 .xmm0 2)] s = some (u,[]) := rfl
  have f : Setup s u := Setup.vec rfl rfl
  obtain ⟨t,_,run,out,keep⟩ := avx_clamp (st := st) (h.after f) .xmm3 low high
  refine ⟨t,_,execBlock_append_of e run,out.before f rfl,?_⟩
  intro x hx
  rw [(keep x hx).1,(keep x hx).2]
  simp [u,xmm_setV,ymmHi_setV256,hx]

end rind.x86_64.chacha20poly1305asm.Entry
