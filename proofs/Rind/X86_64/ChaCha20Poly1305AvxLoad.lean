module
public import Rind.X86_64.ChaCha20Poly1305SseInit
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
# The first AVX2 register group

Broadcast the key and counter with nonce into both lanes. The first
increment in the static adds one only to the high lane. Subsequent
increments add two to both lanes.
-/

def Pair (g : State) (st : Block) :=
  Rows2 g .xmm0 .xmm4 .xmm8 .xmm12 st (bump st 1)

private theorem broadcast (g : State) (r : XReg) (x y : BitVec 128) :
    (g.setV .l256 r x y).load128 = g.load128 := rfl

private theorem ea_data (g : State) (d : Int) : g.ea (m .r9 d) = g.gpr .r9 + BitVec.ofInt 64 d := rfl

theorem avx_load (h : Start s b aad rest) (d : Data s.vg st) :
    ∃ t, Runs (.block SealAvx2.begin) s t ∧ Setup s t ∧ t.vg.mem = s.vg.mem ∧ Pair t.vg st := by
  let u : S := {s with vg := VOp.exec .vzeroupper s.vg}
  have clear : execBlock I [v .vzeroupper] s = some (u,[]) := rfl
  have hv := h.after (Setup.vec (s := s) (t := u) rfl rfl)
  have sigma : u.vg.load256 (kAt u.vg.syms 0) = some (row st 0 ++ row st 0) := by
    rw [d.sigma]; exact hv.table.pair 0 (by decide)
  have al := hv.table.align 0 32 (.inr rfl) (by decide)
  have one : u.vg.load256 (kAt u.vg.syms 96) = some (ofDwords 1 0 0 0 ++ ofDwords 0 0 0 0) :=
    hv.table.pair 6 (by decide)
  have data : Data u.vg st := ⟨d.len,d.sigma,d.key0,d.key1,d.nonce⟩
  have add (i : Nat) : XBinOp.eval .paddd (row st 3) (ofDwords (BitVec.ofNat 32 i) 0 0 0) =
      row (bump st i) 3 := by
    simpa only [bump_zero _ d.len,Nat.zero_add] using advance d.len 0 i
  have low : XBinOp.eval .paddd (row st 3) (ofDwords 0 0 0 0) = row st 3 := by
    have z := add 0
    rw [bump_zero _ d.len] at z
    exact z
  have high : XBinOp.eval .paddd (row st 3) (ofDwords 1 0 0 0) = row (bump st 1) 3 := add 1
  have run : ∃ t w, execBlock I (SealAvx2.begin.drop 1) u = some (t,w) ∧
      novec t.vg = novec u.vg ∧ t.lo = u.lo ∧ Pair t.vg st := by
    rw [execBlock_acc]
    vec_run [SealAvx2.begin,List.drop_succ_cons,List.drop_zero,ea_data,gpr_setV,broadcast,
      show BitVec.ofInt 64 0 = 0 from rfl,show BitVec.ofInt 64 16 = 16 from rfl,
      show BitVec.ofInt 64 32 = 32 from rfl,show ∀ x : Addr, x + 0 = x from BitVec.add_zero,
      sigma,al,one,data.key0,data.key1,data.nonce,append_lo,append_hi,reduceCtorEq,low,high]
    refine ⟨_,_,rfl,?_,rfl,?_⟩
    · simp only [novec_setV]
    · simp only [Pair,Rows2,Rows,xmm_setV,ymmHi_setV256,reduceCtorEq,↓reduceIte,and_self,
        fixed d.len 1 0 (by decide),fixed d.len 1 1 (by decide),fixed d.len 1 2 (by decide)]
  obtain ⟨t,_,e,nv,lo,rows⟩ := run
  have mem := congrArg State.mem nv
  exact ⟨t,⟨_,Exec.block (execBlock_append_of clear e)⟩,Setup.vec nv lo,mem,rows⟩

theorem Start.load256 (h : Start s b aad rest) {o : Int} {v : BitVec 256}
    (bound : (BitVec.ofInt 64 o).toNat + 32 ≤ 288) (eq : s.vg.mem.readW (spillAt s.vg o) 256 = v) :
    s.vg.load256 (spillAt s.vg o) = some v := by
  have wr : InRegions s.vg.wr (spillAt s.vg o) 32 := h.slot _ _ bound
  rw [State.load256,ite_eq_left (inRegions_rw wr),eq]

theorem high_step (len : st.length = 16) (i : Nat) :
    XBinOp.eval .paddd (row (bump st i) 3) (ofDwords 2 0 0 0) = row (bump st (i+2)) 3 :=
  advance len i 2

theorem first_step (len : st.length = 16) :
    XBinOp.eval .paddd (row st 3) (ofDwords 2 0 0 0) = row (bump st 2) 3 := by
  have step := high_step len 0
  rw [bump_zero _ len] at step
  exact step

end rind.x86_64.chacha20poly1305asm.Entry
