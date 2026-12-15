module
public import Rind.X86_64.AffineSimd
public import Rind.X86_64.AffineSetup
@[expose] public section

/-! The instructions between the initial square and the first product. -/

namespace rind.x86_64.affine
open VG VG.X86_64 Rind.X86_64.Affine rind.x86_64.asm
open rind.x86_64.mul4x (wa FrameX)
open rind.x86_64.sqrx8xmont

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

theorem por_eq (a b : X) : XBinOp.por.eval a b = a ||| b := rfl
theorem xor_eq (a : X) : XBinOp.pxor.eval a a = 0 := BitVec.xor_self

theorem shuf_or (x : X) : shufDwords x 0xb1 ||| x = x ||| shufDwords x 0xb1 := BitVec.or_comm _ _

theorem do_masks (adx : Bool) (s : S) (b q : Addr)
    (rN : (⟨q,64⟩ : Region) ∈ s.vg.rd ++ s.vg.wr)
    (hp : s.vg.gpr .rsp = b) (hq : s.vg.gpr .rbx = q) (h4 : s.vg.xmm .xmm4 = 0) :
    ∃ t, (∃ tr, execBlock I (masks adx) s = some (t,tr)) ∧
      t.vg.xmm .xmm0 = s.vg.xmm .xmm0 ∧
      t.vg.xmm .xmm5 = broadcast (s.vg.xmm .xmm5) ∧
      t.vg.xmm .xmm4 = broadcast (reduceLanes (s.vg.xmm .xmm3)) ∧
      t.vg.gpr .rsi = ptr adx (wa b 4) ∧ t.vg.gpr .rdi = b ∧
      factors adx t (load s.vg.mem q) (upper s) ∧ t.vg.mem = s.vg.mem ∧
      FrameX s t [.rax,.rdx,.r9,.r10,.r11,.r12,.rsi,.rdi] := by
  cases adx <;>
    simp only [ptr, Bool.false_eq_true, ↓reduceIte, wa, factors, load, upper, BitVec.reduceMul,
      BitVec.sub_eq_add_neg, BitVec.reduceNeg, BitVec.add_assoc, BitVec.reduceAdd, broadcast, reduceLanes] <;>
    apply block_of_run
  case h => rw [execBlock_acc]; wt_run [masks,hp,hq,h4,por_eq,xor_eq,shuf_or]; rfl
  case h => rw [execBlock_acc]; wt_run [masks,hp,hq,h4,por_eq,xor_eq,shuf_or]; rfl
  all_goals wt_close

theorem FrameX.syms {s t : S} {gs : List Reg} (f : FrameX s t gs) : t.vg.syms = s.vg.syms :=
  congrArg (fun x => x.2.2.2.2.2.2.2) f.others

theorem Active.sameX {c : Context} {s t : S} {v : Slots} {gs : List Reg}
    (h : Active c v false s) (f : FrameX s t gs) (sp : Reg.rsp ∉ gs) (m : t.vg.mem = s.vg.mem) :
    Active c v false t := by
  refine ⟨(f.gpr _ sp).trans h.sp,f.wr.trans h.wr,f.rd.trans h.rd,f.lo.trans h.lo,
    (mul4x.others_mxcsr f.others).trans h.mx,(FrameX.syms f).trans h.syms,?_,?_⟩
  · rw [m]; exact h.mem
  · rw [m]; exact h.slots

end rind.x86_64.affine
