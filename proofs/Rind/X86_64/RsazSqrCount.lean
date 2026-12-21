module
public import Rind.X86_64.RsazSqrTail
@[expose] public section

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz
open Rind.X86_64.RsazSqr

namespace rind.x86_64.rsaz_sqr

/-- Use the destination as the next input, then decrement r8d. -/
def advance : List Ins := [.vg (.mov .rsi (.reg .rdi)), .dec32 .r8]

set_option maxRecDepth 8192 in
theorem tail_split : reduceTail = reduceTail.take 12 ++ (tailCode ++ advance) := by rfl

structure Advanced (v t : S) : Prop where
  input : t.vg.gpr .rsi = v.vg.gpr .rdi
  left : count t = count v - 1
  branch : I.eval (.vg .ne) t = some (decide (1 < count v))
  gpr : ∀ r, r ≠ .rsi → r ≠ .r8 → t.vg.gpr r = v.vg.gpr r
  ymm : t.vg.ymm = v.vg.ymm
  xmm : t.vg.xmm = v.vg.xmm
  ymmHi : t.vg.ymmHi = v.vg.ymmHi
  mem : t.vg.mem = v.vg.mem
  rd : t.vg.rd = v.vg.rd
  wr : t.vg.wr = v.vg.wr
  lo : t.lo = v.lo

theorem advance_ok (v : S) (h : 0 < count v) :
    ∃ t, execBlock I advance v = some (t, []) ∧ Advanced v t := by
  let x := (v.vg.gpr .r8).setWidth 32
  have pos : 0 < x.toNat := h
  have dec : (x - 1).toNat = x.toNat - 1 :=
    BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact pos)
  have zero : x - 1 = 0 ↔ x.toNat = 1 := by
    rw [← BitVec.toNat_inj, dec]
    change x.toNat - 1 = 0 ↔ _
    omega
  apply ex_of_eq
  · rw [execBlock_acc]
    simp only [advance, execAcc_cons, execAcc_nil, Rind.X86_64.exec, Rind.X86_64.addrs,
      VG.X86_64.exec, VG.X86_64.addrs, readSrc, Option.map_some, gpr_setReg, reduceCtorEq, ↓reduceIte]
    rfl
  · rfl
  · constructor
    · rfl
    · change (((x - 1).setWidth 64).setWidth 32).toNat = x.toNat - 1
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, dec]
      have := x.isLt
      omega
    · rw [rsaz_mul.eval_ne' (show _ = some (x - 1 == 0) from rfl)]
      change some (!(x - 1 == 0)) = some (decide (1 < x.toNat))
      by_cases one : x.toNat = 1
      · rw [zero.mpr one, one]; rfl
      · rw [beq_false_of_ne (mt zero.mp one), decide_eq_true (by omega)]
        rfl
    · intro r hr h8
      change (if r = .r8 then _ else if r = .rsi then _ else v.vg.gpr r) = _
      rw [ite_eq_right h8, ite_eq_right hr]
    all_goals rfl

end rind.x86_64.rsaz_sqr
