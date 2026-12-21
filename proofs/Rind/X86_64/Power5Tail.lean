module
public import Rind.X86_64.Power5Head
public import Rind.X86_64.Powerx5Tail
@[expose] public section

/-! # bn_power5's blocks around its calls, run

`setup`, which stores `n0` and the stack pointer in the frame and keeps `rp`, `np`, `-8k`, and the table in XMM
registers, zeroing no scratch word; and `mulArgs`, which passes the multiplication its arguments, `n0`'s address
among them. The calls, their returns, and the epilogue are `bn_powerx5`'s (`Powerx5Tail`). -/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.mul4x rind.x86_64.mulx4x rind.x86_64.powerx5
open rind.x86_64.sqrx8xmont hiding spIte offOf fpOf off_eq setupTrace setup_ok

set_option linter.unusedSimpArgs false

namespace rind.x86_64.power5

/-- The setup's stores: `n0`, then the old stack pointer. -/
def setupTrace (wsp : Addr) : List Leak := [.addr (wa wsp 4), .addr (wa wsp 5)]

set_option maxHeartbeats 4000000 in
theorem setup_ok (s : S) (k : Nat) (wsp np rp tp sp0 n0' : Addr) (L : Nat) (rest : List Region)
    (hL : 48 ≤ L)
    (hwr : s.vg.wr = ⟨wsp, L⟩ :: rest)
    (hrsp : s.vg.gpr .rsp = wsp) (hr9 : s.vg.gpr .r9 = 0 - BitVec.ofNat 64 (8 * k)) (hr8 : s.vg.gpr .r8 = n0')
    (hrax : s.vg.gpr .rax = sp0) (hrcx : s.vg.gpr .rcx = np) (hrdi : s.vg.gpr .rdi = rp)
    (hrdx : s.vg.gpr .rdx = tp) :
    ∃ s', execBlock I Rind.X86_64.Power5.setup s = some (s', setupTrace wsp) ∧
      s'.vg.mem = (s.vg.mem.writeW (wa wsp 4) n0').writeW (wa wsp 5) sp0 ∧
      s'.vg.gpr .r9 = BitVec.ofNat 64 (8 * k) ∧ s'.vg.gpr .r10 = 0 - BitVec.ofNat 64 (8 * k) ∧
      sqrx8x.xlo s' .xmm1 = rp ∧ sqrx8x.xlo s' .xmm2 = np ∧
      sqrx8x.xlo s' .xmm3 = 0 - BitVec.ofNat 64 (8 * k) ∧ sqrx8x.xlo s' .xmm4 = tp ∧
      s'.vg.wr = s.vg.wr ∧ s'.lo = s.lo ∧ others s'.vg = others s.vg ∧
      (∀ r, r ∉ [Reg.r9, .r10] → s'.vg.gpr r = s.vg.gpr r) := by
  have rF : (⟨wsp, L⟩ : Region) ∈ s.vg.wr := by rw [hwr]; exact List.mem_cons_self
  apply ex_of_eq
  · rw [execBlock_acc]
    wt_run [Rind.X86_64.Power5.setup, hrsp, hr9, hr8, hrax, hrcx, hrdi, hrdx, zero_sub_zero_sub, signExtend_32',
      signExtend_40]
    rfl
  · rfl
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, fun r hr => ?_⟩
    all_goals try
      (simp only [xmm_setXmm', xmm_setMem, reduceCtorEq, ↓reduceIte, sqrx8x.xlo, setWidth_zero_append]; done)
    all_goals try (simp only [gpr_setReg, gpr_arithFlags, gpr_setMem, gpr_setXmm, reduceCtorEq, ↓reduceIte]; done)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [gpr_setReg, gpr_arithFlags, gpr_setMem, gpr_setXmm, hr.1, hr.2, ↓reduceIte]

theorem signExtend_32'' : (32 : BitVec 32).signExtend 64 = 32#64 := by decide

set_option maxHeartbeats 2000000 in
theorem mulArgs_ok (s : S) (wsp sp0 : Addr) (L : Nat) (rest : List Region) (hL : 48 ≤ L)
    (hwr : s.vg.wr = ⟨wsp, L⟩ :: rest) (hrsp : s.vg.gpr .rsp = wsp) (hw : wsp.toNat + 48 ≤ 2 ^ 64)
    (h5 : s.vg.mem.readW (wa wsp 5) 64 = sp0) :
    ∃ s', execBlock I Rind.X86_64.Power5.mulArgs s = some (s', [.addr (wa wsp 5)]) ∧
      s'.vg.gpr .rcx = sqrx8x.xlo s .xmm2 ∧ s'.vg.gpr .rdx = sqrx8x.xlo s .xmm4 ∧
      s'.vg.gpr .rdi = s.vg.gpr .rsi ∧ s'.vg.gpr .rax = sp0 ∧ s'.vg.gpr .r8 = wa wsp 4 ∧
      s'.vg.mem = s.vg.mem ∧ Frame s s' [.rcx, .rdx, .rdi, .rax, .r8] := by
  have rF : (⟨wsp, L⟩ : Region) ∈ s.vg.wr := by rw [hwr]; exact List.mem_cons_self
  have e4 : wsp + 32#64 = wa wsp 4 := by simp only [wa]; bv_omega
  have e5 : wsp + 40#64 = wa wsp 5 := by simp only [wa]; bv_omega
  apply ex_of_eq
  · rw [execBlock_acc]
    wt_run [Rind.X86_64.Power5.mulArgs, hrsp, signExtend_40', signExtend_32'', e4, e5, h5]
    rfl
  · rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, rfl, ⟨?_, rfl, rfl, rfl, rfl⟩⟩
    all_goals first
      | (intro r hr
         simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
         simp only [gpr_setReg, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2, ↓reduceIte])
      | (simp only [gpr_setReg, reduceCtorEq, ↓reduceIte, sqrx8x.xlo, sqrx8x.extract_lo])

end rind.x86_64.power5
