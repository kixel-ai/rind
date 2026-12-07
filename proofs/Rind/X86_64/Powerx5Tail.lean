module
public import Rind.X86_64.Powerx5Head
public import Rind.X86_64.Sqrx8xMontTail
public import Rind.X86_64.Sqrx8xMontFinal
@[expose] public section

/-! # bn_powerx5's blocks around its calls, run

`setup`, which stores `n0` and the stack pointer in the frame, zeroes the two scratch words after the square's
product, and keeps `rp`, `np`, `-8k`, and the table in XMM registers; the calls and their returns, as
`Sqrx8xMontTail`'s, keeping the statics' addresses too; `mulArgs`, which passes the multiplication its
arguments; and the epilogue, `bn_sqrx8x_mont`'s after a load of the old stack pointer. The frame is at `wsp`, as
`bn_sqrx8x_mont`'s. -/

open VG VG.X86_64 rind.x86_64.asm rind.x86_64.mul4x rind.x86_64.mulx4x rind.x86_64.sqrx8xmont

set_option linter.unusedSimpArgs false

namespace rind.x86_64.powerx5

/-! ## The setup -/

set_option maxHeartbeats 4000000 in
theorem setup_ok (s : S) (k : Nat) (wsp np rp tp sp0 n0' : Addr) (L : Nat) (rest : List Region)
    (hk : k < 2 ^ 29) (hL : 8 * (2 * k + 8) ≤ L)
    (hwr : s.vg.wr = ⟨wsp, L⟩ :: rest)
    (hrsp : s.vg.gpr .rsp = wsp) (hr9 : s.vg.gpr .r9 = 0 - BitVec.ofNat 64 (8 * k)) (hr8 : s.vg.gpr .r8 = n0')
    (hrax : s.vg.gpr .rax = sp0) (hrcx : s.vg.gpr .rcx = np) (hrdi : s.vg.gpr .rdi = rp)
    (hrdx : s.vg.gpr .rdx = tp) :
    ∃ s', execBlock I Rind.X86_64.Powerx5.setup s = some (s', setupTrace wsp k) ∧
      s'.vg.mem = ((s.vg.mem.writeW (wa wsp 4) n0').writeW (wa wsp 5) sp0).writeW (wa wsp (2 * k + 6))
        (0 : BitVec 128) ∧
      s'.vg.gpr .r9 = BitVec.ofNat 64 (8 * k) ∧ s'.vg.gpr .r10 = 0 - BitVec.ofNat 64 (8 * k) ∧
      s'.vg.xmm .xmm0 = 0 ∧ sqrx8x.xlo s' .xmm1 = rp ∧ sqrx8x.xlo s' .xmm2 = np ∧
      sqrx8x.xlo s' .xmm3 = 0 - BitVec.ofNat 64 (8 * k) ∧ sqrx8x.xlo s' .xmm4 = tp ∧
      s'.vg.wr = s.vg.wr ∧ s'.lo = s.lo ∧ others s'.vg = others s.vg ∧
      (∀ r, r ∉ [Reg.r9, .r10] → s'.vg.gpr r = s.vg.gpr r) := by
  have rF : (⟨wsp, L⟩ : Region) ∈ s.vg.wr := by rw [hwr]; exact List.mem_cons_self
  apply ex_of_eq
  · rw [execBlock_acc]
    wt_run [Rind.X86_64.Powerx5.setup, hrsp, hr9, hr8, hrax, hrcx, hrdi, hrdx, zero_sub_zero_sub, signExtend_32',
      signExtend_40, signExtend_48, wa2k, pxor_self]
    rfl
  · rfl
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, fun r hr => ?_⟩
    all_goals try (simp only [xmm_setXmm', xmm_setMem, reduceCtorEq, ↓reduceIte, sqrx8x.xlo, setWidth_zero_append]; done)
    all_goals try (simp only [gpr_setReg, gpr_arithFlags, gpr_setMem, gpr_setXmm, reduceCtorEq, ↓reduceIte]; done)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp only [gpr_setReg, gpr_arithFlags, gpr_setMem, gpr_setXmm, hr.1, hr.2, ↓reduceIte]

/-! ## Calls and returns, keeping the statics' addresses -/

theorem call_ok' (s : S) (wsp : Addr) (L : Nat) (rest : List Region) (hrsp : s.vg.gpr .rsp = wsp)
    (hwr : s.vg.wr = ⟨wsp, L⟩ :: rest) (hlo : s.lo.toNat + 8 ≤ wsp.toNat) :
    ∃ s₁, Rind.X86_64.call s = some s₁ ∧ s₁.vg.gpr .rsp = wsp - 8 ∧
      s₁.vg.wr = ⟨wsp - 8, L + 8⟩ :: rest ∧ s₁.vg.mem = s.vg.mem.writeW (wsp - 8) (s.vg.unknowns 0) ∧
      (∀ r, r ≠ .rsp → s₁.vg.gpr r = s.vg.gpr r) ∧ s₁.vg.xmm = s.vg.xmm ∧ s₁.vg.rd = s.vg.rd ∧
      s₁.vg.mxcsr = s.vg.mxcsr ∧ s₁.vg.syms = s.vg.syms ∧ s₁.lo = s.lo := by
  have h8 : (wsp - 8).toNat = wsp.toNat - 8 := by
    rw [BitVec.toNat_sub]; simp only [show (8 : BitVec 64).toNat = 8 from rfl]; omega
  have hm := moveSp_down s (wsp - 8) (by rw [hwr, hrsp]; rfl) (by rw [hwr]; exact List.cons_ne_nil _ _)
    (by omega) (by rw [hrsp]; omega)
  simp only [Rind.X86_64.call, hrsp, hm, Option.bind_some, hwr, List.headD_cons, List.tail_cons]
  rw [store64_of _ (by
    simp only [gpr_setReg, gpr_setWr, wr_setWr, ↓reduceIte, h8]
    refine inR List.mem_cons_self ?_; simp only; bv_omega)]
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [gpr_setMem, gpr_setWr, gpr_setReg, ↓reduceIte]
  · simp only [wr_setMem, wr_setWr, List.cons.injEq, Region.mk.injEq, true_and, and_true]; omega
  · simp only [mem_setMem, gpr_setWr, gpr_setReg, ↓reduceIte, mem_setWr, mem_setReg]
  · intro r hr; simp only [gpr_setMem, gpr_setWr, gpr_setReg, hr, ↓reduceIte]

theorem ret_ok' (s₁ s₂ : S) (fp : Addr) (L : Nat) (rest : List Region) (h1 : s₁.vg.gpr .rsp = fp)
    (h2 : s₂.vg.gpr .rsp = fp) (hm : s₂.vg.mem.readW fp 64 = s₁.vg.mem.readW fp 64)
    (hwr : s₂.vg.wr = ⟨fp, L⟩ :: rest) (hL : 8 ≤ L) (hfp : fp.toNat + 8 < 2 ^ 64) :
    ∃ s', Rind.X86_64.ret s₁ s₂ = some s' ∧ s'.vg.gpr .rsp = fp + 8 ∧
      s'.vg.wr = ⟨fp + 8, L - 8⟩ :: rest ∧ s'.vg.mem = lose s₂.vg.mem fp 8 s₂.vg.unknowns ∧
      (∀ r, r ≠ .rsp → s'.vg.gpr r = s₂.vg.gpr r) ∧ s'.vg.xmm = s₂.vg.xmm ∧ s'.vg.rd = s₂.vg.rd ∧
      s'.vg.mxcsr = s₂.vg.mxcsr ∧ s'.vg.syms = s₂.vg.syms ∧ s'.lo = s₂.lo := by
  have h8 : (fp + 8).toNat = fp.toNat + 8 := by
    rw [BitVec.toNat_add]; simp only [show (8 : BitVec 64).toNat = 8 from rfl]; omega
  have hu := moveSp_up s₂ (fp + 8) L rest (by rw [hwr, h2]) (by rw [h2]; omega) (by rw [h2]; omega)
  rw [h2, h8, show fp.toNat + 8 - fp.toNat = 8 by omega] at hu
  simp only [Rind.X86_64.ret, h1, h2, hm, and_self, ↓reduceIte, hu]
  refine ⟨_, rfl, ?_, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [gpr_setReg, ↓reduceIte]
  · intro r hr; simp only [gpr_setReg, hr, ↓reduceIte]

/-! ## The multiplication's arguments -/

theorem signExtend_40' : (40 : BitVec 32).signExtend 64 = 40#64 := by decide

set_option maxHeartbeats 2000000 in
theorem mulArgs_ok (s : S) (wsp sp0 : Addr) (L : Nat) (rest : List Region) (hL : 48 ≤ L)
    (hwr : s.vg.wr = ⟨wsp, L⟩ :: rest) (hrsp : s.vg.gpr .rsp = wsp) (hw : wsp.toNat + 48 ≤ 2 ^ 64)
    (h5 : s.vg.mem.readW (wa wsp 5) 64 = sp0) :
    ∃ s', execBlock I Rind.X86_64.Powerx5.mulArgs s = some (s', [.addr (wa wsp 5)]) ∧
      s'.vg.gpr .r9 = s.vg.gpr .r10 ∧ s'.vg.gpr .rdi = s.vg.gpr .rsi ∧
      s'.vg.gpr .rcx = sqrx8x.xlo s .xmm2 ∧ s'.vg.gpr .rdx = sqrx8x.xlo s .xmm4 ∧ s'.vg.gpr .rax = sp0 ∧
      s'.vg.mem = s.vg.mem ∧ Frame s s' [.r9, .rdi, .rcx, .rdx, .rax] := by
  have rF : (⟨wsp, L⟩ : Region) ∈ s.vg.wr := by rw [hwr]; exact List.mem_cons_self
  have e5 : wsp + 40#64 = wa wsp 5 := by simp only [wa]; bv_omega
  apply ex_of_eq
  · rw [execBlock_acc]
    wt_run [Rind.X86_64.Powerx5.mulArgs, hrsp, signExtend_40', e5, h5]
    rfl
  · rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, rfl, ⟨?_, rfl, rfl, rfl, rfl⟩⟩
    all_goals first
      | (intro r hr
         simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
         simp only [gpr_setReg, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2, ↓reduceIte])
      | (simp only [gpr_setReg, reduceCtorEq, ↓reduceIte, sqrx8x.xlo, sqrx8x.extract_lo])

/-! ## The epilogue -/

theorem epilogue_split :
    Rind.X86_64.Powerx5.epilogue = [.vg (.mov .rsi (.mem (Rind.X86_64.Mul4x.m .rsp 40)))] ++
      Rind.X86_64.Sqrx8xMont.epilogue := rfl

set_option maxHeartbeats 2000000 in
theorem loadSp_ok (s : S) (wsp sp0 : Addr) (L : Nat) (rest : List Region) (hL : 48 ≤ L)
    (hwr : s.vg.wr = ⟨wsp, L⟩ :: rest) (hrsp : s.vg.gpr .rsp = wsp) (hw : wsp.toNat + 48 ≤ 2 ^ 64)
    (h5 : s.vg.mem.readW (wa wsp 5) 64 = sp0) :
    ∃ s', execBlock I [.vg (.mov .rsi (.mem (Rind.X86_64.Mul4x.m .rsp 40)))] s = some (s', [.addr (wa wsp 5)]) ∧
      s'.vg.gpr .rsi = sp0 ∧ s'.vg.mem = s.vg.mem ∧ Frame s s' [.rsi] := by
  have rF : (⟨wsp, L⟩ : Region) ∈ s.vg.wr := by rw [hwr]; exact List.mem_cons_self
  have e5 : wsp + 40#64 = wa wsp 5 := by simp only [wa]; bv_omega
  apply ex_of_eq
  · rw [execBlock_acc]
    wt_run [hrsp, signExtend_40', e5, h5]
    rfl
  · rfl
  · refine ⟨by simp only [gpr_setReg, ↓reduceIte], rfl, ⟨fun r hr => ?_, rfl, rfl, rfl, rfl⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    simp only [gpr_setReg, hr, ↓reduceIte]

end rind.x86_64.powerx5
