module
public import Rind.X86_64.RsazMulTail
public import Rind.X86_64.RsazMulHead
@[expose] public section
open VG VG.X86_64 rind.x86_64.asm rind.x86_64.rsaz

set_option linter.unusedSimpArgs false

namespace rind.x86_64.rsaz_mul

/-- `vzeroupper`'s result, folded. -/
def upper0 (g : VG.X86_64.State) : VG.X86_64.State := { g with ymmHi := fun _ => 0, zmmHi := fun _ => 0 }

theorem vzeroupper_eq (g : VG.X86_64.State) : VOp.exec .vzeroupper g = upper0 g := rfl

section
variable (g : VG.X86_64.State)
@[simp] theorem gpr_upper0 : (upper0 g).gpr = g.gpr := rfl
@[simp] theorem mem_upper0 : (upper0 g).mem = g.mem := rfl
@[simp] theorem rd_upper0 : (upper0 g).rd = g.rd := rfl
@[simp] theorem wr_upper0 : (upper0 g).wr = g.wr := rfl
@[simp] theorem unknowns_upper0 : (upper0 g).unknowns = g.unknowns := rfl
end

set_option hygiene false in
macro "epi_disch" : tactic => `(tactic| ((try simp only [rd_upper0, wr_upper0, rd_setReg, wr_setReg, hwr]) <;>
  first
  | (refine inR (List.mem_append_right _ List.mem_cons_self) ?_; simp only; bv_omega)
  | bv_omega))

/-- The epilogue's trace: its restores. -/
def epiTrace (sp0 : Addr) : List Leak :=
  [.addr (sp0 + 18446744073709551568#64), .addr (sp0 + 18446744073709551576#64),
   .addr (sp0 + 18446744073709551584#64), .addr (sp0 + 18446744073709551592#64),
   .addr (sp0 + 18446744073709551600#64), .addr (sp0 + 18446744073709551608#64)]

set_option maxHeartbeats 4000000 in
/-- The epilogue: the callee-saved registers restored from below `sp0`, which `rbp` holds, and the stack back up
to it, losing what lies below. -/
theorem epi_ok (s : S) (F sp0 : Addr) (nF : Nat) (rest : List Region)
    (hrsp : s.vg.gpr .rsp = F) (hrbp : s.vg.gpr .rbp = sp0) (hwr : s.vg.wr = ⟨F, nF⟩ :: rest)
    (hF : F.toNat + 48 ≤ sp0.toNat) (hn : sp0.toNat - F.toNat ≤ nF) :
    ∃ s', execBlock I tailE s = some (s', epiTrace sp0) ∧
      s'.vg.gpr .rsp = sp0 ∧ s'.vg.gpr .rax = sp0 ∧
      s'.vg.gpr .r15 = s.vg.mem.readW (sp0 + 18446744073709551568#64) 64 ∧
      s'.vg.gpr .r14 = s.vg.mem.readW (sp0 + 18446744073709551576#64) 64 ∧
      s'.vg.gpr .r13 = s.vg.mem.readW (sp0 + 18446744073709551584#64) 64 ∧
      s'.vg.gpr .r12 = s.vg.mem.readW (sp0 + 18446744073709551592#64) 64 ∧
      s'.vg.gpr .rbp = s.vg.mem.readW (sp0 + 18446744073709551600#64) 64 ∧
      s'.vg.gpr .rbx = s.vg.mem.readW (sp0 + 18446744073709551608#64) 64 ∧
      (∀ g, g ∉ [.rax, .rsp, .rbx, .rbp, .r12, .r13, .r14, .r15] → s'.vg.gpr g = s.vg.gpr g) ∧
      s'.vg.wr = ⟨sp0, nF - (sp0.toNat - F.toNat)⟩ :: rest ∧
      s'.vg.mem = lose s.vg.mem F (sp0.toNat - F.toNat) s.vg.unknowns ∧ s'.vg.rd = s.vg.rd ∧ s'.lo = s.lo := by
  apply ex_of_eq
  · rw [execBlock_acc]
    simp (config := { maxSteps := 4000000 }) (disch := epi_disch) only [tailE,
      Rind.X86_64.RsazMul.tail, List.drop, hrsp, hrbp, execAcc_cons, execAcc_nil, load64_of, Rind.X86_64.exec,
      Rind.X86_64.addrs, VG.X86_64.addrs, srcAddrs, VG.X86_64.exec, readSrc, Option.map_some, Option.bind_some,
      State.ea, Rind.X86_64.RsazMul.m, Rind.X86_64.RsazMul.vop, VOp.exec, vzeroupper_eq, ofInt_lit, Int.reduceNeg,
      Int.reduceMod, Int.reduceToNat, Int.reducePow, ofNat_zero, add_zero', gpr_setReg, mem_setReg, rd_setReg,
      wr_setReg, gpr_upper0, mem_upper0, rd_upper0, wr_upper0, reduceCtorEq, ↓reduceIte, List.map_nil,
      List.map_cons, List.append_nil, List.nil_append, List.cons_append]
    rw [moveSp_up _ _ nF rest (by simp [hwr, hrsp]) (by simp [hrsp]; omega) (by simp [hrsp]; omega)]
    rfl
  · rfl
  · simp only [gpr_setStack, mem_setStack, rd_setStack, wr_setStack, gpr_setReg, mem_setReg, rd_setReg, wr_setReg,
      reduceCtorEq, ↓reduceIte, hrsp]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try trivial
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hg
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hg
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte]

end rind.x86_64.rsaz_mul
