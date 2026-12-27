module
public import Rind.X86_64.Funs
public import Rind.Slice
import Rind.Ed25519
import Rind.CallDescProof
import Rind.X86_64.Abi.Compare
import Rind.X86_64.CompareAsm
@[expose] public section
open Aeneas Aeneas.Std rind.spec

/-! The calling rule binds `ct_compare_16` to rind's Lean proof of its inline
assembly. -/

namespace rind.x86_64

/-- The result is zero exactly when the two blocks' halves agree. -/
@[step]
theorem ct_compare_16_spec (a b : Std.Array U8 16#usize) :
    low.x86_64.cpu.ct_compare_16 a b ⦃ r => (r.val = 0 ↔ a.val = b.val) ⦄ := by
  refine sysv_x86_64_call.compare (.compare16 a b) _ fun s e => ?_
  obtain ⟨⟨regs, -, -⟩, -⟩ := e
  simp only [List.forall_mem_cons, abi.Arg.At] at regs
  obtain ⟨a₀, a₁, b₀, b₁, -⟩ := regs
  obtain ⟨t, u, run, p⟩ := compare.ct_compare_16_correct.1 s ⟨⟩
  have rest := p.frame.others
  simp only [asm.others, Prod.mk.injEq] at rest
  obtain ⟨y, z, yh, zh, mx, -⟩ := rest
  refine ⟨t, u, run, ⟨p.frame.gpr, fun _ => by rw [p.frame.xmm, y, z], fun _ => by rw [yh, zh], fun _ => p.frame.k, mx,
    fun x _ => congrFun p.frame.mem x⟩, fun r out => ?_⟩
  rw [show r.val = 0 ↔ _ from out.trans (compare.nat_zero _).symm, p.equal, ← BitVec.toNat_eq, ← BitVec.toNat_eq,
    a₀, a₁, b₀, b₁, abi.halves]

end rind.x86_64
