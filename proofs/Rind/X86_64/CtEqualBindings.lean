module
public import Rind.X86_64.Funs
public import Rind.Slice
import Rind.Ed25519
import Rind.X86_64.Abi.Compare
import Rind.X86_64.Kraken.Calls
import Rind.X86_64.Kraken.Compare
@[expose] public section
open Aeneas Aeneas.Std rind.spec

/-! The calling rule binds `ct_compare_16` to rind's Lean proof of its inline
assembly over Kraken. -/

namespace rind.x86_64

/-- The kernel checks that the release's code is the text `Compare.fixed` proves. -/
private theorem compare.ct_compare_16_binds :
    Rind.X86_64.Ground.binds {} Rind.X86_64.Compare.fixed kraken.Compare.code [] = true := by decide +kernel

/-- The result is zero exactly when the two blocks' halves agree. -/
@[step]
theorem ct_compare_16_spec (a b : Std.Array U8 16#usize) :
    low.x86_64.cpu.ct_compare_16 a b ⦃ r => (r.val = 0 ↔ a.val = b.val) ⦄ := by
  refine kraken.Block.sound (sysv_x86_64_call.compare (.compare16 a b)) Rind.X86_64.Ground.ct_compare_16 rfl rfl
    (show kraken.Compare.code.all (kraken.allowed ·.directive) = true by decide +kernel) compare.ct_compare_16_binds (fun _ _ => ⟨⟩) fun s t regs p => ?_
  simp only [compare16Call, List.forall_mem_cons] at regs
  obtain ⟨a₀, a₁, b₀, b₁, -⟩ := regs
  have rest := p.frame.others
  simp only [asm.others, Prod.mk.injEq] at rest
  obtain ⟨y, z, yh, zh, -⟩ := rest
  refine ⟨⟨fun r keep => p.frame.gpr r ?_, ?_, fun r => by rw [yh, zh]⟩, fun r out => ?_⟩
  · cases r <;> first | decide | exact absurd (.head _) keep | exact absurd (.tail _ (.head _)) keep
  · funext r
    simp only [VG.X86_64.State.zmm, VG.X86_64.State.ymm, p.frame.xmm, y, z]
  · rw [show r.val = 0 ↔ _ from out.trans (compare.nat_zero _).symm]
    refine p.equal.trans ?_
    rw [← BitVec.toNat_eq, ← BitVec.toNat_eq, show s.vg.gpr .rax = _ from a₀, show s.vg.gpr .rcx = _ from a₁,
      show s.vg.gpr .rdx = _ from b₀, show s.vg.gpr .r8 = _ from b₁, abi.halves]

end rind.x86_64
