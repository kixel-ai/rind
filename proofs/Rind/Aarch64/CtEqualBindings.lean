module
public import Rind.Aarch64.Funs
public import Rind.Slice
import Rind.Ed25519
import Rind.CallDescProof
import Rind.Aarch64.Abi.Compare
import Rind.Aarch64.CompareSail
@[expose] public section
open Aeneas Aeneas.Std rind.spec

namespace rind.aarch64

/-- The result is zero exactly when the two blocks' halves agree. -/
@[step]
theorem ct_compare_16_spec (a b : Std.Array U8 16#usize) :
    low.aarch64.cpu.ct_compare_16 a b ⦃ r => (r.val = 0 ↔ a.val = b.val) ⦄ := by
  refine aapcs64_call.compare (.compare16 a b) _ fun s ⟨⟨⟨regs, _, _⟩, _, _, _, _⟩, _, _⟩ => ?_
  simp only [List.forall_mem_cons, abi.Arg.At] at regs
  obtain ⟨a₀, a₁, b₀, b₁, -⟩ := regs
  obtain ⟨t, u, run, frame, equal⟩ := compare.ct_compare_16_sail.1 s ⟨⟩
  refine ⟨t, u, run, ⟨frame.gpr, fun r _ => frame.v r (by simp), fun r _ => by rw [frame.v r (by simp)],
    Prod.ext frame.sp (Prod.ext frame.x29 (congrArg (·.2.2.2.2.2.1) frame.others)),
    fun x _ => congrFun frame.mem x⟩, fun r out => ?_⟩
  rw [show r.val = 0 ↔ _ from out.trans (compare.nat_zero _).symm, equal, ← BitVec.toNat_eq, ← BitVec.toNat_eq,
    a₀, a₁, b₀, b₁, abi.halves]

end rind.aarch64
