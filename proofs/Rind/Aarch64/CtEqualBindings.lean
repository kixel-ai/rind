module
public import Rind.Aarch64.Funs
public import Rind.Slice
import Rind.Ed25519
import Rind.CallDescProof
import Rind.Aarch64.Aapcs64Proof
import Rind.Aarch64.Abi
import Rind.Aarch64.CompareSail
import Rind.Aarch64.Generated.CompareBytes
@[expose] public section
open Aeneas Aeneas.Std rind.spec

namespace rind.aarch64

/-- The result is zero exactly when the two blocks' halves agree. -/
@[step]
theorem ct_compare_16_spec (a b : Std.Array U8 16#usize) :
    low.aarch64.cpu.ct_compare_16 a b ⦃ r => (r.val = 0 ↔ a.val = b.val) ⦄ := by
  refine ((aapcs64_call.compare (.compare16 a b)).sailBlockUsize (prog := Rind.AArch64.Compare.fixed)) _ fun s ⟨⟨⟨regs, _, _⟩, _, _, _, _⟩, _, _⟩ => ?_
  have a₀ : s.vg.gpr .x0 = _ := regs _ (.head _)
  have a₁ : s.vg.gpr .x1 = _ := regs _ (.tail _ (.head _))
  have b₀ : s.vg.gpr .x2 = _ := regs _ (.tail _ (.tail _ (.head _)))
  have b₁ : s.vg.gpr .x3 = _ := regs _ (.tail _ (.tail _ (.tail _ (.head _))))
  obtain ⟨t, u, run, frame, equal⟩ := compare.ct_compare_16_sail.1 s ⟨⟩
  refine ⟨t, u, run, ⟨frame.gpr, fun r _ => frame.v r (by simp), fun r _ => by rw [frame.v r (by simp)],
    Prod.ext frame.sp (Prod.ext frame.x29 (congrArg (·.2.2.2.2.2.1) frame.others)),
    fun x _ => congrFun frame.mem x⟩, fun r (out : r.val = 0 ↔ u.vg.gpr .x0 = 0) => ?_⟩
  rw [show r.val = 0 ↔ _ from out.trans (compare.nat_zero _).symm, equal, ← BitVec.toNat_eq, ← BitVec.toNat_eq,
    a₀, a₁, b₀, b₁, abi.halves]

/-- Bit-vector equality of the two prefixes is equality of the Rust bytes. -/
@[step]
theorem ct_compare_bytes_spec (a b : Slice U8) :
    low.aarch64.cpu.ct_compare_bytes a b ⦃ r =>
      (r.val = 0 ↔ a.val.take (min a.length b.length) = b.val.take (min a.length b.length)) ⦄ := by
  apply WP.spec_mono (ct_compare_bytes_spec_generated a b)
  intro r hr
  rw [hr]
  exact (show Function.Injective (List.map (fun x : U8 => x.bv)) from
    List.map_injective_iff.mpr fun x y h => (UScalar.eq_equiv_bv_eq x y).mpr h).eq_iff

end rind.aarch64
