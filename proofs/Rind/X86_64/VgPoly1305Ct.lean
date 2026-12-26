module
public import Rind.HypothesisWitness
public import Cosim.ProgsX86_64Roots
public import Rind.VgLeakage
public import VerifiedGarbage.TCB.X86_64.Target
import all Rind.VgAudit.Artifacts.Poly1305.X86_64
public section
namespace rind.x86_64
open VG rind.leakage

theorem vg_poly1305_update_avx2_ct :
    ConstantTime X86_64.isa (poly1305UpdateContract X86_64.abi 160).pre
      (poly1305UpdateContract X86_64.abi 160).pub
      (Impl.Poly1305.X86_64.Fn.update .avx []
        (Impl.Poly1305.X86_64.Blocks.name .avx2) (Impl.Poly1305.X86_64.Blocks.code .avx2)) :=
  rind.vg.x86_64.vg_poly1305_update_avx2.ct

theorem vg_poly1305_update_avx2_ct.witness : hypotheses_of% vg_poly1305_update_avx2_ct :=
  rind.vg.paired rind.vg.x86_64.vg_poly1305_update_avx2.artifact
    (fun _ => ⟨⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_poly1305_update_ifma_ct :
    ConstantTime X86_64.isa (poly1305UpdateContract X86_64.abi 160).pre
      (poly1305UpdateContract X86_64.abi 160).pub
      (Impl.Poly1305.X86_64.Fn.update .avx []
        (Impl.Poly1305.X86_64.Blocks.name .ifma) (Impl.Poly1305.X86_64.Blocks.code .ifma)) :=
  rind.vg.x86_64.vg_poly1305_update_ifma.ct

theorem vg_poly1305_update_ifma_ct.witness : hypotheses_of% vg_poly1305_update_ifma_ct :=
  rind.vg.paired rind.vg.x86_64.vg_poly1305_update_ifma.artifact
    (fun _ => ⟨⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

end rind.x86_64
