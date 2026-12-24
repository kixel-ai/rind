module
public import Rind.HypothesisWitness
public import Cosim.ProgsX86_64Roots
public import Rind.VgLeakage
public import VerifiedGarbage.TCB.X86_64.Target
import all Rind.VgAudit.Proof.Aes.X86_64.AesNi.ExpandKey
public section
namespace rind.x86_64
open VG rind.leakage

/-- The key schedule's timing depends on its pointers and the key's length, not the key. -/
theorem vg_aes_expand_key_scratch_aesni_ct :
    ConstantTime X86_64.isa (aesExpandKeyContract X86_64.abi).pre (aesExpandKeyContract X86_64.abi).pub
      Impl.Aes.X86_64.AesNi.expandKey :=
  rind.vg.x86_64.vg_aes_expand_key_scratch_aesni.ct

theorem vg_aes_expand_key_scratch_aesni_ct.witness : hypotheses_of% vg_aes_expand_key_scratch_aesni_ct :=
  rind.vg.x86_64.vg_aes_expand_key_scratch_aesni.paired (fun _ => ⟨⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)
    VG.Proof.Aes.X86_64.AesNi.Key.expandKey3_verified.2.2

end rind.x86_64
