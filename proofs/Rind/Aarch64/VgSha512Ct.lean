module
public import Rind.HypothesisWitness
public import Cosim.ProgsAArch64
public import VerifiedGarbage.Proof.Sha512.AArch64.Compress
public import VerifiedGarbage.TCB.AArch64.Target
import all Rind.VgAudit.Proof.Sha512.AArch64.Sha3Backend
import all VerifiedGarbage.Proof.Sha512.AArch64.Sha3Backend
public section

/-!
VG's checked assembly leakage contract. `Rind.VgAudit` binds the program
to vg-print and supplies the constant-time proof from its backend.
The state and blocks are secret. The block count is public.
This result covers the assembly alone.
-/

namespace rind.aarch64

open VG

theorem vg_sha512_compress_sha512_ct :
    ConstantTime AArch64.isa Proof.Sha512.compressAArch64.pre
      Proof.Sha512.compressAArch64.pub Impl.Sha512.AArch64.Sha3.compress :=
  rind.vg.aarch64.vg_sha512_compress_sha512.ct

theorem vg_sha512_compress_sha512_ct.witness : hypotheses_of% vg_sha512_compress_sha512_ct :=
  rind.vg.aarch64.vg_sha512_compress_sha512.paired (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩)
    Proof.Sha512.AArch64.Sha3.backend.verified.2.2

end rind.aarch64
