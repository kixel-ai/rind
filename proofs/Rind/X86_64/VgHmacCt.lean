module
public import Rind.HypothesisWitness
public import Cosim.ProgsX86_64Roots
public import VerifiedGarbage.Spec.Hmac.Generic
public import VerifiedGarbage.TCB.X86_64.Target
import all Rind.VgAudit.Artifacts.HmacSha384.X86_64
import all Rind.VgAudit.Artifacts.HmacSha512.X86_64
import all VerifiedGarbage.Artifacts.HmacSha384.X86_64
import all VerifiedGarbage.Artifacts.HmacSha512.X86_64
public section

/-!
VG's checked assembly leakage contracts. `Rind.VgAudit` binds each program
to vg-print and supplies the constant-time proof from its registration.
The key is secret, but not its length.
These results cover the assembly alone.
-/

namespace rind.x86_64

open VG

theorem vg_hmac_sha384_init_avx512_ct :
    ConstantTime X86_64.isa (Spec.Hmac.sha384I.initAnyKeyContract X86_64.abi 3136).pre
      (Spec.Hmac.sha384I.initAnyKeyContract X86_64.abi 3136).pub
      (Cosim.ProgsX86_64.hmacInit "sha384" 48 Spec.Sha512.H0_384) :=
  rind.vg.x86_64.vg_hmac_sha384_init_avx512.ct

theorem vg_hmac_sha384_init_avx512_ct.witness : hypotheses_of% vg_hmac_sha384_init_avx512_ct :=
  rind.vg.paired rind.vg.x86_64.vg_hmac_sha384_init_avx512.artifact
    (fun _ => ⟨⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

theorem vg_hmac_sha512_init_avx512_ct :
    ConstantTime X86_64.isa (Spec.Hmac.sha512I.initAnyKeyContract X86_64.abi 3136).pre
      (Spec.Hmac.sha512I.initAnyKeyContract X86_64.abi 3136).pub
      (Cosim.ProgsX86_64.hmacInit "sha512" 64 Spec.Sha512.H0_512) :=
  rind.vg.x86_64.vg_hmac_sha512_init_avx512.ct

theorem vg_hmac_sha512_init_avx512_ct.witness : hypotheses_of% vg_hmac_sha512_init_avx512_ct :=
  rind.vg.paired rind.vg.x86_64.vg_hmac_sha512_init_avx512.artifact
    (fun _ => ⟨⟨rfl, rfl⟩, fun _ _ => rfl, fun _ _ _ _ => rfl⟩)

end rind.x86_64
