module
public import Cosim.ProgsX86_64
public import VerifiedGarbage.Spec.MlKem.Contract
public import VerifiedGarbage.Spec.MlKem.EncapsH
public import VerifiedGarbage.TCB.Registration
public import VerifiedGarbage.TCB.X86_64.Target
import all Rind.VgAudit.Artifacts.MlKem.X86_64
import all VerifiedGarbage.Artifacts.MlKem.X86_64
public section

/-!
VG's checked scrubbing of ML-KEM-768's assembly. `Rind.VgAudit` binds each
program to vg-print, and each theorem here projects the `VerifiedScrubbed`
proof of its registration, for the 32-bit status the routine returns.

- `verified` gives the contract, under which each byte of `scratch` is zero
  or unchanged on return.
- `noResidue` covers what the caller cannot reach: two runs that agree on
  public data and on everything outside the buffers end agreeing on every
  register but the result, the flags, MXCSR and the stack below the stack
  pointer. No secret is left there (`VG.X86_64.NoResidue`, whose
  documentation names the state VG's model lacks, such as the opmask `k1`).

The public data may include the matrix seed `ρ` in the encapsulation key.
These results cover the assembly alone.
-/

namespace rind.x86_64

open VG VG.Spec.MlKem

theorem vg_mlkem768_keygen_avx512_scrubbed :
    VerifiedScrubbed X86_64.target Cosim.ProgsX86_64.keygenAvx512 (keyGenContract X86_64.abi 56) 32 :=
  rind.vg.x86_64.vg_mlkem768_keygen_avx512.artifact.verified

theorem vg_mlkem768_encaps_h_avx512_scrubbed :
    VerifiedScrubbed X86_64.target Cosim.ProgsX86_64.encapsHAvx512 (encapsHContract X86_64.abi 56) 32 :=
  rind.vg.x86_64.vg_mlkem768_encaps_h_avx512.artifact.verified

theorem vg_mlkem768_encaps_avx512_scrubbed :
    VerifiedScrubbed X86_64.target Cosim.ProgsX86_64.encapsAvx512 (encapsContract X86_64.abi 56) 32 :=
  rind.vg.x86_64.vg_mlkem768_encaps_avx512.artifact.verified

theorem vg_mlkem768_decaps_avx512_scrubbed :
    VerifiedScrubbed X86_64.target Cosim.ProgsX86_64.decapsAvx512 (decapsContract X86_64.abi 56) 32 :=
  rind.vg.x86_64.vg_mlkem768_decaps_avx512.artifact.verified

theorem vg_mlkem768_encaps_h_avx2_scrubbed :
    VerifiedScrubbed X86_64.target Cosim.ProgsX86_64.encapsHAvx2 (encapsHContract X86_64.abi 56) 32 :=
  rind.vg.x86_64.vg_mlkem768_encaps_h_avx2.artifact.verified

theorem vg_mlkem768_encaps_avx2_scrubbed :
    VerifiedScrubbed X86_64.target Cosim.ProgsX86_64.encapsAvx2 (encapsContract X86_64.abi 56) 32 :=
  rind.vg.x86_64.vg_mlkem768_encaps_avx2.artifact.verified

theorem vg_mlkem768_encaps_h_avx_scrubbed :
    VerifiedScrubbed X86_64.target Cosim.ProgsX86_64.encapsHAvx (encapsHContract X86_64.abi 56) 32 :=
  rind.vg.x86_64.vg_mlkem768_encaps_h_avx.artifact.verified

theorem vg_mlkem768_encaps_avx_scrubbed :
    VerifiedScrubbed X86_64.target Cosim.ProgsX86_64.encapsAvx (encapsContract X86_64.abi 56) 32 :=
  rind.vg.x86_64.vg_mlkem768_encaps_avx.artifact.verified

theorem vg_mlkem768_encaps_h_scrubbed :
    VerifiedScrubbed X86_64.target Cosim.ProgsX86_64.encapsHBase (encapsHContract X86_64.abi 56) 32 :=
  rind.vg.x86_64.vg_mlkem768_encaps_h.artifact.verified

theorem vg_mlkem768_encaps_scrubbed :
    VerifiedScrubbed X86_64.target Cosim.ProgsX86_64.encapsBase (encapsContract X86_64.abi 56) 32 :=
  rind.vg.x86_64.vg_mlkem768_encaps.artifact.verified

end rind.x86_64
