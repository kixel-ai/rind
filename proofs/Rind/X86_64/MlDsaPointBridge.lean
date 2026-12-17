module
public import Rind.X86_64.MlDsaPointAsm
public import Rind.X86_64.MlDsaTables
public import Rind.X86_64.MlDsaPointBinding
@[expose] public section

open Aeneas Aeneas.Std VG VG.X86_64 Rind.AssemblyAxiom
open rind.x86_64.mldsa

namespace rind.x86_64.point

/-- The two table prefixes printed by rind-asm are exactly the words read
by the proofs and the tables extracted from s2n-bignum. -/
theorem registered_tables :
    (Rind.X86_64.inlineStatics.any fun t => t.staticPath == "rind_low::low::x86_64::mldsa::POINTWISE_QDATA" &&
      t.words == qwords 1) = true ∧
    (Rind.X86_64.inlineStatics.any fun t => t.staticPath == "rind_low::low::x86_64::mldsa::qdata::QDATA" &&
      t.words == qwords 4) = true ∧
    qwords 1 = MlDsaTables.pointwiseConsts.map (BitVec.ofInt 32) ∧
    qwords 4 = MlDsaTables.pointwiseAccConsts.map (BitVec.ofInt 32) := by
  decide +kernel

end rind.x86_64.point
