module

public import VerifiedGarbage.Impl.Sha3.X86_64.Zmm
import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Impl.Sha3.X86_64.Zmm
meta import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.X86_64.Lit
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-!
# Keccak-f[1600] on x86-64 with AVX-512, as a literal

The permutation's code (`Impl/Sha3/X86_64/Zmm.lean`), built by functions of
its rounds, as a literal (`materialize_code`, `Proof/Framework/Lit.lean`),
so that the kernel builds it once for every check that evaluates it.
-/

@[expose] public section

namespace VG

materialize_code Impl.Sha3.X86_64.Zmm.permute

end VG
