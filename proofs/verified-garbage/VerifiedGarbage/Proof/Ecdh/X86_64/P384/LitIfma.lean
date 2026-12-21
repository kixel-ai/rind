module

public import VerifiedGarbage.Proof.Weierstrass.X86_64.P384Literals
public import VerifiedGarbage.Impl.Ecdh.P384.X86_64.Ifma
import VerifiedGarbage.Proof.Framework.Lit
import VerifiedGarbage.Proof.Framework.Mem
import VerifiedGarbage.Proof.Framework.RegionsSub
import VerifiedGarbage.Proof.Framework.Taint
public import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Weierstrass.X86_64.P384Literals
meta import VerifiedGarbage.Impl.Ecdh.P384.X86_64.Ifma
meta import VerifiedGarbage.Proof.Framework.Lit
meta import VerifiedGarbage.Proof.Framework.Mem
meta import VerifiedGarbage.Proof.Framework.RegionsSub
meta import VerifiedGarbage.Proof.Framework.Taint
meta import VerifiedGarbage.Proof.Framework.X86_64.TaintErase
meta import VerifiedGarbage.Proof.Framework.LitShare
meta import VerifiedGarbage.Proof.Framework.X86_64.Lit

/-!
# ECDH over P-384 on x86-64 with AVX512_IFMA, and with AVX2: the code as a literal

As `Lit.lean`, for the code whose window method's loop is in vectors, and, as
`LitErase.lean`, without its displacements.
-/

@[expose] public section

namespace VG

materialize_code Impl.Ecdh.X86_64.exchangeP384Ifma
materialize_code Impl.Ecdh.X86_64.exchangeP384Avx2

end VG

namespace VG.Proof.Ecdh.X86_64.P384

/-- The code without its displacements. -/
def exchangeErasedIfma : Prog VG.X86_64.isa := VG.X86_64.Code.erase Impl.Ecdh.X86_64.exchangeP384Ifma

materialize_shared exchangeErasedIfma

def exchangeErasedAvx2 : Prog VG.X86_64.isa := VG.X86_64.Code.erase Impl.Ecdh.X86_64.exchangeP384Avx2

materialize_shared exchangeErasedAvx2

end VG.Proof.Ecdh.X86_64.P384
