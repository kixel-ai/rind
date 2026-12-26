module
public import Rind.X86_64.Funs
public import Rind.X86_64.Nist.Types
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
What the x86_64 NIST curve and ECDSA translation, `Rind.X86_64.Nist.Funs`,
leaves opaque beyond what the target's translation and
`Rind.X86_64.FunsExternal` define: DER's `Debug` output, which `asn1::Type`
requires and no proof reads. `admin/prove` writes the other targets' copies by
renaming this one.
-/

namespace rind.x86_64.nist

opaque high.asn1.Integer.Insts.CoreFmtDebug.fmt :
  high.asn1.Integer → core.fmt.Formatter →
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

opaque high.asn1.pkix.EcdsaSigValue.Insts.CoreFmtDebug.fmt :
  high.asn1.pkix.EcdsaSigValue → core.fmt.Formatter →
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

end rind.x86_64.nist
