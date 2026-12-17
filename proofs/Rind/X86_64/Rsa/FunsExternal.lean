module
public import Rind.X86_64.Rsa.AssemblyExternal
@[expose] public section

/-! The functions the x86_64 RSA translation leaves opaque, which it reaches
as the target's translation, `Rind.X86_64.FunsExternal`, and
`Rind.X86_64.Rsa.AssemblyExternal` define them, in the namespace above its
own: hashes, random sources, constant-time compare and wipes, DER decoding,
and the Montgomery and assembly routines. -/

open Aeneas Aeneas.Std Result

namespace rind.x86_64.rsa

/- The encoder's Type instances carry Debug, which encoding never calls. -/
opaque high.asn1.Integer.Insts.CoreFmtDebug.fmt :
  high.asn1.Integer → core.fmt.Formatter →
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

opaque high.asn1.pkix.RSAPublicKey.Insts.CoreFmtDebug.fmt :
  high.asn1.pkix.RSAPublicKey → core.fmt.Formatter →
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

end rind.x86_64.rsa
