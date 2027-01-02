module
public import Rind.Der.Exports
public import Rind.Mcu.Funs
public import Rind.Mcu.Rsa.Types
@[expose] public section
open Aeneas Aeneas.Std Result rind.mcu.rsa
set_option linter.dupNamespace false

/-! The functions the MCU RSA translation leaves opaque, beside the
hashes, compares, entry guard, and value barrier from `Rind.Mcu.Funs`: RSA's
DER key decoding from `Rind.Der`. -/

namespace rind.mcu

/-- `Debug` for `asn1::Error`, reached only through `KeyFormatError`'s derived
`Debug`, which no proof calls. -/
opaque high.asn1.Error.Insts.CoreFmtDebug.fmt
  : high.asn1.Error → core.fmt.Formatter →
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

end rind.mcu

namespace rind.mcu.rsa

/-- `Opaque for u32`'s method, through `low::ct::opaque_u32`. -/
def U32.Insts.RindLowCtOpaque.opaque (self : Std.U32) : Result Std.U32 :=
  low.ct.opaque_u32 self

end rind.mcu.rsa
