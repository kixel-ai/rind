module
public import Rind.Core
public import Rind.Der.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The functions the DER translation, `Rind.Der.Funs`, leaves opaque: the
encoding methods of the `Type` impls it reaches, over the opaque encoder, and
their `Debug` impls. No decoding calls them; `Rind.Core` models the standard
library the decoding does call. -/

namespace rind.der

/-- `low::ct::into_public`, the identity, at `u64`, the one type this
translation takes it at: `Integer::minimum_magnitude_check` reveals a word,
which `low::ct::is_zero` computes. -/
def low.ct.into_public (v : Std.U64) : Result Std.U64 := ok v

/-- `low::ct::is_zero`: 1 if `x` is zero, else 0, its value barriers being the
identity, as `is_zero_spec` proves of each target's translation of it. -/
def low.ct.is_zero (x : Std.U64) : Result Std.U64 :=
  ok (if x.val = 0 then 1#u64 else 0#u64)

/-- `Type::encode`'s default, `self.encode_with_tag(encoder, Self::TAG)`,
whose body `impl_def` unfolds to build each impl. -/
@[trait_default]
def high.asn1.Type.encode.default {Self : Type} (TypeInst : high.asn1.Type Self) (self : Self)
    (encoder : high.asn1.Encoder) : Result ((core.result.Result Std.Usize high.asn1.Error) ×
      high.asn1.Encoder × (high.asn1.Encoder → high.asn1.Encoder)) := do
  let tag ← TypeInst.TAG
  TypeInst.encode_with_tag self encoder tag

/-- `EcdsaSigValue`'s `Type::encode_with_tag`. -/
opaque high.asn1.pkix.EcdsaSigValue.Insts.RindHighAsn1Type.encode_with_tag :
    high.asn1.pkix.EcdsaSigValue → high.asn1.Encoder → high.asn1.Tag →
      Result ((core.result.Result Std.Usize high.asn1.Error) × high.asn1.Encoder ×
        (high.asn1.Encoder → high.asn1.Encoder))

/-- `Integer`'s `Type::encode_with_tag`. -/
opaque high.asn1.Integer.Insts.RindHighAsn1Type.encode_with_tag :
    high.asn1.Integer → high.asn1.Encoder → high.asn1.Tag →
      Result ((core.result.Result Std.Usize high.asn1.Error) × high.asn1.Encoder ×
        (high.asn1.Encoder → high.asn1.Encoder))

/-- `Integer`'s derived `Debug`. -/
opaque high.asn1.Integer.Insts.CoreFmtDebug.fmt :
    high.asn1.Integer → core.fmt.Formatter →
      Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

/-- `EcdsaSigValue`'s derived `Debug`. -/
opaque high.asn1.pkix.EcdsaSigValue.Insts.CoreFmtDebug.fmt :
    high.asn1.pkix.EcdsaSigValue → core.fmt.Formatter →
      Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter)

end rind.der
