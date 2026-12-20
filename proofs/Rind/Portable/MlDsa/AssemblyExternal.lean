module
public import Rind.Portable.Funs
public import Rind.Portable.MlDsa.Types
@[expose] public section
open Aeneas Aeneas.Std Result

/-! Portable ML-DSA has no assembly calls. The family shares the expansion
cache and DER decoders with the other targets. Only drops use the wipes. -/

namespace rind.portable

abbrev low.generic.reuse_cache.ReuseCache.new {T : Type}
    (coredefaultDefaultInst : core.default.Default T) :=
  rind.reuseCache.new coredefaultDefaultInst

abbrev low.generic.reuse_cache.ReuseCache.get_or_build {T T1 : Type}
    (_coredefaultDefaultInst : core.default.Default T)
    (coreopsfunctionFnOnceT1TupleTInst : core.ops.function.FnOnce T1 Unit T) :=
  rind.reuseCache.get_or_build coreopsfunctionFnOnceT1TupleTInst

namespace mldsa

set_option linter.dupNamespace false in
opaque low.generic.zeroise.zeroise {T : Type _} (inst : low.generic.zeroise.Zeroable T) :
  Slice T → Result (Slice T)

opaque low.generic.zeroise.zeroise_value {T : Type} (inst : low.generic.zeroise.Zeroable T) :
  T → Result T

def mlDsaOfDer : rind.der.high.asn1.pkix.MlDsaPrivateKey → high.asn1.pkix.MlDsaPrivateKey
  | .Seed ξ => .Seed ⟨ξ.octets⟩
  | .ExpandedKey sk => .ExpandedKey ⟨sk.octets⟩
  | .Both k => .Both ⟨⟨k.seed.octets⟩, ⟨k.expandedKey.octets⟩⟩

/-- ML-DSA links the target-independent SPKI decoder. -/
def high.signature.ml_dsa.decode_spki (der : Slice Std.U8) (oid : high.asn1.ObjectId) :
    Result (core.result.Result (Slice Std.U8) error.Error) := do
  let r ← rind.der.high.signature.ml_dsa.decode_spki der (oidToDer oid)
  match r with
  | .Ok k => ok (.Ok k)
  | .Err e => ok (.Err (errOfDer e))

/-- ML-DSA links the target-independent PKCS#8 decoder. -/
def high.signature.ml_dsa.decode_pkcs8 (der : Slice Std.U8) (oid : high.asn1.ObjectId) :
    Result (core.result.Result (high.asn1.pkix.MlDsaPrivateKey × Option (Slice Std.U8)) error.Error) := do
  let r ← rind.der.high.signature.ml_dsa.decode_pkcs8 der (oidToDer oid)
  match r with
  | .Ok (k, pub) => ok (.Ok (mlDsaOfDer k, pub))
  | .Err e => ok (.Err (errOfDer e))

end mldsa
end rind.portable
