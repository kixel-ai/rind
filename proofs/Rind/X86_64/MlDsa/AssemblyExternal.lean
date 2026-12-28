module
public import Rind.X86_64.DerLink
public import Rind.X86_64.Funs
public import Rind.X86_64.MlDsa.Types
@[expose] public section
open Aeneas Aeneas.Std Result rind.x86_64.mldsa
set_option linter.dupNamespace false

namespace rind.x86_64

/-- Map the same RFC 9881 CHOICE between the two translations, preserving
the slices borrowed from the document. -/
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

/-! s2n-bignum's ML-DSA routines, transliterated to inline assembly, which
`Rind.X86_64.MlDsaRoutines` states. -/

opaque low.x86_64.mldsa_ntt.mldsa_ntt : Array I32 256#usize → Array I32 624#usize → Result (Array I32 256#usize)

opaque low.x86_64.mldsa_intt.mldsa_intt : Array I32 256#usize → Array I32 624#usize → Result (Array I32 256#usize)

opaque low.x86_64.mldsa_nttunpack.mldsa_nttunpack : Array I32 256#usize → Result (Array I32 256#usize)

opaque low.x86_64.mldsa_pointwise.mldsa_pointwise :
  Array I32 256#usize → Array I32 256#usize → Array I32 256#usize → Array I32 16#usize → Result (Array I32 256#usize)

opaque low.x86_64.mldsa_pointwise_acc_l4.mldsa_pointwise_acc_l4 :
  Array I32 256#usize → Array low.generic.mldsa_poly.MldsaPoly 4#usize →
    Array low.generic.mldsa_poly.MldsaPoly 4#usize → Array I32 624#usize → Result (Array I32 256#usize)

opaque low.x86_64.mldsa_pointwise_acc_l5.mldsa_pointwise_acc_l5 :
  Array I32 256#usize → Array low.generic.mldsa_poly.MldsaPoly 5#usize →
    Array low.generic.mldsa_poly.MldsaPoly 5#usize → Array I32 624#usize → Result (Array I32 256#usize)

opaque low.x86_64.mldsa_pointwise_acc_l7.mldsa_pointwise_acc_l7 :
  Array I32 256#usize → Array low.generic.mldsa_poly.MldsaPoly 7#usize →
    Array low.generic.mldsa_poly.MldsaPoly 7#usize → Array I32 624#usize → Result (Array I32 256#usize)

opaque low.x86_64.mldsa_reduce.mldsa_reduce : Array I32 256#usize → Result (Array I32 256#usize)

opaque low.x86_64.mldsa_caddq.mldsa_caddq : Array I32 256#usize → Result (Array I32 256#usize)

opaque low.x86_64.mldsa_chknorm.mldsa_chknorm : Array I32 256#usize → U64 → Result U64

opaque low.x86_64.mldsa_decompose_32.mldsa_decompose_32 :
  Array I32 256#usize → Array I32 256#usize → Result (Array I32 256#usize × Array I32 256#usize)

opaque low.x86_64.mldsa_decompose_88.mldsa_decompose_88 :
  Array I32 256#usize → Array I32 256#usize → Result (Array I32 256#usize × Array I32 256#usize)

opaque low.x86_64.mldsa_poly_use_hint_32.mldsa_poly_use_hint_32 :
  Array I32 256#usize → Array I32 256#usize → Result (Array I32 256#usize)

opaque low.x86_64.mldsa_poly_use_hint_88.mldsa_poly_use_hint_88 :
  Array I32 256#usize → Array I32 256#usize → Result (Array I32 256#usize)

opaque low.x86_64.mldsa_polyz_unpack_17.mldsa_polyz_unpack_17 :
  Array I32 256#usize → Array U8 576#usize → Result (Array I32 256#usize)

opaque low.x86_64.mldsa_polyz_unpack_19.mldsa_polyz_unpack_19 :
  Array I32 256#usize → Array U8 640#usize → Result (Array I32 256#usize)

opaque low.x86_64.mldsa_rej_uniform_vartime.mldsa_rej_uniform_vartime :
  Array I32 256#usize → Array U8 840#usize → Array U8 2048#usize → Result (U64 × Array I32 256#usize)

opaque low.x86_64.mldsa_rej_uniform_eta2_vartime.mldsa_rej_uniform_eta2_vartime :
  Array I32 256#usize → Array U8 136#usize → Array U8 2048#usize → Result (U64 × Array I32 256#usize)

opaque low.x86_64.mldsa_rej_uniform_eta4_vartime.mldsa_rej_uniform_eta4_vartime :
  Array I32 256#usize → Array U8 272#usize → Array U8 2048#usize → Result (U64 × Array I32 256#usize)

end rind.x86_64
