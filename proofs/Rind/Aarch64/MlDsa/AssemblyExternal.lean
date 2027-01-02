module
public import Rind.Der.Exports
public import Rind.Aarch64.Funs
public import Rind.Aarch64.MlDsa.Types
@[expose] public section
open Aeneas Aeneas.Std Result rind.aarch64.mldsa
set_option linter.dupNamespace false

namespace rind.aarch64

/-! s2n-bignum's ML-DSA routines, transliterated to inline assembly, which
`Rind.Aarch64.MlDsaRoutines` states. -/

opaque low.aarch64.mldsa_decompose_32.mldsa_decompose_32 :
  Array I32 256#usize → Array I32 256#usize → Result (Array I32 256#usize × Array I32 256#usize)

opaque low.aarch64.mldsa_decompose_88.mldsa_decompose_88 :
  Array I32 256#usize → Array I32 256#usize → Result (Array I32 256#usize × Array I32 256#usize)

opaque low.aarch64.mldsa_poly_use_hint_32.mldsa_poly_use_hint_32 :
  Array I32 256#usize → Array I32 256#usize → Array I32 256#usize → Result (Array I32 256#usize)

opaque low.aarch64.mldsa_poly_use_hint_88.mldsa_poly_use_hint_88 :
  Array I32 256#usize → Array I32 256#usize → Array I32 256#usize → Result (Array I32 256#usize)

opaque low.aarch64.mldsa_pointwise_acc_l4.mldsa_pointwise_acc_l4 :
  Array I32 256#usize → Array low.generic.mldsa_poly.MldsaPoly 4#usize →
    Array low.generic.mldsa_poly.MldsaPoly 4#usize → Result (Array I32 256#usize)

opaque low.aarch64.mldsa_pointwise_acc_l5.mldsa_pointwise_acc_l5 :
  Array I32 256#usize → Array low.generic.mldsa_poly.MldsaPoly 5#usize →
    Array low.generic.mldsa_poly.MldsaPoly 5#usize → Result (Array I32 256#usize)

opaque low.aarch64.mldsa_pointwise_acc_l7.mldsa_pointwise_acc_l7 :
  Array I32 256#usize → Array low.generic.mldsa_poly.MldsaPoly 7#usize →
    Array low.generic.mldsa_poly.MldsaPoly 7#usize → Result (Array I32 256#usize)

opaque low.aarch64.mldsa_ntt.mldsa_ntt :
  Array I32 256#usize → Array I32 144#usize → Array I32 384#usize → Result (Array I32 256#usize)

opaque low.aarch64.mldsa_intt.mldsa_intt :
  Array I32 256#usize → Array I32 384#usize → Array I32 160#usize → Result (Array I32 256#usize)

opaque low.aarch64.mldsa_pointwise.mldsa_pointwise :
  Array I32 256#usize → Array I32 256#usize → Array I32 256#usize → Result (Array I32 256#usize)

opaque low.aarch64.mldsa_caddq.mldsa_caddq : Array I32 256#usize → Result (Array I32 256#usize)

opaque low.aarch64.mldsa_chknorm.mldsa_chknorm : Array I32 256#usize → U64 → Result U64

opaque low.aarch64.mldsa_polyz_unpack_17.mldsa_polyz_unpack_17 :
  Array I32 256#usize → Array U8 576#usize → Array U8 64#usize → Result (Array I32 256#usize)

opaque low.aarch64.mldsa_polyz_unpack_19.mldsa_polyz_unpack_19 :
  Array I32 256#usize → Array U8 640#usize → Array U8 64#usize → Result (Array I32 256#usize)

opaque low.aarch64.mldsa_rej_uniform_vartime.mldsa_rej_uniform_vartime_unchecked :
  Array I32 256#usize → Slice U8 → Array U8 256#usize → Result (U64 × Array I32 256#usize)

opaque low.aarch64.mldsa_rej_uniform_eta2_vartime.mldsa_rej_uniform_eta2_vartime :
  Array I32 256#usize → Array U8 136#usize → Array I8 4096#usize → Result (U64 × Array I32 256#usize)

opaque low.aarch64.mldsa_rej_uniform_eta4_vartime.mldsa_rej_uniform_eta4_vartime :
  Array I32 256#usize → Array U8 272#usize → Array I8 4096#usize → Result (U64 × Array I32 256#usize)

/-! The portable multiply-accumulate, which ML-DSA's dispatch reaches for no
parameter set: their rows number 4, 5, or 7. -/

opaque low.generic.mldsa_poly.mldsa_pointwise_acc :
  Array I32 256#usize → Slice low.generic.mldsa_poly.MldsaPoly →
    Slice low.generic.mldsa_poly.MldsaPoly → Result (Array I32 256#usize)

/-- ML-KEM's sampler's table, too long a literal for Lean to elaborate, which
ML-DSA's bounded samplers also take: `admin/prove` checks its text is
s2n-bignum's. -/
opaque low.aarch64.mlkem.MLKEM_REJ_UNIFORM_TABLE : Result (Array I8 4096#usize)

end rind.aarch64
