module
public import Rind.RistrettoSelect
public import Rind.Aarch64.Funs
public import Rind.Aarch64.Curve25519.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The rind functions the aarch64 Curve25519, Ed25519, and Ristretto255
translation (`Rind.Aarch64.Curve25519.Funs`) leaves opaque. -/

namespace rind.aarch64.curve25519

abbrev mid.edwards25519.merge_row := rind.ristretto.mergeRow

/-! s2n-bignum's X25519 and Ed25519 routines, transliterated to inline assembly. -/

opaque low.aarch64.curve25519_x25519base.curve25519_x25519base
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64
    4#usize)

opaque low.aarch64.curve25519_x25519.curve25519_x25519
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

opaque low.aarch64.edwards25519_decode.edwards25519_decode
  :
  Array Std.U64 8#usize → Array Std.U8 32#usize → Result (Bool × (Array
    Std.U64 8#usize))

opaque low.aarch64.edwards25519_scalarmulbase.edwards25519_scalarmulbase
  :
  Array Std.U64 8#usize → Array Std.U64 4#usize → Result (Array Std.U64
    8#usize)

opaque low.aarch64.bignum_madd_n25519.bignum_madd_n25519
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.aarch64.bignum_add_p25519.bignum_add_p25519
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.aarch64.bignum_sub_p25519.bignum_sub_p25519
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.aarch64.bignum_sqr_p25519.bignum_sqr_p25519
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.aarch64.bignum_invsqrt_p25519.bignum_invsqrt_p25519
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Std.U64 × Array Std.U64 4#usize)

opaque low.aarch64.bignum_mod_n25519.bignum_mod_n25519
  : Array Std.U64 4#usize → Slice Std.U64 → Result (Array Std.U64 4#usize)

opaque low.aarch64.bignum_neg_p25519.bignum_neg_p25519
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64
    4#usize)

/-! The point routines and field product Ed25519 verification's half-size
check runs. -/

opaque low.aarch64.bignum_mul_p25519.bignum_mul_p25519
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

opaque low.aarch64.edwards25519_epadd.edwards25519_epadd
  :
  Array Std.U64 16#usize → Array Std.U64 16#usize → Array Std.U64 16#usize
    → Result (Array Std.U64 16#usize)

opaque low.aarch64.edwards25519_epdouble.edwards25519_epdouble
  :
  Array Std.U64 16#usize → Array Std.U64 12#usize → Result (Array Std.U64
    16#usize)

opaque low.aarch64.edwards25519_pdouble.edwards25519_pdouble
  :
  Array Std.U64 12#usize → Array Std.U64 12#usize → Result (Array Std.U64
    12#usize)

/-- x86_64's AVX-512 IFMA X25519 and Ed25519, which no aarch64 CPU runs, and
which the proofs here take as not running. -/
opaque low.aarch64.curve25519_ifma.Curve25519Ifma.check : Result (Option low.aarch64.curve25519_ifma.Curve25519Ifma)

opaque low.aarch64.curve25519_ifma.Curve25519Ifma.ed25519_key_pair
  : low.aarch64.curve25519_ifma.Curve25519Ifma → Array Std.U8 32#usize → Result (Array Std.U8 64#usize × Array Std.U8 32#usize)

opaque low.aarch64.curve25519_ifma.Curve25519Ifma.ed25519_sign
  : low.aarch64.curve25519_ifma.Curve25519Ifma → Array Std.U8 64#usize → Array Std.U8 32#usize → Slice Std.U8 →
    Result (Array Std.U8 64#usize)

opaque low.aarch64.curve25519_ifma.Curve25519Ifma.ed25519_verify
  : low.aarch64.curve25519_ifma.Curve25519Ifma → Array Std.U8 32#usize → Slice Std.U8 → Array Std.U8 64#usize → Result Bool

opaque low.aarch64.curve25519_ifma.Curve25519Ifma.Insts.CoreCloneClone.clone : low.aarch64.curve25519_ifma.Curve25519Ifma → Result low.aarch64.curve25519_ifma.Curve25519Ifma

/-- x86_64's AVX-IFMA X25519 and Ed25519 verification, which no aarch64 CPU
runs, and which the proofs here take as not running. -/
opaque low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma.check : Result (Option low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma)

opaque low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma.ed25519_verify
  : low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma → Array Std.U8 32#usize → Slice Std.U8 → Array Std.U8 64#usize → Result Bool

opaque low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma.Insts.CoreCloneClone.clone : low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma → Result low.aarch64.curve25519_avx_ifma.Curve25519AvxIfma

end rind.aarch64.curve25519
