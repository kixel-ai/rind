module
public import Rind.RistrettoSelect
public import Rind.X86_64.Funs
public import Rind.X86_64.Curve25519.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

/-! The rind functions the x86_64 Curve25519, Ed25519, and Ristretto255
translation (`Rind.X86_64.Curve25519.Funs`) leaves opaque. -/

namespace rind.x86_64.curve25519
open rind.x86_64

abbrev mid.edwards25519.merge_row := rind.ristretto.mergeRow

/-! s2n-bignum's X25519 and Ed25519 routines, transliterated to inline assembly. -/

opaque low.x86_64.curve25519_x25519base_alt.curve25519_x25519base_alt
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64
    4#usize)

opaque low.x86_64.curve25519_x25519base.curve25519_x25519base
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64
    4#usize)

opaque low.x86_64.curve25519_x25519_alt.curve25519_x25519_alt
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

opaque low.x86_64.curve25519_x25519.curve25519_x25519
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

opaque low.x86_64.edwards25519_decode.edwards25519_decode
  :
  Array Std.U64 8#usize → Array Std.U8 32#usize → Result (Bool × (Array
    Std.U64 8#usize))

opaque low.x86_64.edwards25519_scalarmulbase.edwards25519_scalarmulbase
  :
  Array Std.U64 8#usize → Array Std.U64 4#usize → Result (Array Std.U64
    8#usize)

opaque low.x86_64.bignum_madd_n25519.bignum_madd_n25519
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.edwards25519_decode_alt.edwards25519_decode_alt
  :
  Array Std.U64 8#usize → Array Std.U8 32#usize → Result (Bool × (Array
    Std.U64 8#usize))

opaque low.x86_64.edwards25519_scalarmulbase_alt.edwards25519_scalarmulbase_alt
  :
  Array Std.U64 8#usize → Array Std.U64 4#usize → Result (Array Std.U64
    8#usize)

opaque low.x86_64.bignum_madd_n25519_alt.bignum_madd_n25519_alt
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_add_p25519.bignum_add_p25519
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_sub_p25519.bignum_sub_p25519
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_sqr_p25519.bignum_sqr_p25519
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_sqr_p25519_alt.bignum_sqr_p25519_alt
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_invsqrt_p25519.bignum_invsqrt_p25519
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Std.U64 × Array Std.U64 4#usize)

opaque low.x86_64.bignum_invsqrt_p25519_alt.bignum_invsqrt_p25519_alt
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Std.U64 × Array Std.U64 4#usize)

opaque low.x86_64.bignum_mod_n25519.bignum_mod_n25519
  : Array Std.U64 4#usize → Slice Std.U64 → Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_neg_p25519.bignum_neg_p25519
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64
    4#usize)

opaque low.x86_64.bignum_mul_p25519.bignum_mul_p25519
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_mul_p25519_alt.bignum_mul_p25519_alt
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

/-! s2n-bignum's Edwards point routines, which Ed25519 verification's
multi-scalar multiplication runs, and that multiplication's AVX2 port, which
`Rind.X86_64.Ed25519Avx2Msm` proves. -/

opaque low.x86_64.edwards25519_epadd.edwards25519_epadd
  :
  Array Std.U64 16#usize → Array Std.U64 16#usize → Array Std.U64 16#usize
    → Result (Array Std.U64 16#usize)

opaque low.x86_64.edwards25519_epadd_alt.edwards25519_epadd_alt
  :
  Array Std.U64 16#usize → Array Std.U64 16#usize → Array Std.U64 16#usize
    → Result (Array Std.U64 16#usize)

opaque low.x86_64.edwards25519_epdouble.edwards25519_epdouble
  :
  Array Std.U64 16#usize → Array Std.U64 12#usize → Result (Array Std.U64
    16#usize)

opaque low.x86_64.edwards25519_epdouble_alt.edwards25519_epdouble_alt
  :
  Array Std.U64 16#usize → Array Std.U64 12#usize → Result (Array Std.U64
    16#usize)

opaque low.x86_64.edwards25519_pdouble.edwards25519_pdouble
  :
  Array Std.U64 12#usize → Array Std.U64 12#usize → Result (Array Std.U64
    12#usize)

opaque low.x86_64.edwards25519_pdouble_alt.edwards25519_pdouble_alt
  :
  Array Std.U64 12#usize → Array Std.U64 12#usize → Result (Array Std.U64
    12#usize)

/-- The AVX2 variable-base multiplication used by the separately tracked AVX2 proof. -/
opaque low.x86_64.edwards25519_msm_avx2.edwards25519_mul :
  Array Std.U64 16#usize → Array Std.I8 64#usize → Array Std.U64 16#usize →
    low.x86_64.cpu.HaveAvx2 → Result (Array Std.U64 16#usize)

opaque low.x86_64.cpu.HaveAvx2.check_edwards25519 : Result (Option low.x86_64.cpu.HaveAvx2)

opaque low.x86_64.cpu.HaveAvx2.check_ed25519_verify : Result (Option low.x86_64.cpu.HaveAvx2)

/-- Whether the CPU runs pyca/verified-garbage's AVX-512 IFMA X25519 and
Ed25519, and the wrappers of those routines, whose contracts
`Rind.X86_64.VgCurve25519` restates. -/
opaque low.x86_64.curve25519_ifma.Curve25519Ifma.check : Result (Option low.x86_64.curve25519_ifma.Curve25519Ifma)

opaque low.x86_64.curve25519_ifma.Curve25519Ifma.x25519
  : low.x86_64.curve25519_ifma.Curve25519Ifma → Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

opaque low.x86_64.curve25519_ifma.Curve25519Ifma.x25519_base
  : low.x86_64.curve25519_ifma.Curve25519Ifma → Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.curve25519_ifma.Curve25519Ifma.ed25519_key_pair
  : low.x86_64.curve25519_ifma.Curve25519Ifma → Array Std.U8 32#usize → Result (Array Std.U8 64#usize × Array Std.U8 32#usize)

opaque low.x86_64.curve25519_ifma.Curve25519Ifma.ed25519_sign
  : low.x86_64.curve25519_ifma.Curve25519Ifma → Array Std.U8 64#usize → Array Std.U8 32#usize → Slice Std.U8 →
    Result (Array Std.U8 64#usize)

opaque low.x86_64.curve25519_ifma.Curve25519Ifma.ed25519_verify
  : low.x86_64.curve25519_ifma.Curve25519Ifma → Array Std.U8 32#usize → Slice Std.U8 → Array Std.U8 64#usize → Result Bool

/-- Whether the CPU runs the AVX-IFMA re-encoding of pyca/verified-garbage's
X25519 and Ed25519 verification, and those routines, whose contracts
`Rind.X86_64.AvxIfmaCurve25519` restates. -/
opaque low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.check : Result (Option low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma)

opaque low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.x25519
  : low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma → Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

opaque low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma.ed25519_verify
  : low.x86_64.curve25519_avx_ifma.Curve25519AvxIfma → Array Std.U8 32#usize → Slice Std.U8 → Array Std.U8 64#usize → Result Bool

/-! Ed25519's AVX2 multiplication's reinterpretations of eight 32-bit lanes as
a vector and back, `core::mem::transmute`s Aeneas cannot translate. `admin/prove`
fails unless this quote is still that Rust:

```rust
const fn v(x: [u32; 8]) -> __m256i {
    // SAFETY: both are 32 bytes, and every bit pattern is a valid __m256i
    unsafe { core::mem::transmute(x) }
}

fn lanes(x: __m256i) -> [u32; 8] {
    // SAFETY: both are 32 bytes, and every bit pattern is a valid [u32; 8]
    unsafe { core::mem::transmute(x) }
}

```

x86_64 is little-endian, so the array's first element is the vector's lowest
lane. -/

/-- `v`: the vector whose 32-bit lanes these are. -/
def low.x86_64.edwards25519_msm_avx2.v (x : Array Std.U32 8#usize) :
    Result core.core_arch.x86.__m256i :=
  ok (rind.simd.ofLanes32x8 fun i => (x.val[i]!).bv)

/-- `lanes`: the vector's 32-bit lanes. -/
def low.x86_64.edwards25519_msm_avx2.lanes (x : core.core_arch.x86.__m256i) :
    Result (Array Std.U32 8#usize) :=
  ok (Array.make 8#usize ((List.range 8).map fun i => ⟨rind.simd.lane32x8 x i⟩) (by simp))

end rind.x86_64.curve25519
