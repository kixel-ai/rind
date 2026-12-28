module
public import Rind.X86_64.Types
public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.x86_64

/-- Private SysV kernel and its slice length check. The linked call
requires a successful AVX2 check and the exact table dimensions. -/
opaque low.x86_64.bignum_copy_row_from_table_avx2.copy_row
    (z table : Slice Std.U64) (height idx : Std.U64) (token : low.x86_64.cpu.HaveAvx2) : Result (Slice Std.U64)

opaque low.x86_64.bignum_eq.bignum_eq
  : Slice Std.U64 → Slice Std.U64 → Result Bool

opaque low.x86_64.bignum_cmp_lt.bignum_cmp_lt
  : Slice Std.U64 → Slice Std.U64 → Result Std.U64

opaque low.x86_64.bignum_copy_row_from_table.bignum_copy_row_from_table_unchecked
  : Slice Std.U64 → Slice Std.U64 → Std.U64 → Std.U64 → Std.U64 → Result (Slice Std.U64)

opaque low.x86_64.bignum_mux.bignum_mux_unchecked
  :
  Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result
    (Slice Std.U64)

/-! ECDSA's scalar arithmetic mod n, s2n-bignum's generic routines. -/

opaque low.x86_64.bignum_modadd.bignum_modadd_unchecked
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 →
    Result (Slice Std.U64)

opaque low.x86_64.bignum_demont.bignum_demont_unchecked
  : Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result (Slice Std.U64)

opaque low.x86_64.bignum_modinv.bignum_modinv_unchecked
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 →
    Result ((Slice Std.U64) × (Slice Std.U64))

/-! Shared slice bignum routines of s2n-bignum, used by curves and RSA. -/

opaque low.x86_64.bignum_montifier.bignum_montifier_unchecked
  : Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result ((Slice Std.U64) × (Slice Std.U64))

opaque low.x86_64.bignum_montmul.bignum_montmul_unchecked
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 →
    Result (Slice Std.U64)

opaque low.x86_64.bignum_modsub.bignum_modsub_unchecked
  : Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result (Slice Std.U64)

end rind.x86_64
