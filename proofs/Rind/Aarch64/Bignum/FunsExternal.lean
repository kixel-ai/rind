module
public import Rind.Aarch64.Types
public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.aarch64

/-- s2n-bignum's `bignum_copy_row_from_table`, transliterated to inline
assembly, which `Rind.Aarch64.Generated.S2nRsa` states. RSA's gather and
P-384's comb lookup both call it. -/
opaque low.aarch64.bignum_copy_row_from_table.bignum_copy_row_from_table_unchecked
  : Slice Std.U64 → Slice Std.U64 → Std.U64 → Std.U64 → Std.U64 → Result (Slice Std.U64)

opaque low.aarch64.bignum_modsub.bignum_modsub_unchecked :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result (Slice Std.U64)

opaque low.aarch64.bignum_eq.bignum_eq
  : Slice Std.U64 → Slice Std.U64 → Result Bool

opaque low.aarch64.bignum_modadd.bignum_modadd_unchecked
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 →
    Result (Slice Std.U64)

opaque low.aarch64.bignum_montmul.bignum_montmul_unchecked
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 →
    Result (Slice Std.U64)

opaque low.aarch64.bignum_montsqr.bignum_montsqr_unchecked
  : Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result (Slice Std.U64)

opaque low.aarch64.bignum_demont.bignum_demont_unchecked
  : Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result (Slice Std.U64)

opaque low.aarch64.bignum_modinv.bignum_modinv_unchecked
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 →
    Result ((Slice Std.U64) × (Slice Std.U64))

opaque low.aarch64.bignum_cmp_lt.bignum_cmp_lt
  : Slice Std.U64 → Slice Std.U64 → Result Std.U64

/-! aws-lc's `bn_mul_mont`, behind its Rust wrapper, whose contract
`Rind.Aarch64.RsaMont` derives from the Lean dispatch proof. -/

opaque low.aarch64.mont.mul_mont
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 →
    Std.U64 → Result (Slice Std.U64)

opaque low.aarch64.bignum_mux.bignum_mux_unchecked
  :
  Std.U64 → Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result
    (Slice Std.U64)

end rind.aarch64
