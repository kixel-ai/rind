module
public import Rind.X86_64.FunsExternal

-- quote: rind/src/low/x86_64/ecp_nistz256.rs|pub(crate) fn p256_point_add_affine(

@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false

namespace rind.x86_64

opaque low.x86_64.bignum_add_p521.bignum_add_p521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.x86_64.bignum_inv_p521.bignum_inv_p521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.x86_64.bignum_neg_p521.bignum_neg_p521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.x86_64.bignum_mod_n521.bignum_mod_n521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.x86_64.bignum_mod_n521_alt.bignum_mod_n521_alt :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.x86_64.bignum_mul_p521.bignum_mul_p521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.x86_64.bignum_mul_p521_alt.bignum_mul_p521_alt :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.x86_64.bignum_sqr_p521.bignum_sqr_p521 :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.x86_64.bignum_sqr_p521_alt.bignum_sqr_p521_alt :
  Array Std.U64 9#usize → Array Std.U64 9#usize → Result (Array Std.U64 9#usize)

opaque low.x86_64.p521_jadd.p521_jadd :
  Array Std.U64 27#usize → Array Std.U64 27#usize → Array Std.U64 27#usize → Result (Array Std.U64 27#usize)

opaque low.x86_64.p521_jadd_alt.p521_jadd_alt :
  Array Std.U64 27#usize → Array Std.U64 27#usize → Array Std.U64 27#usize → Result (Array Std.U64 27#usize)

opaque low.x86_64.p521_jdouble.p521_jdouble :
  Array Std.U64 27#usize → Array Std.U64 27#usize → Result (Array Std.U64 27#usize)

opaque low.x86_64.p521_jscalarmul.p521_jscalarmul :
  Array Std.U64 27#usize → Array Std.U64 9#usize → Array Std.U64 27#usize → Result (Array Std.U64 27#usize)

opaque low.x86_64.p521_jscalarmul_alt.p521_jscalarmul_alt :
  Array Std.U64 27#usize → Array Std.U64 9#usize → Array Std.U64 27#usize → Result (Array Std.U64 27#usize)

opaque low.x86_64.p521_jdouble_alt.p521_jdouble_alt :
  Array Std.U64 27#usize → Array Std.U64 27#usize → Result (Array Std.U64 27#usize)

/-! P-384's s2n-bignum routines other than the shared `bignum_mux`. -/

opaque low.x86_64.bignum_add_p384.bignum_add_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Array Std.U64 6#usize →
    Result (Array Std.U64 6#usize)

opaque low.x86_64.bignum_demont_p384.bignum_demont_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.x86_64.bignum_demont_p384_alt.bignum_demont_p384_alt
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.x86_64.bignum_inv_p384.bignum_inv_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.x86_64.bignum_montmul_p384.bignum_montmul_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Array Std.U64 6#usize →
    Result (Array Std.U64 6#usize)

opaque low.x86_64.bignum_montmul_p384_alt.bignum_montmul_p384_alt
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Array Std.U64 6#usize →
    Result (Array Std.U64 6#usize)

opaque low.x86_64.bignum_montsqr_p384.bignum_montsqr_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.x86_64.bignum_montsqr_p384_alt.bignum_montsqr_p384_alt
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.x86_64.bignum_neg_p384.bignum_neg_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.x86_64.bignum_tomont_p384.bignum_tomont_p384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.x86_64.bignum_tomont_p384_alt.bignum_tomont_p384_alt
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.x86_64.p384_montjdouble.p384_montjdouble
  :
  Array Std.U64 18#usize → Array Std.U64 18#usize → Result (Array Std.U64
    18#usize)

opaque low.x86_64.p384_montjdouble_alt.p384_montjdouble_alt
  :
  Array Std.U64 18#usize → Array Std.U64 18#usize → Result (Array Std.U64
    18#usize)

opaque low.x86_64.p384_montjmixadd.p384_montjmixadd
  :
  Array Std.U64 18#usize → Array Std.U64 18#usize → Array Std.U64 12#usize
    → Result (Array Std.U64 18#usize)

opaque low.x86_64.p384_montjmixadd_alt.p384_montjmixadd_alt
  :
  Array Std.U64 18#usize → Array Std.U64 18#usize → Array Std.U64 12#usize
    → Result (Array Std.U64 18#usize)

/-! Whether the CPU runs pyca/verified-garbage's P-384 `d·G`, for key
generation and ECDSA's nonces, and its ECDSA verification, which read no
input, and its routines behind their Rust wrappers, whose contracts
`Rind.X86_64.VgP384` states. -/

opaque low.x86_64.p384_vg.MulBase.check
  : Result (Option low.x86_64.p384_vg.MulBase)

opaque low.x86_64.p384_vg.MulBase.public_key
  : low.x86_64.p384_vg.MulBase → Array Std.U8 48#usize →
    Result (Option (Array Std.U8 97#usize))

opaque low.x86_64.p384_vg.Verify.check
  : Result (Option low.x86_64.p384_vg.Verify)

opaque low.x86_64.p384_vg.Verify.ecdsa_verify
  :
  low.x86_64.p384_vg.Verify → Array Std.U8 97#usize → Array Std.U8 48#usize →
    Array Std.U8 96#usize → Result Bool

opaque low.x86_64.p384_montjscalarmul.p384_montjscalarmul
  :
  Array Std.U64 18#usize → Array Std.U64 6#usize → Array Std.U64 18#usize
    → Result (Array Std.U64 18#usize)

opaque low.x86_64.p384_montjscalarmul_alt.p384_montjscalarmul_alt
  :
  Array Std.U64 18#usize → Array Std.U64 6#usize → Array Std.U64 18#usize
    → Result (Array Std.U64 18#usize)

opaque low.x86_64.bignum_mod_n384.bignum_mod_n384
  :
  Array Std.U64 6#usize → Array Std.U64 6#usize → Result (Array Std.U64
    6#usize)

opaque low.x86_64.p384_montjadd.p384_montjadd
  :
  Array Std.U64 18#usize → Array Std.U64 18#usize → Array Std.U64 18#usize
    → Result (Array Std.U64 18#usize)

opaque low.x86_64.p384_montjadd_alt.p384_montjadd_alt
  :
  Array Std.U64 18#usize → Array Std.U64 18#usize → Array Std.U64 18#usize
    → Result (Array Std.U64 18#usize)

/-! P-256's s2n-bignum routines. -/

opaque low.x86_64.bignum_tomont_p256.bignum_tomont_p256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_tomont_p256_alt.bignum_tomont_p256_alt
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_demont_p256.bignum_demont_p256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_demont_p256_alt.bignum_demont_p256_alt
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_add_p256.bignum_add_p256
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_montmul_p256.bignum_montmul_p256
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_montmul_p256_alt.bignum_montmul_p256_alt
  :
  Array Std.U64 4#usize → Array Std.U64 4#usize → Array Std.U64 4#usize →
    Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_montsqr_p256.bignum_montsqr_p256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_montsqr_p256_alt.bignum_montsqr_p256_alt
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_mod_n256.bignum_mod_n256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.p256_scalarmul.p256_scalarmul
  :
  Array Std.U64 8#usize → Array Std.U64 4#usize → Array Std.U64 8#usize →
    Result (Array Std.U64 8#usize)

opaque low.x86_64.p256_scalarmul_alt.p256_scalarmul_alt
  :
  Array Std.U64 8#usize → Array Std.U64 4#usize → Array Std.U64 8#usize →
    Result (Array Std.U64 8#usize)

opaque low.x86_64.bignum_inv_p256.bignum_inv_p256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.bignum_neg_p256.bignum_neg_p256
  : Array Std.U64 4#usize → Array Std.U64 4#usize → Result (Array Std.U64 4#usize)

opaque low.x86_64.p256_montjadd.p256_montjadd
  :
  Array Std.U64 12#usize → Array Std.U64 12#usize → Array Std.U64 12#usize
    → Result (Array Std.U64 12#usize)

opaque low.x86_64.p256_montjadd_alt.p256_montjadd_alt
  :
  Array Std.U64 12#usize → Array Std.U64 12#usize → Array Std.U64 12#usize
    → Result (Array Std.U64 12#usize)

opaque low.x86_64.p256_montjdouble.p256_montjdouble
  : Array Std.U64 12#usize → Array Std.U64 12#usize → Result (Array Std.U64 12#usize)

opaque low.x86_64.p256_montjdouble_alt.p256_montjdouble_alt
  : Array Std.U64 12#usize → Array Std.U64 12#usize → Result (Array Std.U64 12#usize)

opaque low.x86_64.p256_montjmixadd.p256_montjmixadd
  :
  Array Std.U64 12#usize → Array Std.U64 12#usize → Array Std.U64 8#usize
    → Result (Array Std.U64 12#usize)

opaque low.x86_64.p256_montjmixadd_alt.p256_montjmixadd_alt
  :
  Array Std.U64 12#usize → Array Std.U64 12#usize → Array Std.U64 8#usize
    → Result (Array Std.U64 12#usize)

/-! P-256's generator multiplication uses aws-lc's in-place mixed addition.
`admin/assembly-wrapper-bindings` checks the dispatch and both System V calls.

```rust
pub(crate) fn p256_point_add_affine(p1: &mut [u64; 12], p2: &[u64; 8]) {
    match HaveBmi2Adx::check() {
        Some(token) => affinex_call(p1, p2, token),
        None => affine_call(p1, p2),
    }
}

```
-/

opaque low.x86_64.ecp_nistz256.affine_call
  : Array Std.U64 12#usize → Array Std.U64 8#usize → Result (Array Std.U64 12#usize)

opaque low.x86_64.ecp_nistz256.affinex_call
  : Array Std.U64 12#usize → Array Std.U64 8#usize → low.x86_64.cpu.HaveBmi2Adx → Result (Array Std.U64 12#usize)

def low.x86_64.ecp_nistz256.p256_point_add_affine
    (p1 : Array Std.U64 12#usize) (p2 : Array Std.U64 8#usize) : Result (Array Std.U64 12#usize) := do
  let o ← low.x86_64.cpu.HaveBmi2Adx.check
  match o with
  | some token => low.x86_64.ecp_nistz256.affinex_call p1 p2 token
  | none => low.x86_64.ecp_nistz256.affine_call p1 p2

/-! Whether the CPU runs pyca/verified-garbage's P-256, which reads no input,
and its routines behind their Rust wrappers, whose contracts
`Rind.X86_64.VgP256` states. -/

opaque low.x86_64.p256_vg.P256.check : Result (Option low.x86_64.p256_vg.P256)

opaque low.x86_64.p256_vg.P256.check_public_key : Result (Option low.x86_64.p256_vg.P256)

opaque low.x86_64.p256_vg.P256.public_key
  : low.x86_64.p256_vg.P256 → Array Std.U8 32#usize → Result (Option (Array Std.U8 65#usize))

opaque low.x86_64.p256_vg.P256.ecdh
  :
  low.x86_64.p256_vg.P256 → Array Std.U8 32#usize → Array Std.U8 65#usize → Result (Option
    (Array Std.U8 32#usize))

opaque low.x86_64.p256_vg.P256.verify
  :
  low.x86_64.p256_vg.P256 → Array Std.U8 65#usize → Array Std.U8 32#usize → Array Std.U8
    64#usize → Result Bool


opaque low.x86_64.p521_jmixadd.p521_jmixadd :
  Array Std.U64 27#usize → Array Std.U64 27#usize → Array Std.U64 18#usize → Result (Array Std.U64 27#usize)

opaque low.x86_64.p521_jmixadd_alt.p521_jmixadd_alt :
  Array Std.U64 27#usize → Array Std.U64 27#usize → Array Std.U64 18#usize → Result (Array Std.U64 27#usize)

end rind.x86_64
