module
public import Rind.Aarch64.DerLink
public import Rind.Aarch64.Funs
public import Rind.Aarch64.Rsa.Types
@[expose] public section
open Aeneas Aeneas.Std Result rind.aarch64.rsa
set_option linter.dupNamespace false

namespace rind.aarch64

opaque low.aarch64.bignum_digitsize.bignum_digitsize
  : Slice Std.U64 → Result Std.Usize

opaque low.aarch64.bignum_add.bignum_add
  : Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result (Std.U64 × (Slice Std.U64))

/-- pyca/verified-garbage's RSA `R² mod n`, behind the Rust that sizes its
scratch and calls it, which `Rind.Aarch64.VgRsa` states. -/
opaque low.aarch64.rsa_vg.Precompute.call
  : low.aarch64.rsa_vg.Precompute → Slice Std.U64 → Slice Std.U8 → Result (Bool × Slice Std.U64)

/-- `Precompute::precompute`: its length check, which writes zeros, and
otherwise the call, as `Rind.Aarch64.VgRsa`'s quote of the Rust has it. -/
def low.aarch64.rsa_vg.Precompute.precompute (self : low.aarch64.rsa_vg.Precompute)
    (pre : Slice Std.U64) (n : Slice Std.U8) : Result (Bool × Slice Std.U64) :=
  if 64 ≤ n.length ∧ n.length ≤ 1024 ∧ pre.length = 2 * ((n.length + 7) / 8) then
    low.aarch64.rsa_vg.Precompute.call self pre n
  else
    ok (false, Slice.from (List.replicate pre.length 0#u64)
      (by rw [List.length_replicate]; exact pre.length_ineq))

/-- s2n-bignum's `bignum_negmodinv`, transliterated to inline assembly, which
`Rind.Aarch64.Generated.S2nRsa` states. -/
opaque low.aarch64.bignum_negmodinv.bignum_negmodinv_unchecked
  : Slice Std.U64 → Slice Std.U64 → Result (Slice Std.U64)

opaque low.aarch64.bignum_copy_row_from_table_8n.bignum_copy_row_from_table_8n_unchecked
  : Slice Std.U64 → Slice Std.U64 → Std.U64 → Std.U64 → Std.U64 → Result (Slice Std.U64)

opaque low.aarch64.bignum_copy_row_from_table_16.bignum_copy_row_from_table_16_unchecked
  : Slice Std.U64 → Slice Std.U64 → Std.U64 → Std.U64 → Result (Slice Std.U64)

opaque low.aarch64.bignum_copy_row_from_table_32.bignum_copy_row_from_table_32_unchecked
  : Slice Std.U64 → Slice Std.U64 → Std.U64 → Std.U64 → Result (Slice Std.U64)

opaque low.aarch64.bignum_bitsize.bignum_bitsize
  : Slice Std.U64 → Result Std.Usize

opaque low.aarch64.word_recip.word_recip
  : Std.U64 → Result Std.U64

opaque low.aarch64.bignum_optsub.bignum_optsub_unchecked
  : Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Std.U64 → Result (Slice Std.U64)

opaque low.aarch64.bignum_montifier.bignum_montifier_unchecked
  : Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result ((Slice Std.U64) × (Slice Std.U64))

opaque low.aarch64.bignum_montredc.bignum_montredc_unchecked
  : Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Std.U64 → Result (Slice Std.U64)

opaque low.aarch64.bignum_mul.bignum_mul_unchecked
  : Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result (Slice Std.U64)

/-- An RSA modulus and exponent `Rind.Der` decoded, as this translation's
result: the same slices. -/
def componentsOfDer :
    core.result.Result (Slice Std.U8 × Slice Std.U8) rind.der.error.Error →
    core.result.Result (Slice Std.U8 × Slice Std.U8) error.Error
  | .Ok p => .Ok p
  | .Err e => .Err (errOfDer e)

/-- `rsa::pkcs1_components`, `Rind.Der`'s. -/
def high.rsa.pkcs1_components (der : Slice Std.U8) :
    Result (core.result.Result (Slice Std.U8 × Slice Std.U8) error.Error) := do
  let r ← rind.der.high.rsa.pkcs1_components der
  ok (componentsOfDer r)

/-- `rsa::spki_components`, `Rind.Der`'s. -/
def high.rsa.spki_components (der : Slice Std.U8) :
    Result (core.result.Result (Slice Std.U8 × Slice Std.U8) error.Error) := do
  let r ← rind.der.high.rsa.spki_components der
  ok (componentsOfDer r)

/-- `rsa::spki_components_encryption`, `Rind.Der`'s. -/
def high.rsa.spki_components_encryption (der : Slice Std.U8) :
    Result (core.result.Result (Slice Std.U8 × Slice Std.U8) error.Error) := do
  let r ← rind.der.high.rsa.spki_components_encryption der
  ok (componentsOfDer r)

/-- `rsa::spki_components_rsa_encryption`, `Rind.Der`'s. -/
def high.rsa.spki_components_rsa_encryption (der : Slice Std.U8) :
    Result (core.result.Result (Slice Std.U8 × Slice Std.U8) error.Error) := do
  let r ← rind.der.high.rsa.spki_components_rsa_encryption der
  ok (componentsOfDer r)

/-! Private-key DER uses the shared, target-independent decoder. Keeping this
mapping opaque avoids translating the ASN.1 implementation a second time. -/

def privateComponentsOfDer :
    core.result.Result rind.der.high.rsa.Components rind.der.error.Error →
    core.result.Result high.rsa.Components error.Error
  | .Ok c => .Ok ⟨c.n, c.e, c.d, c.p, c.q, c.dp, c.dq, c.qi⟩
  | .Err e => .Err (errOfDer e)

def high.rsa.private_components (der : Slice Std.U8) :
    Result (core.result.Result high.rsa.Components error.Error) := do
  let r ← rind.der.high.rsa.private_components der
  ok (privateComponentsOfDer r)

def high.rsa.pkcs8_private_components (der : Slice Std.U8) :
    Result (core.result.Result high.rsa.Components error.Error) := do
  let r ← rind.der.high.rsa.pkcs8_private_components der
  ok (privateComponentsOfDer r)

/-- `rsa::pkcs8_private_components_encryption`, `Rind.Der`'s. -/
def high.rsa.pkcs8_private_components_encryption (der : Slice Std.U8) :
    Result (core.result.Result high.rsa.Components error.Error) := do
  let r ← rind.der.high.rsa.pkcs8_private_components_encryption der
  ok (privateComponentsOfDer r)

/-- `rsa::pkcs8_private_components_rsa_encryption`, `Rind.Der`'s. -/
def high.rsa.pkcs8_private_components_rsa_encryption (der : Slice Std.U8) :
    Result (core.result.Result high.rsa.Components error.Error) := do
  let r ← rind.der.high.rsa.pkcs8_private_components_rsa_encryption der
  ok (privateComponentsOfDer r)

end rind.aarch64
