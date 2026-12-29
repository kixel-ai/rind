module
public import Rind.X86_64.DerLink
public import Rind.X86_64.Funs
public import Rind.X86_64.Rsa.Types
@[expose] public section
open Aeneas Aeneas.Std Result rind.x86_64.rsa
set_option linter.dupNamespace false

namespace rind.x86_64

opaque low.x86_64.cpu.HaveAvx512ForRsa.check
  : Result (Option low.x86_64.cpu.HaveAvx512ForRsa)

opaque low.x86_64.cpu.HaveAvx512ForRsa.fp16
  : low.x86_64.cpu.HaveAvx512ForRsa → Result Bool

/-- pyca/verified-garbage's AVX-512 IFMA public operation and CRT, behind
the Rust that sizes their scratch and calls them, which `Rind.X86_64.VgRsa`
states. -/
opaque low.x86_64.rsa_ifma.RsaIfma.public
  : low.x86_64.rsa_ifma.RsaIfma → Slice Std.U8 → Slice Std.U64 → Slice Std.U8 → Slice Std.U8 →
    Result (Bool × Slice Std.U8)

/-- pyca/verified-garbage's RSA `R² mod n`, behind the Rust that sizes its
scratch and calls it, which `Rind.X86_64.VgRsa` states. -/
opaque low.x86_64.rsa_vg.Precompute.call
  : low.x86_64.rsa_vg.Precompute → Slice Std.U64 → Slice Std.U8 → Result (Bool × Slice Std.U64)

def low.x86_64.rsa_vg.Precompute.precompute (self : low.x86_64.rsa_vg.Precompute)
    (pre : Slice Std.U64) (n : Slice Std.U8) : Result (Bool × Slice Std.U64) :=
  if 64 ≤ n.length ∧ n.length ≤ 1024 ∧ pre.length = 2 * ((n.length + 7) / 8) then
    low.x86_64.rsa_vg.Precompute.call self pre n
  else
    ok (false, Slice.from (List.replicate pre.length 0#u64)
      (by rw [List.length_replicate]; exact pre.length_ineq))

opaque low.x86_64.rsa_ifma.IfmaCrt.call
  : low.x86_64.rsa_ifma.IfmaCrt → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 →
    Slice Std.U8 → Result (Bool × Slice Std.U8)

/-- The quoted CRT wrapper only enters one of the two equivalent callees
after checking the CPU and the key width. -/
def low.x86_64.rsa_ifma.IfmaCrt.crt (self : low.x86_64.rsa_ifma.IfmaCrt)
    (out x dp dq qinv : Slice Std.U8) : Result (Bool × Slice Std.U8) := do
  let token ← low.x86_64.cpu.HaveAvx512ForRsa.check
  if token.isSome && self.w.val != 0 then low.x86_64.rsa_ifma.IfmaCrt.call self out x dp dq qinv
  else ok (false, out)

/-! s2n-bignum's routines for RSA, transliterated to inline assembly. -/

opaque low.x86_64.bignum_negmodinv.bignum_negmodinv_unchecked
  : Slice Std.U64 → Slice Std.U64 → Result (Slice Std.U64)

opaque low.x86_64.word_recip.word_recip : Std.U64 → Result Std.U64

opaque low.x86_64.bignum_bitsize.bignum_bitsize
  : Slice Std.U64 → Result Std.Usize

opaque low.x86_64.bignum_optsub.bignum_optsub_unchecked
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Std.U64 → Result
    (Slice Std.U64)

opaque low.x86_64.bignum_emontredc_8n.bignum_emontredc_8n_unchecked
  :
  Slice Std.U64 → Slice Std.U64 → Std.U64 → Result (Std.U64 × (Slice
    Std.U64))

opaque low.x86_64.bignum_kmul_16_32.bignum_kmul_16_32_unchecked
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Array Std.U64 32#usize
    → Result ((Slice Std.U64) × (Array Std.U64 32#usize))

opaque low.x86_64.bignum_kmul_32_64.bignum_kmul_32_64_unchecked
  :
  Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Array Std.U64 96#usize
    → Result ((Slice Std.U64) × (Array Std.U64 96#usize))

opaque low.x86_64.bignum_ksqr_16_32.bignum_ksqr_16_32_unchecked
  :
  Slice Std.U64 → Slice Std.U64 → Array Std.U64 24#usize → Result ((Slice
    Std.U64) × (Array Std.U64 24#usize))

opaque low.x86_64.bignum_ksqr_32_64.bignum_ksqr_32_64_unchecked
  :
  Slice Std.U64 → Slice Std.U64 → Array Std.U64 72#usize → Result ((Slice
    Std.U64) × (Array Std.U64 72#usize))

opaque low.x86_64.bignum_montredc.bignum_montredc_unchecked
  : Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Std.U64 → Result (Slice Std.U64)

opaque low.x86_64.bignum_mul.bignum_mul_unchecked
  : Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result (Slice Std.U64)

opaque low.x86_64.bignum_add.bignum_add
  : Slice Std.U64 → Slice Std.U64 → Slice Std.U64 → Result (Std.U64 × (Slice Std.U64))

opaque low.x86_64.bignum_digitsize.bignum_digitsize
  : Slice Std.U64 → Result Std.Usize

/-! aws-lc's Montgomery products. Aeneas translates the wrappers that check each call's lengths and width. -/

opaque low.x86_64.mont.nohw_call (z x y m : Slice Std.U64) (n0 : Std.U64) : Result (Slice Std.U64)
opaque low.x86_64.mont.mul4x_call (z x y m : Slice Std.U64) (n0 : Std.U64) : Result (Slice Std.U64)
opaque low.x86_64.mont.mulx4x_call (z x y m : Slice Std.U64) (n0 : Std.U64)
    (t : low.x86_64.cpu.HaveBmi2Adx) : Result (Slice Std.U64)
opaque low.x86_64.mont.sqr8x_call (z x m : Slice Std.U64) (n0 : Std.U64) : Result (Slice Std.U64)
opaque low.x86_64.mont.sqrx8x_call (z x m : Slice Std.U64) (n0 : Std.U64)
    (t : low.x86_64.cpu.HaveBmi2Adx) : Result (Slice Std.U64)

opaque low.x86_64.cpu.HaveBmi1Bmi2Adx.check
  : Result (Option low.x86_64.cpu.HaveBmi1Bmi2Adx)

opaque low.x86_64.mont_exp.power5_call (z : Slice Std.U64) (table : Slice low.x86_64.mont_exp.Row)
    (m : Slice Std.U64) (n0 i : Std.U64) : Result (Slice Std.U64)
opaque low.x86_64.mont_exp.powerx5_call (z : Slice Std.U64) (table : Slice low.x86_64.mont_exp.Row)
    (m : Slice Std.U64) (n0 i : Std.U64) (t : low.x86_64.cpu.HaveBmi1Bmi2Adx) : Result (Slice Std.U64)

namespace rsa.low.x86_64.rsaz

abbrev Red := Std.Array Std.U64 40#usize
abbrev Norm := Std.Array Std.U64 16#usize

opaque norm2red : low.x86_64.cpu.HaveAvx2 → Red → Norm → Result Red
opaque red2norm : low.x86_64.cpu.HaveAvx2 → Norm → Red → Result Norm
opaque scatter : low.x86_64.cpu.HaveAvx2 → Table → Red → Std.U32 → Result Table
opaque gather : low.x86_64.cpu.HaveAvx2 → Red → Table → Std.U32 → Result Red

opaque mul_call : low.x86_64.cpu.HaveAvx2 → Red → Red → Red → Red → Std.U64 → Result Red
opaque mul_by_call : low.x86_64.cpu.HaveAvx2 → Red → Red → Red → Std.U64 → Result Red
opaque mul_self_call : low.x86_64.cpu.HaveAvx2 → Red → Red → Std.U64 → Result Red
opaque sqr_call : low.x86_64.cpu.HaveAvx2 → Red → Red → Red → Std.U64 → Std.I32 → Result Red
opaque sqr_by_call : low.x86_64.cpu.HaveAvx2 → Red → Red → Std.U64 → Std.I32 → Result Red

end rsa.low.x86_64.rsaz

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

/-- An RSA private key's components `Rind.Der` decoded, as this translation's
result: the same slices. -/
def privateComponentsOfDer :
    core.result.Result rind.der.high.rsa.Components rind.der.error.Error →
    core.result.Result high.rsa.Components error.Error
  | .Ok c => .Ok ⟨c.n, c.e, c.d, c.p, c.q, c.dp, c.dq, c.qi⟩
  | .Err e => .Err (errOfDer e)

/-- `rsa::private_components`, `Rind.Der`'s. -/
def high.rsa.private_components (der : Slice Std.U8) :
    Result (core.result.Result high.rsa.Components error.Error) := do
  let r ← rind.der.high.rsa.private_components der
  ok (privateComponentsOfDer r)

/-- `rsa::pkcs8_private_components`, `Rind.Der`'s. -/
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

end rind.x86_64
