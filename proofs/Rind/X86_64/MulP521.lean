module
public import Rind.X86_64.HolRewrite
public import RindIsa.X86_64.MulP521
@[expose] public section

namespace rind.x86_64

open VG (Addr)
open Rind.X86_64.MulP521 (original rewritten)
open Rind.X86_64.Peephole

set_option maxRecDepth 4096 in
theorem bignum_mul_p521_bisim : Bisim original rewritten :=
  sound [shrd Rind.X86_64.MulP521.scratch] _ _ (by decide +kernel)

namespace MulP521

/-- Public parameters of BIGNUM_MUL_P521_SUBROUTINE_SAFE. -/
structure Args where
  z : Addr
  x : Addr
  y : Addr
  pc : Addr
  sp : Addr
  ret : Addr

set_option maxRecDepth 4096 in
/-- The original subroutine, including ENDBR64 and the final RET. -/
opaque image : { bytes : List Nat //
    Rind.X86_64.function original Rind.X86_64.plainRet = some (bytes, []) ∧
    bytes.length ≤ 2^64 } :=
  ⟨((Rind.X86_64.function original Rind.X86_64.plainRet).get (by decide +kernel)).1,
    rfl, by decide +kernel⟩

def spec : HolRewrite.Spec Args where
  original := original
  image := image
  pc := Args.pc
  sp := Args.sp
  ret := Args.ret
  frameBytes := 112
  readCount := 2
  writeCount := 1
  reads a := #v[⟨a.x, 72⟩, ⟨a.y, 72⟩]
  writes a := #v[⟨a.z, 72⟩]
  registers a reg := reg .rdi = a.z ∧ reg .rsi = a.x ∧ reg .rdx = a.y
  result _ inputs outputs :=
    let p := 2^521 - 1
    inputs[0] < p → inputs[1] < p → outputs[0] = inputs[0] * inputs[1] % p
  safe := true

abbrev Contract := HolRewrite.Contract spec

end MulP521

/-- s2n-bignum x86/proofs/bignum_mul_p521.ml, lines 829 and 996. -/
axiom bignum_mul_p521_hol : HolRewrite.HolMachine MulP521.spec

/-- Trusted cross-model correspondence. Cosimulation tests individual
instructions against the CPU, leaving this projection of runs trusted. -/
axiom bignum_mul_p521_models : HolRewrite.Corresponds MulP521.spec bignum_mul_p521_hol

/-- The rewritten block meets the same ABI, arithmetic and leakage contract. -/
theorem bignum_mul_p521_verified : MulP521.Contract rewritten :=
  HolRewrite.transfer _ bignum_mul_p521_hol rfl bignum_mul_p521_models bignum_mul_p521_bisim

end rind.x86_64
