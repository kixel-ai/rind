module
public import Rind.X86_64.Types
@[expose] public section
set_option linter.dupNamespace false

/-! The types the x86_64 RSA translation, `Rind.X86_64.Rsa.Funs`, leaves
opaque: the hash traits and contexts, random source, signature buffer, entry
guard, and shared CPU feature tokens come from the target's translation above;
the RSA-specific CPU feature tokens live here. -/

namespace rind.x86_64

/-- The accelerated power routine uses BMI1 as well as BMI2 and ADX. -/
opaque low.x86_64.cpu.HaveBmi1Bmi2Adx : Type

/-- The token proving the CPU has the AVX-512 IFMA, BMI2, and ADX that
pyca/verified-garbage's RSA routines need. -/
opaque low.x86_64.cpu.HaveAvx512ForRsa : Type

end rind.x86_64
