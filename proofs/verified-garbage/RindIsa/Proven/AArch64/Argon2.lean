module
public import RindIsa.AArch64.Argon2
public import RindIsa.AArch64Proven
@[expose] public section

namespace Rind.AArch64

def functions.Argon2 : List Proven :=
  [{ path := "rind::low::aarch64::argon2::neon", prog := Argon2.prog false, statics := [] },
   { path := "rind::low::aarch64::argon2::sha3", prog := Argon2.prog true, statics := [] }]

end Rind.AArch64
