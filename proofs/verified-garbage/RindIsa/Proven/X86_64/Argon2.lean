module
public import RindIsa.X86_64.Argon2Avx2
public import RindIsa.X86_64.Argon2Avx512
public import RindIsa.X86_64.Argon2Ssse3
public import RindIsa.X86_64Proven
@[expose] public section

namespace Rind.X86_64

def functions.Argon2 : List Proven :=
  [{ path := "rind::low::x86_64::argon2::compress_avx2_asm", prog := Argon2Avx2.prog,
     ret := plainRet, statics := [(Argon2Avx2.rot24Name, "rind::low::x86_64::argon2::ROT24", Argon2Avx2.rot24),
       (Argon2Avx2.rot16Name, "rind::low::x86_64::argon2::ROT16", Argon2Avx2.rot16)] },
   { path := "rind::low::x86_64::argon2_avx512::compress_avx512_asm", prog := Argon2Avx512.prog,
     ret := plainRet, statics := [] },
   { path := "rind::low::x86_64::argon2_ssse3::compress_ssse3_asm", prog := Argon2Ssse3.prog,
     ret := plainRet, statics := [(Argon2Avx2.rot24Name, "rind::low::x86_64::argon2::ROT24", Argon2Avx2.rot24),
       (Argon2Avx2.rot16Name, "rind::low::x86_64::argon2::ROT16", Argon2Avx2.rot16)] }]

end Rind.X86_64
