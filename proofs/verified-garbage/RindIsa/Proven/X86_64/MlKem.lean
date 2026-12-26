module
public import RindIsa.X86_64.MlKemCompress
public import RindIsa.X86_64.S2nMlKem
public import RindIsa.X86_64Proven
@[expose] public section

namespace Rind.X86_64

def functions.MlKem : List Proven :=
  [{ path := "rind::low::x86_64::mlkem_compress::mlkem_poly_compress_d4_avx2_asm",
     prog := MlKemCompress.d4, ret := plainRet, statics := [] },
   { path := "rind::low::x86_64::mlkem_compress::mlkem_poly_compress_d5_avx2_asm",
     prog := MlKemCompress.d5, ret := plainRet, statics := [] },
   { path := "rind::low::x86_64::mlkem_compress::mlkem_poly_compress_d10_avx2_asm",
     prog := MlKemCompress.d10, ret := plainRet, statics := [] },
   { path := "rind::low::x86_64::mlkem_compress::mlkem_poly_compress_d11_avx2_asm",
     prog := MlKemCompress.d11, ret := plainRet, statics := [] }]

def blocks.MlKem : List (String × VG.Prog isa) :=
  [("rind::low::x86_64::mlkem_ntt::mlkem_ntt", S2nMlKem.ntt),
   ("rind::low::x86_64::mlkem_intt::mlkem_intt", S2nMlKem.intt),
   ("rind::low::x86_64::mlkem_basemul_k2::mlkem_basemul_k2", S2nMlKem.baseMul 2),
   ("rind::low::x86_64::mlkem_basemul_k3::mlkem_basemul_k3", S2nMlKem.baseMul 3),
   ("rind::low::x86_64::mlkem_basemul_k4::mlkem_basemul_k4", S2nMlKem.baseMul 4),
   ("rind::low::x86_64::mlkem_mulcache_compute::mlkem_mulcache_compute", S2nMlKem.mulcache),
   ("rind::low::x86_64::mlkem_tomont::mlkem_tomont", S2nMlKem.toMont),
   ("rind::low::x86_64::mlkem_frombytes::mlkem_frombytes", S2nMlKem.fromBytes),
   ("rind::low::x86_64::mlkem_tobytes::mlkem_tobytes", S2nMlKem.toBytes),
   ("rind::low::x86_64::mlkem_unpack::mlkem_unpack", S2nMlKem.unpack)]

end Rind.X86_64
