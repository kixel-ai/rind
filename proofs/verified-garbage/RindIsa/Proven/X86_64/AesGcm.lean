module
public import RindIsa.X86_64.AesGcmAvx2
public import RindIsa.X86_64.AesGcmAvx512
public import RindIsa.X86_64.GcmInitAvx2
public import RindIsa.X86_64.GcmInitAvx512
public import RindIsa.X86_64Proven
@[expose] public section

namespace Rind.X86_64

def functions.AesGcm : List Proven :=
  [{ path := "rind::low::x86_64::aes_gcm_vaes::gcm_init_vpclmulqdq_avx2", prog := GcmInitAvx2.prog,
     ret := plainRet,
     statics := [(GcmInitAvx2.carryName, "rind::low::x86_64::aes_gcm_vaes::AVX2_GFPOLY_AND_INTERNAL_CARRYBIT",
         GcmInitAvx2.carry),
       (GcmInitAvx2.gfpolyName, "rind::low::x86_64::aes_gcm_vaes::AVX2_GFPOLY", GcmInitAvx2.gfpoly)] },
   { path := "rind::low::x86_64::aes_gcm_vaes::gcm_init_vpclmulqdq_avx512", prog := GcmInitAvx512.prog,
     ret := plainRet,
     statics := [(GcmInitAvx512.carryName, "rind::low::x86_64::aes_gcm_vaes::AVX512_GFPOLY_AND_INTERNAL_CARRYBIT",
         GcmInitAvx512.carry),
       (GcmInitAvx512.gfpolyName, "rind::low::x86_64::aes_gcm_vaes::AVX512_GFPOLY", GcmInitAvx512.gfpoly)] },
   { path := "rind::low::x86_64::aes_gcm_vaes::aes_gcm_enc_update_vaes_avx2", prog := AesGcmAvx2.encUpdate,
     ret := plainRet, statics := AesGcmAvx2.statics },
   { path := "rind::low::x86_64::aes_gcm_vaes::aes_gcm_dec_update_vaes_avx2", prog := AesGcmAvx2.decUpdate,
     ret := plainRet, statics := AesGcmAvx2.statics },
   { path := "rind::low::x86_64::aes_gcm_vaes::aes_gcm_enc_update_vaes_avx512", prog := AesGcmAvx512.encUpdate,
     ret := plainRet, statics := AesGcmAvx512.statics },
   { path := "rind::low::x86_64::aes_gcm_vaes::aes_gcm_dec_update_vaes_avx512", prog := AesGcmAvx512.decUpdate,
     ret := plainRet, statics := AesGcmAvx512.statics },
   { path := "rind::low::x86_64::aes_gcm_vaes::gcm_hash_update_avx512", prog := AesGcmAvx512.hashUpdate,
     ret := plainRet, statics := AesGcmAvx512.statics.take 2 }]

end Rind.X86_64
