module
public import RindIsa.X86_64.AesCtr
public import RindIsa.X86_64.AesNi
public import RindIsa.X86_64Proven
@[expose] public section

namespace Rind.X86_64

def functions.AesNi : List Proven :=
  [{ path := "rind::low::x86_64::aes::aes128_encrypt_asm", prog := AesNi.encrypt 10, ret := plainRet, statics := [] },
   { path := "rind::low::x86_64::aes::aes192_encrypt_asm", prog := AesNi.encrypt 12, ret := plainRet, statics := [] },
   { path := "rind::low::x86_64::aes::aes256_encrypt_asm", prog := AesNi.encrypt 14, ret := plainRet, statics := [] },
   { path := "rind::low::x86_64::aes::aes128_encrypt_words_asm", prog := AesNi.encryptWords 10, ret := plainRet, statics := [] },
   { path := "rind::low::x86_64::aes::aes192_encrypt_words_asm", prog := AesNi.encryptWords 12, ret := plainRet, statics := [] },
   { path := "rind::low::x86_64::aes::aes256_encrypt_words_asm", prog := AesNi.encryptWords 14, ret := plainRet, statics := [] },
   { path := "rind::low::x86_64::aes::aes128_encrypt_low_asm", prog := AesNi.encryptLow 10, ret := plainRet, statics := [] },
   { path := "rind::low::x86_64::aes::aes256_encrypt_low_asm", prog := AesNi.encryptLow 14, ret := plainRet, statics := [] },
   { path := "rind::low::x86_64::aes_ctr::xor_ctr8_asm", prog := AesCtr.prog 8, ret := plainRet, statics := [] }]

def blocks.AesNi : List (String × VG.Prog isa) :=
  [("rind::low::x86_64::aes::aes128_expand", AesNi.expand128),
   ("rind::low::x86_64::aes::aes128_decrypt", AesNi.decrypt 10),
   ("rind::low::x86_64::aes::aes128_invert", AesNi.invert 10),
   ("rind::low::x86_64::aes::aes192_expand", AesNi.expand192),
   ("rind::low::x86_64::aes::aes192_decrypt", AesNi.decrypt 12),
   ("rind::low::x86_64::aes::aes192_invert", AesNi.invert 12),
   ("rind::low::x86_64::aes::aes256_expand", AesNi.expand256),
   ("rind::low::x86_64::aes::aes256_decrypt", AesNi.decrypt 14),
   ("rind::low::x86_64::aes::aes256_invert", AesNi.invert 14),
   ("rind::low::x86_64::aes_ctr::xor_ctr3", AesCtr.prog 3),
   ("rind::low::x86_64::aes_ctr::xor_ctr5", AesCtr.prog 5)]

end Rind.X86_64
