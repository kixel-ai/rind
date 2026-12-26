module
public import RindIsa.AArch64.AesBlock
public import RindIsa.AArch64Proven
@[expose] public section

namespace Rind.AArch64

def functions.Aes : List Proven :=
  [{ path := "rind::low::aarch64::aes::aes128_block_asm", prog := AesBlock.prog false 10, statics := [] },
   { path := "rind::low::aarch64::aes::aes128_block_dec_asm", prog := AesBlock.prog true 10, statics := [] },
   { path := "rind::low::aarch64::aes::aes192_block_asm", prog := AesBlock.prog false 12, statics := [] },
   { path := "rind::low::aarch64::aes::aes192_block_dec_asm", prog := AesBlock.prog true 12, statics := [] },
   { path := "rind::low::aarch64::aes::aes256_block_asm", prog := AesBlock.prog false 14, statics := [] },
   { path := "rind::low::aarch64::aes::aes256_block_dec_asm", prog := AesBlock.prog true 14, statics := [] },
   { path := "rind::low::aarch64::aes::aes128_expand_asm", prog := AesBlock.schedule128 false, statics := [] },
   { path := "rind::low::aarch64::aes::aes192_expand_asm", prog := AesBlock.schedule192 false, statics := [] },
   { path := "rind::low::aarch64::aes::aes256_expand_asm", prog := AesBlock.schedule256 false, statics := [] },
   { path := "rind::low::aarch64::aes::aes128_expand_inverse_asm", prog := AesBlock.schedule128 true, statics := [] },
   { path := "rind::low::aarch64::aes::aes192_expand_inverse_asm", prog := AesBlock.schedule192 true, statics := [] },
   { path := "rind::low::aarch64::aes::aes256_expand_inverse_asm", prog := AesBlock.schedule256 true, statics := [] },
   { path := "rind::low::aarch64::aes_ctr::aes128_ctr8_asm", prog := AesBlock.ctr8 10, statics := [] },
   { path := "rind::low::aarch64::aes_ctr::aes192_ctr8_asm", prog := AesBlock.ctr8 12, statics := [] },
   { path := "rind::low::aarch64::aes_ctr::aes256_ctr8_asm", prog := AesBlock.ctr8 14, statics := [] },
   { path := "rind::low::aarch64::aes_cbc::aes128_cbc_encrypt_asm", prog := AesBlock.cbcEnc 10, statics := [] },
   { path := "rind::low::aarch64::aes_cbc::aes192_cbc_encrypt_asm", prog := AesBlock.cbcEnc 12, statics := [] },
   { path := "rind::low::aarch64::aes_cbc::aes256_cbc_encrypt_asm", prog := AesBlock.cbcEnc 14, statics := [] },
   { path := "rind::low::aarch64::aes_cbc::aes128_cbc_decrypt_asm", prog := AesBlock.cbcDec 10, statics := [] },
   { path := "rind::low::aarch64::aes_cbc::aes192_cbc_decrypt_asm", prog := AesBlock.cbcDec 12, statics := [] },
   { path := "rind::low::aarch64::aes_cbc::aes256_cbc_decrypt_asm", prog := AesBlock.cbcDec 14, statics := [] }]

end Rind.AArch64
