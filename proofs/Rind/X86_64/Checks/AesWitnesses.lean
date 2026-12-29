module
import Rind.X86_64.AesWitnesses
import Rind.X86_64.KwWitnesses
import Rind.X86_64.Ssse3Witnesses
import Rind.X86_64.VgAesCtrCt
import Rind.X86_64.VgAesGcmCt
import Rind.X86_64.WitnessMarks
import all Rind.FunsExternal
import all Rind.X86_64.Aes.FunsExternal
import all Rind.X86_64.AesOps.FunsExternal
import all Rind.X86_64.FunsExternal
import all Rind.X86_64.GhashFold
import all Rind.X86_64.GhashNohw
import all Rind.X86_64.GhashSsse3Table
import all Rind.X86_64.GhashWide
import all Rind.X86_64.VpaesHelpers
import all Rind.X86_64.VpaesKeys
import all Rind.X86_64.VpaesRound

open rind.x86_64

#check_witness rind.x86_64.low.x86_64.aes_nohw.new_spec using rind.x86_64.witness.nohwNew
#check_witness rind.x86_64.low.x86_64.aes_nohw.KeyIs.encrypt using rind.x86_64.witness.nohwEncrypt
#check_witness rind.x86_64.low.x86_64.aes_nohw.KeyIs.decrypt using rind.x86_64.witness.nohwDecrypt
#check_witness rind.x86_64.low.x86_64.aes_nohw.KeyIs.cbc_encrypt using rind.x86_64.witness.nohwCbcEncrypt
#check_witness rind.x86_64.low.x86_64.aes_nohw.KeyIs.cbc_decrypt using rind.x86_64.witness.nohwCbcDecrypt
#check_witness rind.x86_64.nohw_ctr_apply_spec using rind.x86_64.witness.nohwCtr
#check_witness rind.x86_64.gcm_mul64_wide_spec using rind.x86_64.witness.gcmMulWide
#check_witness rind.x86_64.integer.table_new_spec using rind.x86_64.witness.integerTable
#check_witness rind.x86_64.integer.ghash_spec using rind.x86_64.witness.integerGhash
#check_witness rind.x86_64.ssse3.table_new_spec using rind.x86_64.witness.ssse3.table_new_spec
#check_witness rind.x86_64.ssse3.TableFor.rows using rind.x86_64.witness.ssse3.rows_spec with [
  rind.x86_64.ssse3.times_x_spec._native.bv_decide.ax_1_20,
  rind.x86_64.ssse3.xor_spec._native.bv_decide.ax_1_17]
#check_witness rind.x86_64.ssse3.product_spec using rind.x86_64.witness.ssse3.product_spec
#check_witness rind.x86_64.ssse3.ghash_spec using rind.x86_64.witness.ssse3.ghash_spec
#check_witness rind.x86_64.ssse3.new_hashes using rind.x86_64.witness.ssse3.new_hashes
#check_witness rind.x86_64.ssse3.hashes using rind.x86_64.witness.ssse3.hashes with [
  rind.x86_64.ssse3.times_x_spec._native.bv_decide.ax_1_20,
  rind.x86_64.ssse3.xor_spec._native.bv_decide.ax_1_17]
#check_witness Rind.X86_64.Vpaes.preheat_spec using rind.x86_64.witness.ssse3.preheat_spec
#check_witness Rind.X86_64.Vpaes.smear_spec using rind.x86_64.witness.ssse3.smear_spec
#check_witness Rind.X86_64.Vpaes.transform_spec using rind.x86_64.witness.ssse3.transform_spec
#check_witness Rind.X86_64.Vpaes.transform_encode using rind.x86_64.witness.ssse3.transform_encode
#check_witness Rind.X86_64.Vpaes.transform_decode using rind.x86_64.witness.ssse3.transform_decode
#check_witness Rind.X86_64.Vpaes.transform_inverse using rind.x86_64.witness.ssse3.transform_inverse
#check_witness Rind.X86_64.Vpaes.substitute_encode using rind.x86_64.witness.ssse3.substitute_encode
#check_witness Rind.X86_64.Vpaes.substitute_double using rind.x86_64.witness.ssse3.substitute_double
#check_witness Rind.X86_64.Vpaes.substitute_last using rind.x86_64.witness.ssse3.substitute_last
#check_witness Rind.X86_64.Vpaes.inverse_substitute using rind.x86_64.witness.ssse3.inverse_substitute
#check_witness Rind.X86_64.Vpaes.low_round_spec using rind.x86_64.witness.ssse3.low_round_spec
#check_witness Rind.X86_64.Vpaes.round_spec using rind.x86_64.witness.ssse3.round_spec
#check_witness Rind.X86_64.Vpaes.mangle_spec using rind.x86_64.witness.ssse3.mangle_spec
#check_witness Rind.X86_64.Vpaes.byte_permute using rind.x86_64.witness.ssse3.byte_permute
#check_witness Rind.X86_64.Vpaes.byte_forwardKey using rind.x86_64.witness.ssse3.byte_forwardKey
#check_witness Rind.X86_64.Vpaes.backwardKey_encode using rind.x86_64.witness.ssse3.backwardKey_encode
#check_witness Rind.X86_64.Vpaes.expand128 using rind.x86_64.witness.ssse3.expand128
#check_witness Rind.X86_64.Vpaes.expand192 using rind.x86_64.witness.ssse3.expand192
#check_witness Rind.X86_64.Vpaes.expand192_tail using rind.x86_64.witness.ssse3.expand192_tail
#check_witness Rind.X86_64.Vpaes.expand256_even using rind.x86_64.witness.ssse3.expand256_even
#check_witness Rind.X86_64.Vpaes.expand256_odd using rind.x86_64.witness.ssse3.expand256_odd
#check_witness Rind.X86_64.Vpaes.inverse_mask using rind.x86_64.witness.ssse3.inverse_mask
#check_witness Rind.X86_64.Vpaes.encrypt_result using rind.x86_64.witness.ssse3.encrypt_result
#check_witness Rind.X86_64.Vpaes.decrypt_result using rind.x86_64.witness.ssse3.decrypt_result
#check_witness Rind.X86_64.Vpaes.encrypt_core_spec using rind.x86_64.witness.ssse3.encrypt_core_spec
#check_witness Rind.X86_64.Vpaes.decrypt_core_spec using rind.x86_64.witness.ssse3.decrypt_core_spec
#check_witness Rind.X86_64.Vpaes.encrypt_core_2x_spec using rind.x86_64.witness.ssse3.encrypt_core_2x_spec
#check_witness Rind.X86_64.Vpaes.schedule_core_spec using rind.x86_64.witness.ssse3.schedule_core_spec
#check_witness Rind.X86_64.Vpaes.set_encrypt_key_spec using rind.x86_64.witness.ssse3.set_encrypt_key_spec
#check_witness Rind.X86_64.Vpaes.set_decrypt_key_spec using rind.x86_64.witness.ssse3.set_decrypt_key_spec
#check_witness Rind.X86_64.Vpaes.encrypt_spec using rind.x86_64.witness.ssse3.encrypt_spec
#check_witness Rind.X86_64.Vpaes.decrypt_spec using rind.x86_64.witness.ssse3.decrypt_spec
#check_witness Rind.X86_64.Vpaes.cbc_spec using rind.x86_64.witness.ssse3.cbc_spec
#check_witness Rind.X86_64.Vpaes.ctr_spec using rind.x86_64.witness.ssse3.ctr_spec
#check_witness rind.x86_64.vpaes.new_spec using rind.x86_64.witness.ssse3.new_spec
#check_witness rind.x86_64.vpaes.dec_new_spec using rind.x86_64.witness.ssse3.dec_new_spec
#check_witness rind.x86_64.vpaes.KeyIs.encrypt using rind.x86_64.witness.ssse3.encrypt with [
  Rind.X86_64.Vpaes.smear_eq._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.join192._native.bv_decide.ax_1_6,
  Rind.X86_64.Vpaes.smear_window._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_11,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.low_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.next_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.pre._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rcon_next._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rotate._native.bv_decide.ax_1_7]
#check_witness rind.x86_64.vpaes.DecKeyIs.decrypt using rind.x86_64.witness.ssse3.decrypt with [
  Rind.X86_64.Vpaes.smear_eq._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.join192._native.bv_decide.ax_1_6,
  Rind.X86_64.Vpaes.smear_window._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_11,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.low_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.next_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.pre._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rcon_next._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rotate._native.bv_decide.ax_1_7]
#check_witness rind.x86_64.vpaes.KeyIs.cbc_encrypt using rind.x86_64.witness.ssse3.cbc_encrypt with [
  Rind.X86_64.Vpaes.smear_eq._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.join192._native.bv_decide.ax_1_6,
  Rind.X86_64.Vpaes.smear_window._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_11,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.low_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.next_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.pre._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rcon_next._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rotate._native.bv_decide.ax_1_7]
#check_witness rind.x86_64.vpaes.DecKeyIs.cbc_decrypt using rind.x86_64.witness.ssse3.cbc_decrypt with [
  Rind.X86_64.Vpaes.smear_eq._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.join192._native.bv_decide.ax_1_6,
  Rind.X86_64.Vpaes.smear_window._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_11,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.low_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.next_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.pre._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rcon_next._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rotate._native.bv_decide.ax_1_7]
#check_witness rind.x86_64.vpaes.KeyIs.ctr32 using rind.x86_64.witness.ssse3.ctr32 with [
  Rind.X86_64.Vpaes.smear_eq._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.join192._native.bv_decide.ax_1_6,
  Rind.X86_64.Vpaes.smear_window._native.bv_decide.ax_1_10,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_11,
  Rind.X86_64.Vpaes.encodeWord_xor._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.low_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.next_eq._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.pre._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rcon_next._native.bv_decide.ax_1_5,
  Rind.X86_64.Vpaes.rotate._native.bv_decide.ax_1_7]
#check_witness rind.x86_64.composed_tagged_from using rind.x86_64.witness.composedTagged with [
  rind.x86_64.join_masked._native.bv_decide.ax_1_5,
  rind.x86_64.integer.join_halves._native.bv_decide.ax_1_5,
  rind.x86_64.integer.reduce_bv._native.bv_decide.ax_1_6,
  rind.x86_64.integer.xor_halves._native.bv_decide.ax_1_5,
  rind.x86_64.wide.distribute._native.bv_decide.ax_1_5,
  rind.x86_64.wide.extra_eq._native.bv_decide.ax_1_7,
  rind.x86_64.wide.mul_spec._native.bv_decide.ax_1_10,
  rind.x86_64.wide.mul_spec._native.bv_decide.ax_1_5]
#check_witness rind.x86_64.aes_new using rind.x86_64.witness.aesNew
#check_witness rind.x86_64.aes_encrypt_block using rind.x86_64.witness.aesEncrypt
#check_witness rind.x86_64.aes_header_new using rind.x86_64.witness.aesHeaderNew
#check_witness rind.x86_64.aes_header_mask using rind.x86_64.witness.aesHeaderMask
#check_witness rind.x86_64.kek_new_spec using rind.x86_64.witness.kekNew
#check_witness rind.x86_64.kek_wrap_spec using rind.x86_64.witness.kekWrap
#check_witness rind.x86_64.kek_unwrap_spec using rind.x86_64.witness.kekUnwrap
#check_witness rind.x86_64.kek_wrap_padded_spec using rind.x86_64.witness.kekWrapPadded
#check_witness rind.x86_64.kek_unwrap_padded_spec using rind.x86_64.witness.kekUnwrapPadded
#check_witness rind.x86_64.kek_wrap_key_spec using rind.x86_64.witness.kekWrapKey
#check_witness rind.x86_64.kek_unwrap_key_spec using rind.x86_64.witness.kekUnwrapKey
#check_witness rind.x86_64.expand_key_mode_spec using rind.x86_64.witness.aesModeNew
#check_witness rind.x86_64.dec_key_new_mode_spec using rind.x86_64.witness.aesModeDecNew
#check_witness rind.x86_64.aes_ctr_apply_spec using rind.x86_64.witness.aesCtr
#check_witness rind.x86_64.aes_cbc_encrypt_spec using rind.x86_64.witness.aesCbcEncrypt
#check_witness rind.x86_64.aes_cbc_decrypt_spec using rind.x86_64.witness.aesCbcDecrypt
#check_witness rind.x86_64.aes_ctr_new_spec using rind.x86_64.witness.aesCtrNew
#check_witness rind.x86_64.aes_ctr_apply_keystream_spec using rind.x86_64.witness.aesCtrApi
#check_witness rind.x86_64.vg_aes_ctr_vaes_ct using rind.x86_64.vg_aes_ctr_vaes_ct.witness
#check_witness rind.x86_64.aes_cbc_encrypting_key_new_spec using rind.x86_64.witness.aesCbcNew
#check_witness rind.x86_64.aes_cbc_decrypting_key_new_spec using rind.x86_64.witness.aesCbcDecNew
#check_witness rind.x86_64.aes_cbc_encrypt_blocks_spec using rind.x86_64.witness.aesCbcEncryptBlocks
#check_witness rind.x86_64.aes_cbc_decrypt_blocks_spec using rind.x86_64.witness.aesCbcDecryptBlocks
#check_witness rind.x86_64.aes_cbc_encrypt_vec_spec using rind.x86_64.witness.aesCbcEncryptVec
#check_witness rind.x86_64.aes_cbc_decrypting_key_decrypt_spec using rind.x86_64.witness.aesCbcDecryptApi
#check_witness rind.x86_64.ssse3.ghash_ct using rind.x86_64.witness.ssse3.ghash_ct
#check_witness rind.x86_64.ssse3.preheat_ct using rind.x86_64.witness.ssse3.preheat_ct
#check_witness rind.x86_64.ssse3.transform_ct using rind.x86_64.witness.ssse3.transform_ct
#check_witness rind.x86_64.ssse3.smear_ct using rind.x86_64.witness.ssse3.smear_ct
#check_witness rind.x86_64.ssse3.low_round_ct using rind.x86_64.witness.ssse3.low_round_ct
#check_witness rind.x86_64.ssse3.round_ct using rind.x86_64.witness.ssse3.round_ct
#check_witness rind.x86_64.ssse3.mangle_ct using rind.x86_64.witness.ssse3.mangle_ct
#check_witness rind.x86_64.ssse3.schedule_ct using rind.x86_64.witness.ssse3.schedule_ct
#check_witness rind.x86_64.ssse3.set_encrypt_key_ct using rind.x86_64.witness.ssse3.set_encrypt_key_ct
#check_witness rind.x86_64.ssse3.set_decrypt_key_ct using rind.x86_64.witness.ssse3.set_decrypt_key_ct
#check_witness rind.x86_64.ssse3.encrypt_core_ct using rind.x86_64.witness.ssse3.encrypt_core_ct
#check_witness rind.x86_64.ssse3.encrypt_core_2x_ct using rind.x86_64.witness.ssse3.encrypt_core_2x_ct
#check_witness rind.x86_64.ssse3.decrypt_core_ct using rind.x86_64.witness.ssse3.decrypt_core_ct
#check_witness rind.x86_64.ssse3.encrypt_ct using rind.x86_64.witness.ssse3.encrypt_ct
#check_witness rind.x86_64.ssse3.decrypt_ct using rind.x86_64.witness.ssse3.decrypt_ct
#check_witness rind.x86_64.ssse3.ctr_ct using rind.x86_64.witness.ssse3.ctr_ct
#check_witness rind.x86_64.ssse3.cbc_ct using rind.x86_64.witness.ssse3.cbc_ct
#check_witness rind.x86_64.vg_aes_gcm_prepare_vpclmul_avx512_ct using rind.x86_64.vg_aes_gcm_prepare_vpclmul_avx512_ct.witness
#check_witness rind.x86_64.vg_aes_gcm_seal_contiguous_prepared_vaes_vpclmul_avx512_ct using rind.x86_64.vg_aes_gcm_seal_contiguous_prepared_vaes_vpclmul_avx512_ct.witness
#check_witness rind.x86_64.vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_ct using rind.x86_64.vg_aes_gcm_open_prepared_vaes_vpclmul_avx512_ct.witness
#check_witness rind.x86_64.kek_unwrap_panic_free using rind.x86_64.witness.kekUnwrapKey
