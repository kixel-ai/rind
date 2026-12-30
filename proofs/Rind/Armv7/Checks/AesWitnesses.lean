module
import Rind.Armv7.AesScheduleWitnesses
import Rind.Armv7.AesWitnesses
import Rind.Armv7.WitnessMarks
import all Rind.Armv7.AesHw
import all Rind.Armv7.FunsExternal
import all Rind.FunsExternal

open rind.armv7

#check_witness rind.armv7.aes_key_new_spec using rind.armv7.witness.schedule.new
#check_witness rind.armv7.aes_dec_key_new_spec using rind.armv7.witness.schedule.decNew
#check_witness rind.armv7.aes_key_encrypt_block_spec using rind.armv7.witness.schedule.encrypt
#check_witness rind.armv7.aes_dec_key_decrypt_block_spec using rind.armv7.witness.schedule.decrypt
#check_witness rind.armv7.aes_key_ctr32_spec using rind.armv7.witness.schedule.ctr32
#check_witness rind.armv7.aes_key_cbc_encrypt_spec using rind.armv7.witness.schedule.cbcEncrypt
#check_witness rind.armv7.aes_dec_key_cbc_decrypt_spec using rind.armv7.witness.schedule.cbcDecrypt
#check_witness rind.armv7.neon_ghashFor using rind.armv7.witness.aes.neonGhash
  with [gcm_init_neon_spec_generated]
#check_witness rind.armv7.neon_new_ghashFor using rind.armv7.witness.aes.neonNewGhash
#check_witness rind.armv7.neon_key_new_spec using rind.armv7.witness.aes.neonNew
#check_witness rind.armv7.neon_encrypt_block_spec using rind.armv7.witness.aes.neonEncrypt
  with [vpaes_encrypt_key_to_bsaes_generated, vpaes_set_encrypt_key_128_generated,
    vpaes_set_encrypt_key_192_generated, vpaes_set_encrypt_key_256_generated]
#check_witness rind.armv7.neon_ctr32_bsaes_spec using rind.armv7.witness.aes.bsaesCtr
  with [vpaes_encrypt_key_to_bsaes_generated, vpaes_set_encrypt_key_128_generated,
    vpaes_set_encrypt_key_192_generated, vpaes_set_encrypt_key_256_generated]
#check_witness rind.armv7.neon_ctr32_vpaes_spec using rind.armv7.witness.aes.vpaesCtr
  with [vpaes_encrypt_key_to_bsaes_generated, vpaes_set_encrypt_key_128_generated,
    vpaes_set_encrypt_key_192_generated, vpaes_set_encrypt_key_256_generated]
#check_witness rind.armv7.aesFipsCipher_eq using rind.armv7.witness.aes.fipsCipher
#check_witness rind.armv7.fipsKeyExpansion_eq using rind.armv7.witness.aes.keyExpansion
#check_witness rind.armv7.neon_key_new_vale using rind.armv7.witness.aes.neonNewVale
#check_witness rind.armv7.neon_encrypt_block_vale using rind.armv7.witness.aes.neonEncryptVale
  with [vpaes_encrypt_key_to_bsaes_generated, vpaes_set_encrypt_key_128_generated,
    vpaes_set_encrypt_key_192_generated, vpaes_set_encrypt_key_256_generated]
#check_witness rind.armv7.neon_ctr32_bsaes_vale using rind.armv7.witness.aes.bsaesCtrVale
  with [vpaes_encrypt_key_to_bsaes_generated, vpaes_set_encrypt_key_128_generated,
    vpaes_set_encrypt_key_192_generated, vpaes_set_encrypt_key_256_generated]
#check_witness rind.armv7.neon_ctr32_vpaes_vale using rind.armv7.witness.aes.vpaesCtrVale
  with [vpaes_encrypt_key_to_bsaes_generated, vpaes_set_encrypt_key_128_generated,
    vpaes_set_encrypt_key_192_generated, vpaes_set_encrypt_key_256_generated]
#check_witness rind.armv7.aesFipsDecKeys_eq using rind.armv7.witness.aes.fipsDecKeys
#check_witness rind.armv7.neon_dec_key_new_spec using rind.armv7.witness.aes.neonNew
#check_witness rind.armv7.neon_decrypt_block_spec using rind.armv7.witness.aes.neonDecrypt
  with [vpaes_decrypt_key_to_bsaes_generated, vpaes_set_decrypt_key_128_generated,
    vpaes_set_decrypt_key_192_generated, vpaes_set_decrypt_key_256_generated]
#check_witness rind.armv7.neon_cbc_decrypt_bsaes_spec using rind.armv7.witness.aes.bsaesCbc
  with [vpaes_decrypt_key_to_bsaes_generated, vpaes_set_decrypt_key_128_generated,
    vpaes_set_decrypt_key_192_generated, vpaes_set_decrypt_key_256_generated]
#check_witness rind.armv7.neon_dec_key_new_vale using rind.armv7.witness.aes.neonNewVale
#check_witness rind.armv7.neon_decrypt_block_vale using rind.armv7.witness.aes.neonDecryptVale
  with [vpaes_decrypt_key_to_bsaes_generated, vpaes_set_decrypt_key_128_generated,
    vpaes_set_decrypt_key_192_generated, vpaes_set_decrypt_key_256_generated]
#check_witness rind.armv7.neon_cbc_decrypt_bsaes_vale using rind.armv7.witness.aes.bsaesCbcVale
  with [vpaes_decrypt_key_to_bsaes_generated, vpaes_set_decrypt_key_128_generated,
    vpaes_set_decrypt_key_192_generated, vpaes_set_decrypt_key_256_generated]
#check_witness rind.armv7.bsaes_blocks_spec using rind.armv7.witness.aes.batchSize
#check_witness rind.armv7.vpaes_add32_spec using rind.armv7.witness.aes.add32
#check_witness rind.armv7.neon_ctr32_vale using rind.armv7.witness.aes.vpaesCtrVale
  with [vpaes_encrypt_key_to_bsaes_generated, vpaes_set_encrypt_key_128_generated,
    vpaes_set_encrypt_key_192_generated, vpaes_set_encrypt_key_256_generated]
#check_witness rind.armv7.neon_partsFor using rind.armv7.witness.aes.neonParts
  with [gcm_ghash_neon_spec_generated, gcm_init_neon_spec_generated, vpaes_encrypt_key_to_bsaes_generated,
    vpaes_set_encrypt_key_128_generated, vpaes_set_encrypt_key_192_generated, vpaes_set_encrypt_key_256_generated]
#check_witness rind.armv7.neon_new_spec using rind.armv7.witness.aes.neonNewVale
#check_witness rind.armv7.aes_hw_key_new_spec using rind.armv7.witness.aes.hwNew
#check_witness rind.armv7.aes_hw_encrypt_block_spec using rind.armv7.witness.aes.hwEncrypt
#check_witness rind.armv7.aes_hw_ctr32_spec using rind.armv7.witness.aes.hwCtr
#check_witness rind.armv7.aes_hw_dec_key_new_spec using rind.armv7.witness.aes.hwNew
#check_witness rind.armv7.aes_hw_decrypt_block_spec using rind.armv7.witness.aes.hwDecrypt
#check_witness rind.armv7.aes_hw_cbc_encrypt_spec using rind.armv7.witness.aes.hwCbcEncrypt
#check_witness rind.armv7.aes_hw_cbc_decrypt_spec using rind.armv7.witness.aes.hwCbcDecrypt
#check_witness rind.armv7.aesv8Encrypt_eq using rind.armv7.witness.aes.rounds
#check_witness rind.armv7.aesv8KeySchedule_eq using rind.armv7.witness.aes.keyExpansion
#check_witness rind.armv7.aesv8Decrypt_eq using rind.armv7.witness.aes.rounds
#check_witness rind.armv7.aesv8DecKeySchedule_eq using rind.armv7.witness.aes.keyExpansion
#check_witness rind.armv7.aesv8Decrypt_schedule_eq using rind.armv7.witness.aes.decryptSchedule
#check_witness rind.armv7.aesCtr32Block_rev using rind.armv7.witness.aes.ctrBlock
#check_witness rind.armv7.aes_hw_key_new_vale using rind.armv7.witness.aes.hwNewVale
#check_witness rind.armv7.aes_hw_encrypt_block_vale using rind.armv7.witness.aes.hwEncryptVale
  with [aes_hw_key_new_spec_generated, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.aes_hw_ctr32_vale using rind.armv7.witness.aes.hwCtrVale
  with [aes_hw_key_new_spec_generated, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.arm_partsFor using rind.armv7.witness.aes.armParts
  with [aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
    gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated, rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
    rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6, rind.armv7.join_hi._native.bv_decide.ax_1_5,
    rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.hw_ghashFor using rind.armv7.witness.aes.hwGhash
  with [gcm_init_v8_spec_generated]
#check_witness rind.armv7.hw_partsFor using rind.armv7.witness.aes.hwParts
  with [aes_hw_key_new_spec_generated, gcm_init_v8_spec_generated, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.hw_new_spec using rind.armv7.witness.aes.hwNewVale
#check_witness rind.armv7.aes_new using rind.armv7.witness.aes.newKey
#check_witness rind.armv7.aes_encrypt_block using rind.armv7.witness.aes.cipherBlock
  with [aes_hw_key_new_spec_generated, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.aes_header_new using rind.armv7.witness.aes.headerNew
#check_witness rind.armv7.aes_header_mask using rind.armv7.witness.aes.headerMask
  with [aes_hw_key_new_spec_generated, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.mode_key_new using rind.armv7.witness.aes.modeNew
#check_witness rind.armv7.mode_dec_key_new using rind.armv7.witness.aes.modeNew
#check_witness rind.armv7.expand_dec_key_spec using rind.armv7.witness.aes.expandDec
#check_witness rind.armv7.mode_decrypt_block using rind.armv7.witness.aes.modeDecrypt
  with [aes_hw_dec_key_new_spec_generated, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.aes_hw_dec_key_new_vale using rind.armv7.witness.aes.hwNewVale
#check_witness rind.armv7.aes_hw_decrypt_block_vale using rind.armv7.witness.aes.hwDecryptVale
  with [aes_hw_dec_key_new_spec_generated, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.ctr_blocks_spec using rind.armv7.witness.aes.ctrBlocks
  with [aes_hw_ctr32_spec_generated, aes_hw_key_new_spec_generated,
    rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.aes_ctr_apply_spec using rind.armv7.witness.aes.ctr
  with [aes_hw_key_new_spec_generated, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.neon_cbc_encrypt_vale using rind.armv7.witness.aes.neonCbcEncrypt
  with [vpaes_encrypt_key_to_bsaes_generated, vpaes_set_encrypt_key_128_generated,
    vpaes_set_encrypt_key_192_generated, vpaes_set_encrypt_key_256_generated]
#check_witness rind.armv7.aes_cbc_encrypt_spec using rind.armv7.witness.aes.cbcEncrypt
  with [aes_hw_key_new_spec_generated, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.neon_cbc_decrypt_vale using rind.armv7.witness.aes.neonCbcDecrypt
  with [vpaes_decrypt_key_to_bsaes_generated, vpaes_set_decrypt_key_128_generated,
    vpaes_set_decrypt_key_192_generated, vpaes_set_decrypt_key_256_generated]
#check_witness rind.armv7.aes_cbc_decrypt_spec using rind.armv7.witness.aes.cbcDecrypt
  with [aes_hw_dec_key_new_spec_generated, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.aes_ctr_new_spec using rind.armv7.witness.aes.ctrNew
#check_witness rind.armv7.aes_ctr_apply_keystream_spec using rind.armv7.witness.aes.ctrApi
  with [aes_hw_key_new_spec_generated, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.aes_ctr_stream using rind.armv7.witness.aes.ctrStream
  with [aes_hw_key_new_spec_generated, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.aes_ctr_stream_apply_spec using rind.armv7.witness.aes.ctrStreamApply
  with [aes_hw_key_new_spec_generated, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.aes_ctr_stream_wiped using rind.armv7.witness.ctrStreamWiped
#check_witness rind.armv7.aes_ctr128_apply_keystream_spec using rind.armv7.witness.aes.ctr128Api
  with [aes_hw_key_new_spec_generated, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.aes_cbc_encrypting_key_new_spec using rind.armv7.witness.aes.cbcNew
#check_witness rind.armv7.aes_cbc_decrypting_key_new_spec using rind.armv7.witness.aes.cbcNew
#check_witness rind.armv7.aes_cbc_encrypt_blocks_spec using rind.armv7.witness.aes.cbcEncryptBlocks
  with [aes_hw_key_new_spec_generated, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.aes_cbc_encrypt_vec_spec using rind.armv7.witness.aes.cbcEncryptVec
  with [aes_hw_key_new_spec_generated, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.aes_cbc_decrypt_blocks_spec using rind.armv7.witness.aes.cbcDecryptBlocks
  with [aes_hw_dec_key_new_spec_generated, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.aes_cbc_decrypting_key_decrypt_spec using rind.armv7.witness.aes.cbcDecryptBlocks
  with [aes_hw_dec_key_new_spec_generated, rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5, rind.armv7.join_lo._native.bv_decide.ax_1_5]
