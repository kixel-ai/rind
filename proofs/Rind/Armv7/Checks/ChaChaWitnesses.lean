module
import Rind.Armv7.AeadWitnesses
import Rind.Armv7.ChaChaCipherWitnesses
import Rind.Armv7.ChaCha20StreamApi
import Rind.Armv7.ChaChaWitnesses
import Rind.Armv7.WitnessMarks
import Rind.BvWitness
import all Rind.Armv7.AesHw
import all Rind.Armv7.FunsExternal
import all Rind.Armv7.HaclPoly1305Block
import all Rind.Armv7.Poly1305Bytes
import all Rind.Armv7.Poly1305Key
import all Rind.FunsExternal

open rind.armv7

#check_witness rind.armv7.chacha20_apply_keystream using rind.armv7.witness.chachaCipherApi
#check_witness rind.armv7.chacha20_stream using rind.armv7.witness.chachaStream
#check_witness rind.armv7.chacha20_stream_apply_spec using rind.armv7.witness.chachaStreamApply
#check_witness rind.armv7.chacha20_stream_wiped using rind.armv7.witness.chachaStreamWiped
#check_witness rind.armv7.chacha20_new using rind.armv7.witness.chachaKey
#check_witness rind.armv7.chacha20_mask using rind.armv7.witness.mask
#check_witness rind.armv7.chacha.ctr32_spec using rind.armv7.witness.chachaCtr32
#check_witness rind.armv7.chacha.cipher_spec using rind.armv7.witness.chachaCipher
#check_witness rind.armv7.chacha.cipher_otk_spec using rind.armv7.witness.chachaCipherOtk
#check_witness rind.armv7.hacl.mac_after_blocks using rind.armv7.witness.polyMacAfterBlocks
#check_witness rind.armv7.x25519_shared_secret using rind.armv7.witness.bytes32
#check_witness rind.armv7.aes_gcm_new_spec using rind.armv7.witness.aesGcmNewSpec
#check_witness rind.armv7.aes_gcm_encrypt_spec using rind.armv7.witness.aesGcmEncrypt
  with [aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
    gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated, rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
    rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6, rind.armv7.join_hi._native.bv_decide.ax_1_5,
    rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.aes_gcm_decrypt_spec using rind.armv7.witness.aesGcmDecrypt
  with [aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
    gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated, rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
    rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6, rind.armv7.join_hi._native.bv_decide.ax_1_5,
    rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.aes_gcm_encrypt_any_spec using rind.armv7.witness.aesGcmEncryptAny
  with [aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
    gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated, rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
    rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6, rind.armv7.join_hi._native.bv_decide.ax_1_5,
    rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.aes_gcm_decrypt_any_spec using rind.armv7.witness.aesGcmDecryptAny
  with [aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
    gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated, rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
    rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6, rind.armv7.join_hi._native.bv_decide.ax_1_5,
    rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.aes_gcm_new using rind.armv7.witness.aesGcmNew
#check_witness rind.armv7.aes_gcm_sealer using rind.armv7.witness.aesGcmSealer
#check_witness rind.armv7.aes_gcm_seal using rind.armv7.witness.aesGcmSeal
  with [aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
    gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated, rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
    rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6, rind.armv7.join_hi._native.bv_decide.ax_1_5,
    rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.aes_gcm_seal_append_tag using rind.armv7.witness.aesGcmAppend
  with [aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
    gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated, rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
    rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6, rind.armv7.join_hi._native.bv_decide.ax_1_5,
    rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.aes_gcm_seal_append_tag_vec using rind.armv7.witness.aesGcmAppendVec
  with [aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
    gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated, rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
    rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6, rind.armv7.join_hi._native.bv_decide.ax_1_5,
    rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.aes_gcm_open_separate_tag using rind.armv7.witness.aesGcmOpenTag
  with [aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
    gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated, rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
    rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6, rind.armv7.join_hi._native.bv_decide.ax_1_5,
    rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.aes_gcm_open using rind.armv7.witness.aesGcmOpen
  with [aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
    gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated, rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
    rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6, rind.armv7.join_hi._native.bv_decide.ax_1_5,
    rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.gcm_key_new using rind.armv7.witness.gcmNew
#check_witness rind.armv7.gcm_key_seal using rind.armv7.witness.gcmSeal
  with [aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
    gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated, rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
    rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6, rind.armv7.join_hi._native.bv_decide.ax_1_5,
    rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.gcm_key_seal_append_tag using rind.armv7.witness.gcmAppend
  with [aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
    gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated, rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
    rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6, rind.armv7.join_hi._native.bv_decide.ax_1_5,
    rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.gcm_key_open_separate_tag using rind.armv7.witness.gcmOpenTag
  with [aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
    gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated, rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
    rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6, rind.armv7.join_hi._native.bv_decide.ax_1_5,
    rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.gcm_key_open using rind.armv7.witness.gcmOpen
  with [aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
    gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated, rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
    rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6, rind.armv7.join_hi._native.bv_decide.ax_1_5,
    rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.poly1305.mac_spec using rind.armv7.witness.polyMac
#check_witness rind.armv7.hacl.new_spec using rind.armv7.witness.bytes32
#check_witness rind.armv7.hacl.add_bytes_spec using rind.armv7.witness.haclAdd
#check_witness rind.armv7.hacl.finish_spec using rind.armv7.witness.haclFinish
#check_witness rind.armv7.seals_aad using rind.armv7.witness.sealsAad
#check_witness rind.armv7.opens_aad using rind.armv7.witness.opensAad
#check_witness rind.armv7.chacha20_poly1305_new using rind.armv7.witness.chachaKey
#bv_witness rind.armv7.chacha20_poly1305_seal using rind.armv7.witness.chachaSeal
  with [chacha_neon_spec_generated, chacha_nohw_spec_generated, poly1305_addmulmod_spec_generated,
    poly1305_blocks_spec_generated, poly1305_square_spec_generated]
#bv_witness rind.armv7.chacha20_poly1305_seal_append_tag using rind.armv7.witness.chachaAppend
  with [chacha_neon_spec_generated, chacha_nohw_spec_generated, poly1305_addmulmod_spec_generated,
    poly1305_blocks_spec_generated, poly1305_square_spec_generated]
#bv_witness rind.armv7.chacha20_poly1305_seal_append_tag_vec using rind.armv7.witness.chachaAppendVec
  with [chacha_neon_spec_generated, chacha_nohw_spec_generated, poly1305_addmulmod_spec_generated,
    poly1305_blocks_spec_generated, poly1305_square_spec_generated]
#bv_witness rind.armv7.chacha20_poly1305_open_separate_tag using rind.armv7.witness.chachaOpenTag
  with [chacha_neon_spec_generated, chacha_nohw_spec_generated, ct_compare_16_spec_generated,
    ct_compare_bytes_spec_generated, poly1305_addmulmod_spec_generated, poly1305_blocks_spec_generated, poly1305_square_spec_generated]
#bv_witness rind.armv7.chacha20_poly1305_open using rind.armv7.witness.chachaOpen
  with [chacha_neon_spec_generated, chacha_nohw_spec_generated, ct_compare_16_spec_generated,
    ct_compare_bytes_spec_generated, poly1305_addmulmod_spec_generated, poly1305_blocks_spec_generated, poly1305_square_spec_generated]
#check_witness rind.armv7.hchacha20_spec using rind.armv7.witness.hChaCha
#check_witness rind.armv7.randomized_nonce_key_new using rind.armv7.witness.bytes32
#bv_witness rind.armv7.randomized_nonce_key_seal_append_tag using rind.armv7.witness.randomAppend
  with [chacha_neon_spec_generated, chacha_nohw_spec_generated, poly1305_addmulmod_spec_generated,
    poly1305_blocks_spec_generated, poly1305_square_spec_generated]
#bv_witness rind.armv7.randomized_nonce_key_seal_append_tag_vec using rind.armv7.witness.randomAppendVec
  with [chacha_neon_spec_generated, chacha_nohw_spec_generated, poly1305_addmulmod_spec_generated,
    poly1305_blocks_spec_generated, poly1305_square_spec_generated]
#bv_witness rind.armv7.randomized_nonce_key_seal_separate_tag using rind.armv7.witness.randomSealTag
  with [chacha_neon_spec_generated, chacha_nohw_spec_generated, poly1305_addmulmod_spec_generated,
    poly1305_blocks_spec_generated, poly1305_square_spec_generated]
#bv_witness rind.armv7.randomized_nonce_key_open using rind.armv7.witness.randomNonceOpen
  with [chacha_neon_spec_generated, chacha_nohw_spec_generated, ct_compare_16_spec_generated,
    ct_compare_bytes_spec_generated, poly1305_addmulmod_spec_generated, poly1305_blocks_spec_generated, poly1305_square_spec_generated]
#check_witness rind.armv7.chacha.apply_keystream_spec using rind.armv7.witness.keystream
#check_witness rind.armv7.aes_gcm_open_panic_free using rind.armv7.witness.aesGcmOpen
  with [aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
    gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated,
    rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
    rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5,
    rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.aes_gcm_open_separate_tag_panic_free using rind.armv7.witness.aesGcmOpenTag
  with [aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
    gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated,
    rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
    rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5,
    rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.gcm_key_open_panic_free using rind.armv7.witness.gcmOpen
  with [aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
    gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated,
    rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
    rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5,
    rind.armv7.join_lo._native.bv_decide.ax_1_5]
#check_witness rind.armv7.gcm_key_open_separate_tag_panic_free using rind.armv7.witness.gcmOpenTag
  with [aes_hw_ctr32_spec_generated, aes_hw_encrypt_block_spec_generated, aes_hw_key_new_spec_generated,
    gcm_ghash_v8_spec_generated, gcm_init_v8_spec_generated,
    rind.armv7.aesCtr32Block_rev._native.bv_decide.ax_1_7,
    rind.armv7.aesv8NextKey_eq._native.bv_decide.ax_1_6,
    rind.armv7.join_hi._native.bv_decide.ax_1_5,
    rind.armv7.join_lo._native.bv_decide.ax_1_5]
#bv_witness rind.armv7.chacha20_poly1305_open_panic_free using rind.armv7.witness.chachaOpen
  with [chacha_neon_spec_generated, chacha_nohw_spec_generated, ct_compare_16_spec_generated,
    ct_compare_bytes_spec_generated, poly1305_addmulmod_spec_generated, poly1305_blocks_spec_generated, poly1305_square_spec_generated]
#bv_witness rind.armv7.chacha20_poly1305_open_separate_tag_panic_free using rind.armv7.witness.chachaOpenTag
  with [chacha_neon_spec_generated, chacha_nohw_spec_generated, ct_compare_16_spec_generated,
    ct_compare_bytes_spec_generated, poly1305_addmulmod_spec_generated, poly1305_blocks_spec_generated, poly1305_square_spec_generated]
#bv_witness rind.armv7.randomized_nonce_key_open_panic_free using rind.armv7.witness.randomNonceOpen
  with [chacha_neon_spec_generated, chacha_nohw_spec_generated, ct_compare_16_spec_generated,
    ct_compare_bytes_spec_generated, poly1305_addmulmod_spec_generated, poly1305_blocks_spec_generated, poly1305_square_spec_generated]
