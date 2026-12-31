module
import Rind.Portable.AesModesWitnesses
import Rind.Portable.KwWitnesses
import Rind.Portable.WitnessMarks
import all Rind.FunsExternal
import all Rind.Portable.FunsExternal

#check_witness rind.portable.aes_key_new_spec using rind.portable.witness.schedule.new
#check_witness rind.portable.aes_dec_key_new_spec using rind.portable.witness.schedule.decNew
#check_witness rind.portable.aes_key_encrypt_block_spec using rind.portable.witness.schedule.encrypt
#check_witness rind.portable.aes_dec_key_decrypt_block_spec using rind.portable.witness.schedule.decrypt
#check_witness rind.portable.aes_key_ctr32_spec using rind.portable.witness.schedule.ctr32
#check_witness rind.portable.aes_key_cbc_encrypt_spec using rind.portable.witness.schedule.cbcEncrypt
#check_witness rind.portable.aes_dec_key_cbc_decrypt_spec using rind.portable.witness.schedule.cbcDecrypt
#check_witness rind.portable.aes.expand_key_mode_spec using rind.portable.aes.witness.expandKey
#check_witness rind.portable.aes.dec_key_new_mode_spec using rind.portable.aes.witness.decKeyNew
#check_witness rind.portable.aes.aes_new using rind.portable.aes.witness.aesNew
#check_witness rind.portable.aes.aes_encrypt_block using rind.portable.aes.witness.aesEncrypt
#check_witness rind.portable.aes.aes_ctr_apply_spec using rind.portable.aes.witness.ctrApply
#check_witness rind.portable.aes.aes_cbc_encrypt_spec using rind.portable.aes.witness.cbcEncrypt
#check_witness rind.portable.aes.aes_cbc_decrypt_spec using rind.portable.aes.witness.cbcDecrypt
#check_witness rind.portable.aes.aes_ctr_new_spec using rind.portable.aes.witness.ctrNew
#check_witness rind.portable.aes.aes_ctr_apply_keystream_spec using rind.portable.aes.witness.ctrApi
#check_witness rind.portable.aes.aes_ctr_stream using rind.portable.aes.witness.ctrStream
#check_witness rind.portable.aes.aes_ctr_stream_apply_spec using rind.portable.aes.witness.ctrStreamApply
#check_witness rind.portable.aes.aes_ctr_stream_wiped using rind.portable.aes.witness.ctrStreamWiped
#check_witness rind.portable.aes.aes_cbc_encrypting_key_new_spec using rind.portable.aes.witness.cbcEncNew
#check_witness rind.portable.aes.aes_cbc_decrypting_key_new_spec using rind.portable.aes.witness.cbcDecNew
#check_witness rind.portable.aes.aes_cbc_encrypt_blocks_spec using rind.portable.aes.witness.cbcEncryptBlocks
#check_witness rind.portable.aes.aes_cbc_decrypt_blocks_spec using rind.portable.aes.witness.cbcDecryptBlocks
#check_witness rind.portable.aes.aes_cbc_decrypting_key_decrypt_spec using rind.portable.aes.witness.cbcDecryptApi
#check_witness rind.portable.aes.aes_cbc_encrypt_vec_spec using rind.portable.aes.witness.cbcEncryptVec
#check_witness rind.portable.aes.kek_new_spec using rind.portable.aes.witness.kekNew
#check_witness rind.portable.aes.kek_wrap_spec using rind.portable.aes.witness.kekWrap
#check_witness rind.portable.aes.kek_unwrap_spec using rind.portable.aes.witness.kekUnwrap
#check_witness rind.portable.aes.kek_wrap_padded_spec using rind.portable.aes.witness.kekWrapPadded
#check_witness rind.portable.aes.kek_unwrap_padded_spec using rind.portable.aes.witness.kekUnwrapPadded
#check_witness rind.portable.aes.kek_wrap_key_spec using rind.portable.aes.witness.kekWrapKey
#check_witness rind.portable.aes.kek_unwrap_key_spec using rind.portable.aes.witness.kekUnwrapKey
#check_witness rind.portable.aes.kek_wrap_padded_key_spec using rind.portable.aes.witness.kekWrapPaddedKey
#check_witness rind.portable.aes.kek_unwrap_padded_key_spec using rind.portable.aes.witness.kekUnwrapPaddedKey
#check_witness rind.portable.aes.kek_unwrap_panic_free using rind.portable.aes.witness.kekUnwrapPanicFree
