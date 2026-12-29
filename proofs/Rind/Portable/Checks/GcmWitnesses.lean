module
import Rind.Portable.GcmWitnesses
import Rind.Portable.WitnessMarks
import all Rind.FunsExternal
import all Rind.Portable.FunsExternal

#check_witness rind.portable.aes.aes_gcm_new_spec using rind.portable.witness.gcm.gcmNew
#check_witness rind.portable.aes.aes_gcm_encrypt_spec using rind.portable.witness.gcm.gcmEncrypt
#check_witness rind.portable.aes.aes_gcm_decrypt_spec using rind.portable.witness.gcm.gcmDecrypt
#check_witness rind.portable.aes.aes_gcm_encrypt_any_spec using rind.portable.witness.gcm.gcmEncryptAny
#check_witness rind.portable.aes.aes_gcm_decrypt_any_spec using rind.portable.witness.gcm.gcmDecryptAny
#check_witness rind.portable.aes_gcm_new using rind.portable.witness.gcm.keyNew
#check_witness rind.portable.aes_gcm_sealer using rind.portable.witness.gcm.keySealer
#check_witness rind.portable.aes_gcm_seal using rind.portable.witness.gcm.keySeal
#check_witness rind.portable.aes_gcm_seal_append_tag using rind.portable.witness.gcm.keyAppend
#check_witness rind.portable.aes_gcm_seal_append_tag_vec using rind.portable.witness.gcm.keyAppendVec
#check_witness rind.portable.aes_gcm_open_separate_tag using rind.portable.witness.gcm.keyOpenTag
#check_witness rind.portable.aes_gcm_open using rind.portable.witness.gcm.keyOpen
#check_witness rind.portable.gcm_key_new using rind.portable.witness.gcm.customNew
#check_witness rind.portable.gcm_key_seal using rind.portable.witness.gcm.customSeal
#check_witness rind.portable.gcm_key_seal_append_tag using rind.portable.witness.gcm.customAppend
#check_witness rind.portable.gcm_key_open_separate_tag using rind.portable.witness.gcm.customOpenTag
#check_witness rind.portable.gcm_key_open using rind.portable.witness.gcm.customOpen
#check_witness rind.portable.aes_gcm_open_separate_tag_panic_free using rind.portable.witness.gcm.keyOpenTag
#check_witness rind.portable.aes_gcm_open_panic_free using rind.portable.witness.gcm.keyOpen
#check_witness rind.portable.gcm_key_open_separate_tag_panic_free using rind.portable.witness.gcm.customOpenTag
#check_witness rind.portable.gcm_key_open_panic_free using rind.portable.witness.gcm.customOpen
#check_witness rind.portable.aes_header_new using rind.portable.witness.gcm.headerNew
#check_witness rind.portable.aes_header_mask using rind.portable.witness.gcm.headerMask
