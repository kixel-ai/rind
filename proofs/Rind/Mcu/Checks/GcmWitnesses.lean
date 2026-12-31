module
import Rind.Mcu.GcmWitnesses
import Rind.Mcu.WitnessMarks
import all Rind.FunsExternal
import all Rind.Mcu.FunsExternal

#check_witness rind.mcu.aes.aes_gcm_new_spec using rind.mcu.witness.gcm.gcmNew
#check_witness rind.mcu.aes.aes_gcm_encrypt_spec using rind.mcu.witness.gcm.gcmEncrypt
#check_witness rind.mcu.aes.aes_gcm_decrypt_spec using rind.mcu.witness.gcm.gcmDecrypt
#check_witness rind.mcu.aes.aes_gcm_encrypt_any_spec using rind.mcu.witness.gcm.gcmEncryptAny
#check_witness rind.mcu.aes.aes_gcm_decrypt_any_spec using rind.mcu.witness.gcm.gcmDecryptAny
#check_witness rind.mcu.aes_gcm_new using rind.mcu.witness.gcm.keyNew
#check_witness rind.mcu.aes_gcm_sealer using rind.mcu.witness.gcm.keySealer
#check_witness rind.mcu.aes_gcm_seal using rind.mcu.witness.gcm.keySeal
#check_witness rind.mcu.aes_gcm_seal_append_tag using rind.mcu.witness.gcm.keyAppend
#check_witness rind.mcu.aes_gcm_seal_append_tag_vec using rind.mcu.witness.gcm.keyAppendVec
#check_witness rind.mcu.aes_gcm_open_separate_tag using rind.mcu.witness.gcm.keyOpenTag
#check_witness rind.mcu.aes_gcm_open using rind.mcu.witness.gcm.keyOpen
#check_witness rind.mcu.gcm_key_new using rind.mcu.witness.gcm.customNew
#check_witness rind.mcu.gcm_key_seal using rind.mcu.witness.gcm.customSeal
#check_witness rind.mcu.gcm_key_seal_append_tag using rind.mcu.witness.gcm.customAppend
#check_witness rind.mcu.gcm_key_open_separate_tag using rind.mcu.witness.gcm.customOpenTag
#check_witness rind.mcu.gcm_key_open using rind.mcu.witness.gcm.customOpen
#check_witness rind.mcu.aes_gcm_open_separate_tag_panic_free using rind.mcu.witness.gcm.keyOpenTag
#check_witness rind.mcu.aes_gcm_open_panic_free using rind.mcu.witness.gcm.keyOpen
#check_witness rind.mcu.gcm_key_open_separate_tag_panic_free using rind.mcu.witness.gcm.customOpenTag
#check_witness rind.mcu.gcm_key_open_panic_free using rind.mcu.witness.gcm.customOpen
#check_witness rind.mcu.aes_header_new using rind.mcu.witness.gcm.headerNew
#check_witness rind.mcu.aes_header_mask using rind.mcu.witness.gcm.headerMask
