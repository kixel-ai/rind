module
import Rind.X86_64.GcmWitnesses
import Rind.X86_64.PanicFree
import Rind.X86_64.WitnessMarks
import all Rind.FunsExternal
import all Rind.X86_64.Aes.FunsExternal
import all Rind.X86_64.AesOps.FunsExternal
import all Rind.X86_64.FunsExternal

#check_witness rind.x86_64.aes_gcm_new_ssse3 using rind.x86_64.witness.aesGcmNewSsse3
#check_witness rind.x86_64.aes_gcm_new_sse2 using rind.x86_64.witness.aesGcmNewSse2
#check_witness rind.x86_64.vaes_new_eq using rind.x86_64.witness.vaesNew
#check_witness rind.x86_64.low_powers_eq using rind.x86_64.witness.vaesPowers
#check_witness rind.x86_64.decoded_powers_eq using rind.x86_64.witness.vaesPowers
#check_witness rind.x86_64.aes_gcm_new using rind.x86_64.witness.aesGcmNew
#check_witness rind.x86_64.aes_gcm_sealer using rind.x86_64.witness.aesGcmSealer
#check_witness rind.x86_64.aes_gcm_seal using rind.x86_64.witness.aesGcmSeal
#check_witness rind.x86_64.aes_gcm_seal_append_tag using rind.x86_64.witness.aesGcmAppend
#check_witness rind.x86_64.aes_gcm_seal_append_tag_vec using rind.x86_64.witness.aesGcmSealVec
#check_witness rind.x86_64.aes_gcm_open_separate_tag using rind.x86_64.witness.aesGcmOpenTag
#check_witness rind.x86_64.aes_gcm_open using rind.x86_64.witness.aesGcmOpen
#check_witness rind.x86_64.gcm_key_new using rind.x86_64.witness.gcmNew
#check_witness rind.x86_64.gcm_key_seal using rind.x86_64.witness.gcmSeal
#check_witness rind.x86_64.gcm_key_seal_append_tag using rind.x86_64.witness.gcmAppend
#check_witness rind.x86_64.gcm_key_open_separate_tag using rind.x86_64.witness.gcmOpenTag
#check_witness rind.x86_64.gcm_key_open using rind.x86_64.witness.gcmOpen
#check_witness rind.x86_64.aes_gcm_open_panic_free using rind.x86_64.witness.aesGcmOpen
#check_witness rind.x86_64.aes_gcm_open_separate_tag_panic_free using rind.x86_64.witness.aesGcmOpenTag
#check_witness rind.x86_64.gcm_key_open_panic_free using rind.x86_64.witness.gcmOpen
#check_witness rind.x86_64.gcm_key_open_separate_tag_panic_free using rind.x86_64.witness.gcmOpenTag
