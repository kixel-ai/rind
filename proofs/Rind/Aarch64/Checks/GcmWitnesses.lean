module
import Rind.Aarch64.GcmWitnesses
import Rind.Aarch64.PanicFree
import Rind.Aarch64.WitnessMarks
import all Rind.Aarch64.Aes.FunsExternal
import all Rind.Aarch64.FunsExternal
import all Rind.FunsExternal

open rind.aarch64

#check_witness rind.aarch64.pmull.ghash_table_new_spec using rind.aarch64.witness.ghashTable
#check_witness rind.aarch64.add_dispatch using rind.aarch64.witness.ghashAdd
#check_witness rind.aarch64.counter_block_eq using rind.aarch64.witness.gcmCounterBlock
#check_witness rind.aarch64.initial_counter_spec using rind.aarch64.witness.initialCounter
#check_witness rind.aarch64.tagged_from_short_spec using rind.aarch64.witness.taggedFromShort with [rind.aarch64.aapcs64_call.aes]
#check_witness rind.aarch64.tagged_seal_short_spec using rind.aarch64.witness.taggedSealShort with [rind.aarch64.aapcs64_call.aes]
#check_witness rind.aarch64.tagged_open_short_spec using rind.aarch64.witness.taggedOpenShort with [rind.aarch64.aapcs64_call.aes]
#check_witness rind.aarch64.long.tagged_from_spec using rind.aarch64.witness.taggedFrom
#check_witness rind.aarch64.long.tagged_seal_spec using rind.aarch64.witness.taggedSeal
#check_witness rind.aarch64.long.tagged_open_spec using rind.aarch64.witness.taggedSeal
#check_witness rind.aarch64.composed.composed_spec using rind.aarch64.witness.composedGcm
#check_witness rind.aarch64.aes_gcm_new using rind.aarch64.witness.aesGcmNew
#check_witness rind.aarch64.aes_gcm_sealer using rind.aarch64.witness.aesGcmSealer
#check_witness rind.aarch64.aes_gcm_seal using rind.aarch64.witness.aesGcmSeal
#check_witness rind.aarch64.aes_gcm_seal_append_tag using rind.aarch64.witness.aesGcmAppend
#check_witness rind.aarch64.aes_gcm_seal_append_tag_vec using rind.aarch64.witness.aesGcmSealVec
#check_witness rind.aarch64.aes_gcm_open_separate_tag using rind.aarch64.witness.aesGcmOpenTag
#check_witness rind.aarch64.aes_gcm_open using rind.aarch64.witness.aesGcmOpen
#check_witness rind.aarch64.gcm_key_new using rind.aarch64.witness.gcmNew
#check_witness rind.aarch64.gcm_key_seal using rind.aarch64.witness.gcmSeal
#check_witness rind.aarch64.gcm_key_seal_append_tag using rind.aarch64.witness.gcmAppend
#check_witness rind.aarch64.gcm_key_open_separate_tag using rind.aarch64.witness.gcmOpenTag
#check_witness rind.aarch64.gcm_key_open using rind.aarch64.witness.gcmOpen
#check_witness rind.aarch64.aes_gcm_open_panic_free using rind.aarch64.witness.aesGcmOpen
#check_witness rind.aarch64.aes_gcm_open_separate_tag_panic_free using rind.aarch64.witness.aesGcmOpenTag
#check_witness rind.aarch64.gcm_key_open_panic_free using rind.aarch64.witness.gcmOpen
#check_witness rind.aarch64.gcm_key_open_separate_tag_panic_free using rind.aarch64.witness.gcmOpenTag
