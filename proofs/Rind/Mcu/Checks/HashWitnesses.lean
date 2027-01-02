module
import Rind.Mcu.HashWitnesses
import Rind.Mcu.Sha3Witnesses
import Rind.Mcu.WitnessMarks
import all Rind.FunsExternal
import all Rind.Mcu.FunsExternal

#check_witness rind.mcu.sha512_family_digest using rind.mcu.witness.digest
#check_witness rind.mcu.sha512_family_context using rind.mcu.witness.digestContext
#check_witness rind.mcu.sha3_family_digest using rind.mcu.witness.sha3Digest
#check_witness rind.mcu.sha3_family_context using rind.mcu.witness.sha3Context
#check_witness rind.mcu.sha3_family_finish_reset using rind.mcu.witness.sha3FinishReset
#check_witness rind.mcu.sha3Family_fips202 using rind.witness.noArguments
#check_witness rind.mcu.sign_spec using rind.mcu.witness.sign
#check_witness rind.mcu.verify_spec using rind.mcu.witness.verify
#check_witness rind.mcu.context_with_key_spec using rind.mcu.witness.withKey
#check_witness rind.mcu.context_update_spec' using rind.mcu.witness.update
#check_witness rind.mcu.context_sign_spec using rind.mcu.witness.finish
#check_witness rind.mcu.md5_digest_api_spec using rind.mcu.witness.md5Digest
#check_witness rind.mcu.md5_context_spec using rind.mcu.witness.md5Context
#check_witness rind.mcu.sha256_hash using rind.mcu.witness.sha256Hash
#check_witness rind.mcu.sha1_hash using rind.mcu.witness.sha1Hash
#check_witness rind.mcu.sha1_digest_spec using rind.mcu.witness.sha1Digest
#check_witness rind.mcu.sha1_context using rind.mcu.witness.sha1Context
#check_witness rind.mcu.hmac_sha256_sign using rind.mcu.witness.sha256Sign
#check_witness rind.mcu.hmac_sha1_sign using rind.mcu.witness.sha1Sign
#check_witness rind.mcu.hmac_start_spec using rind.mcu.witness.hmacStart
#check_witness rind.mcu.hmac_update_spec using rind.mcu.witness.hmacUpdate
#check_witness rind.mcu.hmac_finish_spec using rind.mcu.witness.hmacFinish
#check_witness rind.mcu.digest_spec using rind.mcu.witness.digest256
#check_witness rind.mcu.digest_ctx_new_spec using rind.mcu.witness.digestNew
#check_witness rind.mcu.digest_ctx_update_spec using rind.mcu.witness.digestUpdate
#check_witness rind.mcu.digest_ctx_finish_spec using rind.mcu.witness.digestFinish
#check_witness rind.mcu.key_new_spec using rind.mcu.witness.newKey
