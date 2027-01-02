module
import Rind.Portable.HashWitnesses
import Rind.Portable.Hkdf
import Rind.Portable.WitnessMarks
import all Rind.FunsExternal
import all Rind.Portable.FunsExternal

#check_witness rind.portable.sha512_family_digest using rind.portable.witness.digest
#check_witness rind.portable.sha512_family_context using rind.portable.witness.digestContext
#check_witness rind.portable.key_new_spec using rind.portable.witness.newKey
#check_witness rind.portable.sign_spec using rind.portable.witness.sign
#check_witness rind.portable.verify_spec using rind.portable.witness.verify
#check_witness rind.portable.context_with_key_spec using rind.portable.witness.withKey
#check_witness rind.portable.context_update_spec' using rind.portable.witness.update
#check_witness rind.portable.context_sign_spec using rind.portable.witness.finish
#check_witness rind.portable.kdf.salt_extract_spec using rind.portable.witness.sign
#check_witness rind.portable.md5_digest_api_spec using rind.portable.witness.md5Digest
#check_witness rind.portable.md5_context_spec using rind.portable.witness.md5Context
#check_witness rind.portable.sha256_hash using rind.portable.witness.sha256Hash
#check_witness rind.portable.sha1_hash using rind.portable.witness.sha1Hash
#check_witness rind.portable.sha1_digest_spec using rind.portable.witness.sha1Digest
#check_witness rind.portable.sha1_context using rind.portable.witness.sha1Context
#check_witness rind.portable.hmac_sha256_sign using rind.portable.witness.sha256Sign
#check_witness rind.portable.hmac_sha1_sign using rind.portable.witness.sha1Sign
#check_witness rind.portable.hmac_start_spec using rind.portable.witness.hmacStart
#check_witness rind.portable.hmac_update_spec using rind.portable.witness.hmacUpdate
#check_witness rind.portable.hmac_finish_spec using rind.portable.witness.hmacFinish
#check_witness rind.portable.digest_spec using rind.portable.witness.digest256
#check_witness rind.portable.digest_ctx_new_spec using rind.portable.witness.digestNew
#check_witness rind.portable.digest_ctx_update_spec using rind.portable.witness.digestUpdate
#check_witness rind.portable.digest_ctx_finish_spec using rind.portable.witness.digestFinish
