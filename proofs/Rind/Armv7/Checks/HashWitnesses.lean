module
import Rind.Armv7.DigestWitnesses
import Rind.Armv7.WitnessMarks
import all Rind.Armv7.FunsExternal
import all Rind.FunsExternal

#check_witness rind.armv7.sha1_compress_blocks_spec using rind.armv7.witness.sha1Compress
#check_witness rind.armv7.sha1_hashSpec using rind.armv7.witness.sha256HashSpec
#check_witness rind.armv7.sha1_context using rind.armv7.witness.sha1Context
#check_witness rind.armv7.sha256_compress_blocks_spec using rind.armv7.witness.sha256Compress
#check_witness rind.armv7.sha256_hashSpec using rind.armv7.witness.sha256HashSpec
#check_witness rind.armv7.sha256_context using rind.armv7.witness.sha256Context
#check_witness rind.armv7.sha512_family_digest using rind.armv7.witness.digest
#check_witness rind.armv7.sha512_family_context using rind.armv7.witness.digestContext
#check_witness rind.armv7.hmac_sha1_sign using rind.armv7.witness.hmacHash
#check_witness rind.armv7.hmac_sha256_sign using rind.armv7.witness.hmacHash
#check_witness rind.armv7.key_new_spec using rind.armv7.witness.newKey
#check_witness rind.armv7.sign_spec using rind.armv7.witness.sign
#check_witness rind.armv7.context_with_key_spec using rind.armv7.witness.withKey
#check_witness rind.armv7.context_update_spec' using rind.armv7.witness.update
#check_witness rind.armv7.context_sign_spec using rind.armv7.witness.finish
#check_witness rind.armv7.stream_clone_spec using rind.armv7.witness.clone
#check_witness rind.armv7.hmac_sign using rind.armv7.witness.hmac
#check_witness rind.armv7.verify_spec using rind.armv7.witness.verify
#check_witness rind.armv7.digest_ctx_new_spec using rind.witness.noArguments
#check_witness rind.armv7.digest_spec using rind.armv7.witness.sha256Digest
#check_witness rind.armv7.digest_ctx_update_spec using rind.armv7.witness.sha256Update
#check_witness rind.armv7.digest_ctx_finish_spec using rind.armv7.witness.sha256Finish
#check_witness rind.armv7.md5_digest_api_spec using rind.armv7.witness.md5Digest
#check_witness rind.armv7.md5_context_spec using rind.armv7.witness.md5Context
#check_witness rind.armv7.sha1_digest_spec using rind.armv7.witness.sha1Digest
