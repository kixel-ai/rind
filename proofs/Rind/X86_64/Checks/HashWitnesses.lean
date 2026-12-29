module
import Rind.X86_64.Abi.Sha256
import Rind.X86_64.Abi.Sha256Nohw
import Rind.X86_64.Generated.S2nBignum
import Rind.X86_64.Sha2Audit
import Rind.X86_64.VgHmacCt
import Rind.X86_64.WitnessMarks
import all Rind.FunsExternal
import all Rind.X86_64.FunsExternal
import all Rind.X86_64.Hash.FunsExternal

open rind.x86_64

private theorem discharge_witness_newKey (h : RunsSha512) :
    hypotheses_of% key_new_spec := witness.newKey (runsHmac512 h)

private theorem discharge_witness_sign (h : RunsSha512) :
    hypotheses_of% sign_spec := witness.sign (runsHmac512 h)

private theorem discharge_witness_verify (h : RunsSha512) :
    hypotheses_of% verify_spec := witness.verify (runsHmac512 h)

private theorem discharge_witness_withKey (h : RunsSha512) :
    hypotheses_of% context_with_key_spec := witness.withKey (runsHmac512 h)

private theorem discharge_witness_update (h : RunsSha512) :
    hypotheses_of% context_update_spec' := witness.update (runsHmac512 h)

private theorem discharge_witness_finish (h : RunsSha512) :
    hypotheses_of% context_sign_spec := witness.finish (runsHmac512 h)

#check_witness rind.x86_64.hmacVg using rind.x86_64.witness.hmacRoutines
#check_witness rind.x86_64.runsHmac512 using rind.x86_64.witness.hmacChecks
#check_witness rind.x86_64.key_sha384_closed using rind.x86_64.witness.hmacSha384Key
#check_witness rind.x86_64.key_sha512_closed using rind.x86_64.witness.hmacSha512Key
#check_witness rind.x86_64.sha2.digest_spec using rind.x86_64.witness.sha2.digest
#check_witness rind.x86_64.sha2.digest_ctx_update_spec using rind.x86_64.witness.sha2.digestUpdate
#check_witness rind.x86_64.sha2.digest_ctx_finish_spec using rind.x86_64.witness.sha2.digestFinish
#check_witness rind.x86_64.sha2.key_new_spec using rind.x86_64.witness.sha2.newKey
#check_witness rind.x86_64.sha2.sign_spec using rind.x86_64.witness.sha2.sign
#check_witness rind.x86_64.sha2.verify_spec using rind.x86_64.witness.sha2.verify
#check_witness rind.x86_64.sha2.context_with_key_spec using rind.x86_64.witness.sha2.withKey
#check_witness rind.x86_64.sha2.context_update_spec using rind.x86_64.witness.sha2.update
#check_witness rind.x86_64.sha2.context_sign_spec using rind.x86_64.witness.sha2.finish
#check_witness rind.x86_64.sha2.salt_extract_spec using rind.x86_64.witness.sha2.extract
#check_witness rind.x86_64.sha2.prk_fill_spec using rind.x86_64.witness.sha2.fill
#check_witness rind.x86_64.sha2.hkdf_fill using rind.x86_64.witness.sha2.hkdf
#check_witness rind.x86_64.sha512_family_digest using rind.x86_64.witness.digest
#check_witness rind.x86_64.sha512_family_context using rind.x86_64.witness.digestContext
#check_witness rind.x86_64.key_new_spec using discharge_witness_newKey with [sysv_x86_64_call.vghmac]
#check_witness rind.x86_64.sign_spec using discharge_witness_sign with [sysv_x86_64_call.vghmac]
#check_witness rind.x86_64.verify_spec using discharge_witness_verify with [sysv_x86_64_call.vghmac]
#check_witness rind.x86_64.context_with_key_spec using discharge_witness_withKey with [sysv_x86_64_call.vghmac]
#check_witness rind.x86_64.context_update_spec' using discharge_witness_update with [sysv_x86_64_call.vghmac]
#check_witness rind.x86_64.context_sign_spec using discharge_witness_finish with [sysv_x86_64_call.vghmac]
#check_witness rind.x86_64.kdf.salt_extract_spec using discharge_witness_sign with [sysv_x86_64_call.vghmac]
#check_witness rind.x86_64.vg_hmac_sha384_init_avx512_ct using rind.x86_64.vg_hmac_sha384_init_avx512_ct.witness
#check_witness rind.x86_64.vg_hmac_sha512_init_avx512_ct using rind.x86_64.vg_hmac_sha512_init_avx512_ct.witness
#check_witness rind.x86_64.md5_digest_api_spec using rind.x86_64.witness.md5Digest
#check_witness rind.x86_64.md5_context_spec using rind.x86_64.witness.md5Context
#check_witness rind.x86_64.sha256_hash using rind.x86_64.witness.sha256Hash
#check_witness rind.x86_64.sha1_hash using rind.x86_64.witness.sha1Hash
#check_witness rind.x86_64.hmac_sha256_sign using rind.x86_64.witness.sha256Sign
#check_witness rind.x86_64.hmac_sha1_sign using rind.x86_64.witness.sha1Sign
#check_witness rind.x86_64.hmac_start_spec using rind.x86_64.witness.hmacStart with [rind.x86_64.sha256_block_data_order_avx2_generated,
  sysv_x86_64_call.sha256, sysv_x86_64_call.sha256nohw,
    rind.x86_64.sha256_compress_blocks_shaext_generated,
 rind.x86_64.sha256_finish_shaext_generated]
#check_witness rind.x86_64.hmac_update_spec using rind.x86_64.witness.hmacUpdate with [rind.x86_64.sha256_block_data_order_avx2_generated,
  sysv_x86_64_call.sha256, sysv_x86_64_call.sha256nohw,
    rind.x86_64.sha256_compress_blocks_shaext_generated,
 rind.x86_64.sha256_finish_shaext_generated]
#check_witness rind.x86_64.hmac_finish_spec using rind.x86_64.witness.hmacFinish with [rind.x86_64.sha256_block_data_order_avx2_generated,
  sysv_x86_64_call.sha256, sysv_x86_64_call.sha256nohw,
    rind.x86_64.sha256_compress_blocks_shaext_generated,
 rind.x86_64.sha256_finish_shaext_generated]
#check_witness rind.x86_64.digest_spec using rind.x86_64.witness.digest256
#check_witness rind.x86_64.digest_ctx_new_spec using rind.x86_64.witness.digestNew
#check_witness rind.x86_64.digest_ctx_update_spec using rind.x86_64.witness.digestUpdate
#check_witness rind.x86_64.digest_ctx_finish_spec using rind.x86_64.witness.digestFinish
