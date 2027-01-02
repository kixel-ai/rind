module
import Rind.Aarch64.HashWitnesses
import Rind.Aarch64.Hkdf
import Rind.Aarch64.VgSha512Audit
import Rind.Aarch64.VgSha512Ct
import Rind.Aarch64.WitnessMarks
import Rind.BvWitness
import all Rind.Aarch64.Checks.BvCertificates
import all Rind.Aarch64.FunsExternal
import all Rind.FunsExternal

open rind.aarch64

private theorem discharge_witness_digest (h : Sha512Checks) :
    hypotheses_of% sha512_family_digest := witness.digest (runsSha512 h)

private theorem discharge_witness_digestContext (h : Sha512Checks) :
    hypotheses_of% sha512_family_context := witness.digestContext (runsSha512 h)

private theorem discharge_witness_newKey (h : Sha512Checks) :
    hypotheses_of% key_new_spec := witness.newKey (runsSha512 h)

private theorem discharge_witness_sign (h : Sha512Checks) :
    hypotheses_of% sign_spec := witness.sign (runsSha512 h)

private theorem discharge_witness_verify (h : Sha512Checks) :
    hypotheses_of% verify_spec := witness.verify (runsSha512 h)

private theorem discharge_witness_withKey (h : Sha512Checks) :
    hypotheses_of% context_with_key_spec := witness.withKey (runsSha512 h)

private theorem discharge_witness_update (h : Sha512Checks) :
    hypotheses_of% context_update_spec' := witness.update (runsSha512 h)

private theorem discharge_witness_finish (h : Sha512Checks) :
    hypotheses_of% context_sign_spec := witness.finish (runsSha512 h)

#check_witness rind.aarch64.sha512Hw using rind.aarch64.witness.sha512Hardware
#check_witness rind.aarch64.runsSha512 using rind.aarch64.witness.sha512Checks
#check_witness rind.aarch64.sha512_compress_blocks_closed using rind.aarch64.witness.sha512Dispatch
#bv_witness rind.aarch64.sha512_family_digest using discharge_witness_digest with [rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.sha512_family_context using discharge_witness_digestContext with [rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.key_new_spec using discharge_witness_newKey with [rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.sign_spec using discharge_witness_sign with [rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.verify_spec using discharge_witness_verify with [aapcs64_call.vgsha512]
#bv_witness rind.aarch64.context_with_key_spec using discharge_witness_withKey with [rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.context_update_spec' using discharge_witness_update with [rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.context_sign_spec using discharge_witness_finish with [rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.kdf.salt_extract_spec using discharge_witness_sign with [rind.aarch64.aapcs64_call.vgsha512]
#check_witness rind.aarch64.vg_sha512_compress_sha512_ct using rind.aarch64.vg_sha512_compress_sha512_ct.witness
#check_witness rind.aarch64.md5_digest_api_spec using rind.aarch64.witness.md5Digest
#check_witness rind.aarch64.md5_context_spec using rind.aarch64.witness.md5Context
#check_witness rind.aarch64.sha256_hash using rind.aarch64.witness.sha256Hash
#check_witness rind.aarch64.sha1_hash using rind.aarch64.witness.sha1Hash
#check_witness rind.aarch64.sha1_digest_spec using rind.aarch64.witness.sha1Digest
#check_witness rind.aarch64.sha1_context using rind.aarch64.witness.sha1Context
#check_witness rind.aarch64.hmac_sha256_sign using rind.aarch64.witness.sha256Sign
#check_witness rind.aarch64.hmac_sha1_sign using rind.aarch64.witness.sha1Sign
#bv_witness rind.aarch64.hmac_start_spec using rind.aarch64.witness.hmacStart with [rind.aarch64.aapcs64_call.sha256]
#bv_witness rind.aarch64.hmac_update_spec using rind.aarch64.witness.hmacUpdate with [rind.aarch64.aapcs64_call.sha256]
#bv_witness rind.aarch64.hmac_finish_spec using rind.aarch64.witness.hmacFinish with [rind.aarch64.aapcs64_call.sha256]
#check_witness rind.aarch64.digest_spec using rind.aarch64.witness.digest256
#check_witness rind.aarch64.digest_ctx_new_spec using rind.aarch64.witness.digestNew
#check_witness rind.aarch64.digest_ctx_update_spec using rind.aarch64.witness.digestUpdate
#check_witness rind.aarch64.digest_ctx_finish_spec using rind.aarch64.witness.digestFinish
