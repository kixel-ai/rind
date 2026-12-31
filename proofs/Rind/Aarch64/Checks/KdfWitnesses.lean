module
import Rind.Aarch64.DispatchWitnesses
import Rind.Aarch64.KdfWitnesses
import Rind.Aarch64.VgSha512Audit
import Rind.Aarch64.WitnessMarks
import Rind.BvWitness
import all Rind.Aarch64.Checks.BvCertificates
import all Rind.Aarch64.Aes.FunsExternal
import all Rind.Aarch64.FunsExternal
import all Rind.FunsExternal

open rind.aarch64

private theorem discharge_witness_prk (h : Sha512Checks) :
    hypotheses_of% kdf.prk_fill_spec := witness.prk (runsSha512 h)

private theorem discharge_witness_expand (h : Sha512Checks) :
    hypotheses_of% kdf.hkdf_fill := witness.expand (runsSha512 h)

private theorem discharge_witness_expandHmac (h : Sha512Checks) :
    hypotheses_of% kdf.expand_hmac_spec := witness.expandHmac (runsSha512 h)

private theorem discharge_witness_newPrk (h : Sha512Checks) :
    hypotheses_of% kdf.prk_new_fill := witness.newPrk (runsSha512 h)

private theorem discharge_witness_hkdfAesGcm (h : Sha512Checks) (hg : witness.GcmChecks) :
    hypotheses_of% kdf.expand_aes_gcm_spec := witness.hkdfAesGcm (runsSha512 h) hg

private theorem discharge_witness_hkdfChaCha (h : Sha512Checks) :
    hypotheses_of% kdf.expand_chacha20_poly1305_spec := witness.hkdfChaCha (runsSha512 h)

private theorem discharge_witness_secretNew (h : Sha512Checks) :
    hypotheses_of% kdf.secret_new_spec := witness.secretNew (runsSha512 h)

private theorem discharge_witness_derive (h : Sha512Checks) :
    hypotheses_of% kdf.derive_spec := witness.derive (runsSha512 h)

#bv_witness rind.aarch64.kdf.prk_fill_spec using discharge_witness_prk with [rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.kdf.hkdf_fill using discharge_witness_expand with [rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.kdf.expand_hmac_spec using discharge_witness_expandHmac with [rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.kdf.prk_new_fill using discharge_witness_newPrk with [rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.kdf.expand_aes_gcm_spec using discharge_witness_hkdfAesGcm with [rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.kdf.expand_chacha20_poly1305_spec using discharge_witness_hkdfChaCha with [
    rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.kdf.secret_new_spec using discharge_witness_secretNew with [rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.kdf.derive_spec using discharge_witness_derive with [rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.kdf.verify_spec using discharge_witness_derive with [aapcs64_call.vgsha512]
