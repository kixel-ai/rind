module
import Rind.X86_64.DispatchWitnesses
import Rind.X86_64.KdfWitnesses
import Rind.X86_64.VgHmacAudit
import Rind.X86_64.WitnessMarks
import all Rind.FunsExternal
import all Rind.X86_64.Aes.FunsExternal
import all Rind.X86_64.AesOps.FunsExternal
import all Rind.X86_64.FunsExternal
import all Rind.X86_64.Hash.FunsExternal

open rind.x86_64

private theorem discharge_witness_prk (h : RunsSha512) :
    hypotheses_of% kdf.prk_fill_spec := witness.prk (runsHmac512 h)

private theorem discharge_witness_expand (h : RunsSha512) :
    hypotheses_of% kdf.hkdf_fill := witness.expand (runsHmac512 h)

private theorem discharge_witness_expandHmac (h : RunsSha512) :
    hypotheses_of% kdf.expand_hmac_spec := witness.expandHmac (runsHmac512 h)

private theorem discharge_witness_newPrk (h : RunsSha512) :
    hypotheses_of% kdf.prk_new_fill := witness.newPrk (runsHmac512 h)

private theorem discharge_witness_hkdfAesGcm (h : RunsSha512) (hg : RunsClmulAesGcm) :
    hypotheses_of% kdf.expand_aes_gcm_spec := witness.hkdfAesGcm (runsHmac512 h) hg

private theorem discharge_witness_hkdfChaCha (h : RunsSha512) :
    hypotheses_of% kdf.expand_chacha20_poly1305_spec := witness.hkdfChaCha (runsHmac512 h)

private theorem discharge_witness_secretNew (h : RunsSha512) :
    hypotheses_of% kdf.secret_new_spec := witness.secretNew (runsHmac512 h)

private theorem discharge_witness_derive (h : RunsSha512) :
    hypotheses_of% kdf.derive_spec := witness.derive (runsHmac512 h)

private theorem discharge_witness_hkdfAesHeader (h : RunsSha512) (ha : RunsAes) :
    hypotheses_of% kdf.expand_aes_header_spec := witness.hkdfAesHeader (runsHmac512 h) ha

#check_witness rind.x86_64.kdf.prk_fill_spec using discharge_witness_prk with [sysv_x86_64_call.vghmac]
#check_witness rind.x86_64.kdf.hkdf_fill using discharge_witness_expand with [sysv_x86_64_call.vghmac]
#check_witness rind.x86_64.kdf.expand_hmac_spec using discharge_witness_expandHmac with [sysv_x86_64_call.vghmac]
#check_witness rind.x86_64.kdf.prk_new_fill using discharge_witness_newPrk with [sysv_x86_64_call.vghmac]
#check_witness rind.x86_64.kdf.expand_aes_gcm_spec using discharge_witness_hkdfAesGcm with [sysv_x86_64_call.vghmac]
#check_witness rind.x86_64.kdf.expand_chacha20_poly1305_spec using discharge_witness_hkdfChaCha with [sysv_x86_64_call.vghmac]
#check_witness rind.x86_64.kdf.secret_new_spec using discharge_witness_secretNew with [sysv_x86_64_call.vghmac]
#check_witness rind.x86_64.kdf.derive_spec using discharge_witness_derive with [sysv_x86_64_call.vghmac]
#check_witness rind.x86_64.kdf.verify_spec using discharge_witness_derive with [sysv_x86_64_call.vghmac]
#check_witness rind.x86_64.kdf.expand_aes_header_spec using discharge_witness_hkdfAesHeader with [sysv_x86_64_call.vghmac]
