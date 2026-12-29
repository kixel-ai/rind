module
import Rind.Aarch64.Ed25519Witnesses
import Rind.Aarch64.PanicFree
import Rind.Aarch64.RngWitnesses
import Rind.Aarch64.VgSha512Audit
import Rind.Aarch64.WitnessMarks
import Rind.BvWitness
import all Rind.Aarch64.Checks.BvCertificates
import all Rind.Aarch64.Curve25519.AssemblyExternal
import all Rind.Aarch64.FunsExternal
import all Rind.FunsExternal

open rind.aarch64

private theorem discharge_witness_ed25519Generate (h : Runs) (hs : Sha512Checks)
    (hi : NoCurveIfma) (hf : getrandom.Returns 32#usize) :
    hypotheses_of% ed25519_generate := witness.ed25519Generate h (runsSha512 hs) hi hf

private theorem discharge_witness_ed25519Load (h : Runs) (hs : Sha512Checks) (hi : NoCurveIfma) :
    hypotheses_of% ed25519_from_seed_and_public_key := witness.ed25519Load h (runsSha512 hs) hi

private theorem discharge_witness_ed25519Pkcs8 (h : Runs) (hs : Sha512Checks) (hi : NoCurveIfma) :
    hypotheses_of% ed25519_pkcs8_panic_free := witness.ed25519Pkcs8 h (runsSha512 hs) hi

private theorem discharge_witness_edSign (h : Runs) (hs : Sha512Checks) :
    hypotheses_of% ed25519_sign := witness.edSign h (runsSha512 hs)

private theorem discharge_witness_edVerify (h : Runs) (hs : Sha512Checks) :
    hypotheses_of% ed25519_key_pair_verify := witness.edVerify h (runsSha512 hs)

private theorem discharge_witness_ed25519Parse (h : Runs) (hs : Sha512Checks)
    (hc : NoCurveIfma) (ha : NoAvxIfma) :
    hypotheses_of% ed25519_public_key_new := witness.ed25519Parse h (runsSha512 hs) hc ha

#bv_witness rind.aarch64.ed25519_generate using discharge_witness_ed25519Generate with [rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.ed25519_from_seed_and_public_key using discharge_witness_ed25519Load with [
    rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.ed25519_pkcs8_panic_free using discharge_witness_ed25519Pkcs8 with [rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.ed25519_sign using discharge_witness_edSign with [rind.aarch64.aapcs64_call.vgsha512]
#check_witness rind.aarch64.ed25519_key_pair_public_key using rind.aarch64.witness.edPublic
#bv_witness rind.aarch64.ed25519_key_pair_verify using discharge_witness_edVerify with [rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.ed25519_public_key_new using discharge_witness_ed25519Parse with [rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.ed25519_spki_panic_free using discharge_witness_ed25519Parse with [rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.ed25519_verify_panic_free using discharge_witness_ed25519Parse with [rind.aarch64.aapcs64_call.vgsha512]
