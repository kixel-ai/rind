module
import Rind.Aarch64.AnyKeyWitness
import Rind.Aarch64.VgCurveAudit
import Rind.Aarch64.VgRsaAudit
import Rind.Aarch64.VgSha512Audit
import Rind.Aarch64.WitnessMarks
import Rind.BvWitness
import all Rind.Aarch64.Checks.BvCertificates
import all Rind.Aarch64.Curve25519.AssemblyExternal
import all Rind.Aarch64.FunsExternal
import all Rind.Aarch64.Nist.AssemblyExternal
import all Rind.FunsExternal

open rind.aarch64

private theorem discharge_anyKeyLoad (h : Runs) (h256 : P256Checks) (h384 : P384Checks)
    (hi : NoCurveIfma) (h3 : RunsSha3) (hm : witness.dsa.Mcdt) (h5 : Sha512Checks) :
    hypotheses_of% anyKey.from_pkcs8_panic_free :=
  witness.anyKeyLoad h (runsP256 h256) (runsP384 h384) hi rsaPrecomputeRuns h3 hm (runsSha512 h5)

#bv_witness rind.aarch64.anyKey.from_pkcs8_panic_free using discharge_anyKeyLoad with [
    rind.aarch64.aapcs64_call.vgp256, rind.aarch64.aapcs64_call.vgp384, rind.aarch64.aapcs64_call.vgsha512]
