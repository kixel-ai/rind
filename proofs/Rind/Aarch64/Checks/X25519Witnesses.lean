module
import Rind.Aarch64.VgCurveAudit
import Rind.Aarch64.WitnessMarks
import all Rind.Aarch64.FunsExternal
import all Rind.Aarch64.Nist.AssemblyExternal
import all Rind.FunsExternal

#check_witness rind.aarch64.p256Vg using rind.aarch64.witness.p256Routines
#check_witness rind.aarch64.runsP256 using rind.aarch64.witness.p256Checks
#check_witness rind.aarch64.p384Vg using rind.aarch64.witness.p384Routines
#check_witness rind.aarch64.runsP384 using rind.aarch64.witness.p384Checks
