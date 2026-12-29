module
import Rind.Aarch64.EcdsaPanicFree
import Rind.Aarch64.RngWitnesses
import Rind.Aarch64.WitnessMarks
import all Rind.Aarch64.Curve25519.AssemblyExternal
import all Rind.Aarch64.FunsExternal
import all Rind.FunsExternal

#check_witness rind.aarch64.x25519_generate using rind.aarch64.witness.x25519Generate
#check_witness rind.aarch64.x25519_from_scalar using rind.aarch64.witness.x25519FromScalar
#check_witness rind.aarch64.x25519_from_scalar_panic_free using rind.aarch64.witness.x25519FromScalar
#check_witness rind.aarch64.x25519_pkcs8_panic_free using rind.aarch64.witness.x25519FromScalar
#check_witness rind.aarch64.p521_generate using rind.aarch64.witness.p521Generate
#check_witness rind.aarch64.p521_from_scalar using rind.aarch64.witness.p521FromScalar
#check_witness rind.aarch64.p521_from_scalar_panic_free using rind.aarch64.witness.p521FromScalar
#check_witness rind.aarch64.p521_from_pkcs8 using rind.aarch64.witness.p521FromScalar
#check_witness rind.aarch64.p521_from_sec1 using rind.aarch64.witness.p521FromScalar
#check_witness rind.aarch64.p521_from_pkcs8_panic_free using rind.aarch64.witness.p521FromScalar
#check_witness rind.aarch64.p521_from_sec1_panic_free using rind.aarch64.witness.p521FromScalar
