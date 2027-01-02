module
import Rind.X86_64.EcdsaPanicFree
import Rind.X86_64.Ed25519Witnesses
import Rind.X86_64.RngWitnesses
import Rind.X86_64.WitnessMarks
import all Rind.FunsExternal
import all Rind.X86_64.Curve25519.AssemblyExternal
import all Rind.X86_64.FunsExternal
import all Rind.X86_64.Hash.FunsExternal
import all Rind.X86_64.Nist.AssemblyExternal

#check_witness rind.x86_64.x25519_generate using rind.x86_64.witness.x25519Generate
#check_witness rind.x86_64.x25519_from_scalar using rind.x86_64.witness.x25519FromScalar
#check_witness rind.x86_64.x25519_from_scalar_panic_free using rind.x86_64.witness.x25519FromScalar
#check_witness rind.x86_64.x25519_pkcs8_panic_free using rind.x86_64.witness.x25519FromScalar
#check_witness rind.x86_64.p256_generate using rind.x86_64.witness.p256Generate
#check_witness rind.x86_64.p256_from_scalar using rind.x86_64.witness.p256FromScalar
#check_witness rind.x86_64.p256_from_scalar_panic_free using rind.x86_64.witness.p256FromScalar
#check_witness rind.x86_64.p256_from_pkcs8 using rind.x86_64.witness.p256FromScalar
#check_witness rind.x86_64.p256_from_sec1 using rind.x86_64.witness.p256FromScalar
#check_witness rind.x86_64.p384_generate using rind.x86_64.witness.p384Generate
#check_witness rind.x86_64.p384_from_scalar using rind.x86_64.witness.p384FromScalar
#check_witness rind.x86_64.p384_from_scalar_panic_free using rind.x86_64.witness.p384FromScalar
#check_witness rind.x86_64.p384_from_pkcs8 using rind.x86_64.witness.p384FromScalar
#check_witness rind.x86_64.p384_from_sec1 using rind.x86_64.witness.p384FromScalar
#check_witness rind.x86_64.ed25519_generate using rind.x86_64.witness.ed25519Generate
#check_witness rind.x86_64.ed25519_from_seed_and_public_key using rind.x86_64.witness.ed25519Load
#check_witness rind.x86_64.ed25519_pkcs8_panic_free using rind.x86_64.witness.ed25519Pkcs8
#check_witness rind.x86_64.p521_generate using rind.x86_64.witness.p521Generate
#check_witness rind.x86_64.p521_from_scalar using rind.x86_64.witness.p521FromScalar
#check_witness rind.x86_64.p521_from_scalar_panic_free using rind.x86_64.witness.p521FromScalar
#check_witness rind.x86_64.p521_from_pkcs8 using rind.x86_64.witness.p521FromScalar
#check_witness rind.x86_64.p521_from_sec1 using rind.x86_64.witness.p521FromScalar
#check_witness rind.x86_64.p256_from_pkcs8_panic_free using rind.x86_64.witness.p256FromScalar
#check_witness rind.x86_64.p256_from_sec1_panic_free using rind.x86_64.witness.p256FromScalar
#check_witness rind.x86_64.p384_from_pkcs8_panic_free using rind.x86_64.witness.p384FromScalar
#check_witness rind.x86_64.p384_from_sec1_panic_free using rind.x86_64.witness.p384FromScalar
#check_witness rind.x86_64.p521_from_pkcs8_panic_free using rind.x86_64.witness.p521FromScalar
#check_witness rind.x86_64.p521_from_sec1_panic_free using rind.x86_64.witness.p521FromScalar
