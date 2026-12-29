module
import Rind.Armv7.PanicFree
import Rind.Armv7.WitnessMarks
import Rind.Armv7.X25519Witnesses
import all Rind.Armv7.Curve25519.FunsExternal
import all Rind.Armv7.FunsExternal
import all Rind.FunsExternal

#check_witness rind.armv7.x25519_generate using rind.armv7.witness.x25519Generate
#check_witness rind.armv7.x25519_from_scalar using rind.armv7.witness.x25519FromScalar
#check_witness rind.armv7.x25519_from_scalar_panic_free using rind.armv7.witness.x25519FromScalar
#check_witness rind.armv7.x25519_pkcs8_panic_free using rind.armv7.witness.x25519FromScalar
#check_witness rind.armv7.x25519_public_key using rind.armv7.witness.x25519Public
#check_witness rind.armv7.x25519_agree using rind.armv7.witness.x25519Agree
#check_witness rind.armv7.x25519_agree_panic_free using rind.armv7.witness.x25519Agree
