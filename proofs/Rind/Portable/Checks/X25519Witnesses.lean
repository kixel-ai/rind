module
import Rind.Portable.PanicFree
import Rind.Portable.WitnessMarks
import Rind.Portable.X25519Witnesses
import all Rind.FunsExternal
import all Rind.Portable.FunsExternal

#check_witness rind.portable.x25519_generate using rind.portable.witness.x25519Generate
#check_witness rind.portable.x25519_from_scalar using rind.portable.witness.x25519FromScalar
#check_witness rind.portable.x25519_from_scalar_panic_free using rind.portable.witness.x25519FromScalar
#check_witness rind.portable.x25519_pkcs8_panic_free using rind.portable.witness.x25519FromScalar
#check_witness rind.portable.x25519_public_key using rind.portable.witness.x25519Public
#check_witness rind.portable.x25519_agree using rind.portable.witness.x25519Agree
#check_witness rind.portable.x25519_public_key_new using rind.portable.witness.x25519PublicKeyNew
#check_witness rind.portable.x25519_new_agree using rind.portable.witness.x25519NewAgree
#check_witness rind.portable.x25519_agree_panic_free using rind.portable.witness.x25519Agree
