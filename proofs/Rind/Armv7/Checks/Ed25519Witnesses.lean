module
import Rind.Armv7.Ed25519Witnesses
import Rind.Armv7.WitnessMarks
import all Rind.Armv7.Curve25519.FunsExternal
import all Rind.Armv7.FunsExternal
import all Rind.FunsExternal

#check_witness rind.armv7.ed25519_generate using rind.armv7.witness.ed25519Generate
#check_witness rind.armv7.ed25519_from_seed_and_public_key using rind.armv7.witness.ed25519Load
#check_witness rind.armv7.ed25519_sign using rind.armv7.witness.edSign
#check_witness rind.armv7.ed25519_key_pair_public_key using rind.armv7.witness.edPublic
#check_witness rind.armv7.ed25519_key_pair_verify using rind.armv7.witness.edVerify
#check_witness rind.armv7.ed25519_public_key_new using rind.armv7.witness.ed25519Parse
#check_witness rind.armv7.ed25519_pkcs8_panic_free using rind.armv7.witness.ed25519Parse
#check_witness rind.armv7.ed25519_spki_panic_free using rind.armv7.witness.ed25519Parse
#check_witness rind.armv7.ed25519_verify_panic_free using rind.armv7.witness.ed25519Parse
