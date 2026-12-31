module
import Rind.Mcu.Edwards.Ed25519Witnesses
import Rind.Mcu.WitnessMarks
import all Rind.FunsExternal
import all Rind.Mcu.FunsExternal

#check_witness rind.mcu.edwards.ed25519_generate using rind.mcu.edwards.witness.ed25519Generate
#check_witness rind.mcu.edwards.ed25519_from_seed_and_public_key using rind.mcu.edwards.witness.ed25519Load
#check_witness rind.mcu.edwards.ed25519_sign using rind.mcu.edwards.witness.edSign
#check_witness rind.mcu.edwards.ed25519_key_pair_public_key using rind.mcu.edwards.witness.edPublic
#check_witness rind.mcu.edwards.ed25519_key_pair_verify using rind.mcu.edwards.witness.edVerify
#check_witness rind.mcu.edwards.ed25519_public_key_new using rind.mcu.edwards.witness.ed25519Parse
#check_witness rind.mcu.edwards.ed25519_pkcs8_panic_free using rind.mcu.edwards.witness.ed25519Parse
#check_witness rind.mcu.edwards.ed25519_spki_panic_free using rind.mcu.edwards.witness.ed25519Parse
#check_witness rind.mcu.edwards.ed25519_verify_panic_free using rind.mcu.edwards.witness.ed25519Parse
