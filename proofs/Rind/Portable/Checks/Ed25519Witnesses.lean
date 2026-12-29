module
import Rind.Portable.Edwards.Ed25519Witnesses
import Rind.Portable.Edwards32.Ed25519Witnesses
import Rind.Portable.WitnessMarks
import all Rind.FunsExternal
import all Rind.Portable.FunsExternal

#check_witness rind.portable.edwards.ed25519_generate using rind.portable.edwards.witness.ed25519Generate
#check_witness rind.portable.edwards.ed25519_from_seed_and_public_key using rind.portable.edwards.witness.ed25519Load
#check_witness rind.portable.edwards.ed25519_sign using rind.portable.edwards.witness.edSign
#check_witness rind.portable.edwards.ed25519_key_pair_public_key using rind.portable.edwards.witness.edPublic
#check_witness rind.portable.edwards.ed25519_key_pair_verify using rind.portable.edwards.witness.edVerify
#check_witness rind.portable.edwards.ed25519_public_key_new using rind.portable.edwards.witness.ed25519Parse
#check_witness rind.portable.edwards.ed25519_pkcs8_panic_free using rind.portable.edwards.witness.ed25519Parse
#check_witness rind.portable.edwards.ed25519_spki_panic_free using rind.portable.edwards.witness.ed25519Parse
#check_witness rind.portable.edwards.ed25519_verify_panic_free using rind.portable.edwards.witness.ed25519Parse
#check_witness rind.portable.edwards32.ed25519_generate using rind.portable.edwards32.witness.ed25519Generate
#check_witness rind.portable.edwards32.ed25519_from_seed_and_public_key using rind.portable.edwards32.witness.ed25519Load
#check_witness rind.portable.edwards32.ed25519_sign using rind.portable.edwards32.witness.edSign
#check_witness rind.portable.edwards32.ed25519_key_pair_public_key using rind.portable.edwards32.witness.edPublic
#check_witness rind.portable.edwards32.ed25519_key_pair_verify using rind.portable.edwards32.witness.edVerify
#check_witness rind.portable.edwards32.ed25519_public_key_new using rind.portable.edwards32.witness.ed25519Parse
#check_witness rind.portable.edwards32.ed25519_pkcs8_panic_free using rind.portable.edwards32.witness.ed25519Parse
#check_witness rind.portable.edwards32.ed25519_spki_panic_free using rind.portable.edwards32.witness.ed25519Parse
#check_witness rind.portable.edwards32.ed25519_verify_panic_free using rind.portable.edwards32.witness.ed25519Parse
