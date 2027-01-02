module
import Rind.Aarch64.AgreementWitnesses
import Rind.Aarch64.Generated.S2nCurve25519
import Rind.Aarch64.PanicFree
import Rind.Aarch64.WitnessMarks
import all Rind.Aarch64.Curve25519.AssemblyExternal
import all Rind.Aarch64.FunsExternal
import all Rind.FunsExternal

open rind.aarch64

#check_witness rind.aarch64.x25519_public_key using rind.aarch64.witness.x25519Public
  with [curve25519_x25519base_spec_generated]
#check_witness rind.aarch64.x25519_agree using rind.aarch64.witness.x25519Agree
#check_witness rind.aarch64.p256_public_key using rind.aarch64.witness.p256Public
#check_witness rind.aarch64.p384_public_key using rind.aarch64.witness.p384Public
#check_witness rind.aarch64.p384_agree using rind.aarch64.witness.p384Agree
#check_witness rind.aarch64.p521_agree using rind.aarch64.witness.p521Agree
#check_witness rind.aarch64.p521_shared_secret using rind.aarch64.witness.p521Secret
#check_witness rind.aarch64.p521_public_key using rind.aarch64.witness.p521Public
#check_witness rind.aarch64.x25519_public_key_new using rind.aarch64.witness.x25519PublicKeyNew
#check_witness rind.aarch64.x25519_new_agree using rind.aarch64.witness.x25519NewAgree
#check_witness rind.aarch64.p256_public_key_new using rind.aarch64.witness.p256PublicKeyNew
#check_witness rind.aarch64.p256_new_agree using rind.aarch64.witness.p256NewAgree
#check_witness rind.aarch64.p384_public_key_new using rind.aarch64.witness.p384PublicKeyNew
#check_witness rind.aarch64.p384_new_agree using rind.aarch64.witness.p384NewAgree
#check_witness rind.aarch64.p521_public_key_new using rind.aarch64.witness.p521PublicKeyNew
#check_witness rind.aarch64.p521_new_agree using rind.aarch64.witness.p521NewAgree
#check_witness rind.aarch64.x25519_agree_panic_free using rind.aarch64.witness.x25519Agree
#check_witness rind.aarch64.p384_agree_panic_free using rind.aarch64.witness.p384Agree
#check_witness rind.aarch64.p521_agree_panic_free using rind.aarch64.witness.p521Agree
