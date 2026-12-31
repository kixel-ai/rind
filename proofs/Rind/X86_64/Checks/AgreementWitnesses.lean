module
import Rind.X86_64.AgreementWitnesses
import Rind.X86_64.AnyKeyWitness
import Rind.X86_64.WitnessMarks
import all Rind.FunsExternal
import all Rind.X86_64.Curve25519.AssemblyExternal
import all Rind.X86_64.FunsExternal
import all Rind.X86_64.Hash.FunsExternal
import all Rind.X86_64.Nist.AssemblyExternal
import all Rind.X86_64.Rsa.AssemblyExternal

#check_witness rind.x86_64.x25519_generate_s2n using rind.x86_64.witness.x25519GenerateS2n
#check_witness rind.x86_64.x25519_from_scalar_s2n using rind.x86_64.witness.x25519FromScalarS2n
#check_witness rind.x86_64.x25519_public_key using rind.x86_64.witness.x25519Public
#check_witness rind.x86_64.x25519_public_key_s2n using rind.x86_64.witness.x25519PublicS2n
#check_witness rind.x86_64.x25519_agree using rind.x86_64.witness.x25519Agree
#check_witness rind.x86_64.x25519_agree_s2n using rind.x86_64.witness.x25519AgreeS2n
#check_witness rind.x86_64.p256_public_key using rind.x86_64.witness.p256Public
#check_witness rind.x86_64.p256_agree using rind.x86_64.witness.p256Agree
#check_witness rind.x86_64.p384_public_key using rind.x86_64.witness.p384Public
#check_witness rind.x86_64.p384_agree using rind.x86_64.witness.p384Agree
#check_witness rind.x86_64.p521_agree using rind.x86_64.witness.p521Agree
#check_witness rind.x86_64.p521_shared_secret using rind.x86_64.witness.p521Secret
#check_witness rind.x86_64.p521_public_key using rind.x86_64.witness.p521Public
#check_witness rind.x86_64.x25519_public_key_new using rind.x86_64.witness.x25519PublicKeyNew
#check_witness rind.x86_64.x25519_new_agree using rind.x86_64.witness.x25519NewAgree
#check_witness rind.x86_64.p256_public_key_new using rind.x86_64.witness.p256PublicKeyNew
#check_witness rind.x86_64.p256_new_agree using rind.x86_64.witness.p256NewAgree
#check_witness rind.x86_64.p384_public_key_new using rind.x86_64.witness.p384PublicKeyNew
#check_witness rind.x86_64.p384_new_agree using rind.x86_64.witness.p384NewAgree
#check_witness rind.x86_64.p521_public_key_new using rind.x86_64.witness.p521PublicKeyNew
#check_witness rind.x86_64.p521_new_agree using rind.x86_64.witness.p521NewAgree
#check_witness rind.x86_64.anyKey.from_pkcs8_panic_free using rind.x86_64.witness.anyKeyLoad
#check_witness rind.x86_64.x25519_agree_panic_free using rind.x86_64.witness.x25519Agree
#check_witness rind.x86_64.p256_agree_panic_free using rind.x86_64.witness.p256Agree
#check_witness rind.x86_64.p384_agree_panic_free using rind.x86_64.witness.p384Agree
#check_witness rind.x86_64.p521_agree_panic_free using rind.x86_64.witness.p521Agree
