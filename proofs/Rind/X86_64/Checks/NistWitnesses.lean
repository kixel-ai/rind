module
import Rind.SpecWitnesses
import Rind.X86_64.AssemblyWitnesses
import Rind.X86_64.P384SignatureAudit
import Rind.X86_64.VgP256Ct
import Rind.X86_64.VgP384Ct
import Rind.X86_64.WitnessMarks
import all Rind.FunsExternal
import all Rind.X86_64.FunsExternal
import all Rind.X86_64.Hash.FunsExternal
import all Rind.X86_64.Nist.AssemblyExternal

open rind.x86_64

private theorem discharge_witness_p384EcdsaSign (h : Runs) (hv : RunsP384) (hs : RunsSha512)
    (hf : getrandom.Returns 16#usize) :
    hypotheses_of% p384_ecdsa_sign := witness.p384EcdsaSign h hv (runsHmac512 hs) hf

private theorem discharge_witness_p521EcdsaSign (h : Runs) (hs : RunsSha512)
    (hf : getrandom.Returns 16#usize) :
    hypotheses_of% p521_ecdsa_sign := witness.p521EcdsaSign h (runsHmac512 hs) hf

#check_witness rind.x86_64.p256_ecdsa_generate using rind.x86_64.witness.p256EcdsaGenerate
#check_witness rind.x86_64.p256_ecdsa_from_scalar_and_public_key using rind.x86_64.witness.p256EcdsaFromScalar
#check_witness rind.x86_64.p256_ecdsa_from_scalar_and_public_key_panic_free using rind.x86_64.witness.p256EcdsaFromScalar
#check_witness rind.x86_64.p256_ecdsa_from_pkcs8 using rind.x86_64.witness.p256EcdsaLoad
#check_witness rind.x86_64.p256_ecdsa_from_sec1 using rind.x86_64.witness.p256EcdsaLoad
#check_witness rind.x86_64.p256_ecdsa_sign using rind.x86_64.witness.p256EcdsaSign
#check_witness rind.x86_64.p256_ecdsa_key_pair_public_key using rind.x86_64.witness.p256EcdsaPublic
#check_witness rind.x86_64.p256_ecdsa_key_pair_verify using rind.x86_64.witness.p256EcdsaVerify
#check_witness rind.x86_64.p256_ecdsa_public_key_new using rind.x86_64.witness.p256EcdsaNew
#check_witness rind.x86_64.p256_ecdsa_public_key_new_uncompressed using rind.x86_64.witness.p256EcdsaNew
#check_witness rind.x86_64.p256_ecdsa_spki_panic_free using rind.x86_64.witness.p256EcdsaNew
#check_witness rind.der.der_to_fixed_correct using rind.witness.derToFixed
#check_witness rind.x86_64.p256_ecdsa_public_key_new_asn1 using rind.x86_64.witness.p256EcdsaNewAsn1
#check_witness rind.x86_64.p384_ecdsa_generate using rind.x86_64.witness.p384EcdsaGenerate
#check_witness rind.x86_64.p384_ecdsa_from_scalar_and_public_key using rind.x86_64.witness.p384EcdsaFromScalar
#check_witness rind.x86_64.p384_ecdsa_from_scalar_and_public_key_panic_free using rind.x86_64.witness.p384EcdsaFromScalar
#check_witness rind.x86_64.p384_ecdsa_from_pkcs8 using rind.x86_64.witness.p384EcdsaLoad
#check_witness rind.x86_64.p384_ecdsa_from_sec1 using rind.x86_64.witness.p384EcdsaLoad
#check_witness rind.x86_64.p384_ecdsa_sign using discharge_witness_p384EcdsaSign with [sysv_x86_64_call.vghmac]
#check_witness rind.x86_64.p384_ecdsa_sign_closed using rind.x86_64.witness.p384EcdsaSignClosed
#check_witness rind.x86_64.p384_ecdsa_key_pair_public_key using rind.x86_64.witness.p384EcdsaPublic
#check_witness rind.x86_64.p384_ecdsa_key_pair_verify using rind.x86_64.witness.p384EcdsaVerify
#check_witness rind.x86_64.p384_ecdsa_public_key_new using rind.x86_64.witness.p384EcdsaNew
#check_witness rind.x86_64.p384_ecdsa_public_key_new_uncompressed using rind.x86_64.witness.p384EcdsaNew
#check_witness rind.x86_64.p384_ecdsa_spki_panic_free using rind.x86_64.witness.p384EcdsaNew
#check_witness rind.x86_64.p384_ecdsa_public_key_new_asn1 using rind.x86_64.witness.p384EcdsaNewAsn1
#check_witness rind.x86_64.p521_ecdsa_generate using rind.x86_64.witness.p521EcdsaGenerate
#check_witness rind.x86_64.p521_ecdsa_from_scalar_and_public_key using rind.x86_64.witness.p521EcdsaFromScalar
#check_witness rind.x86_64.p521_ecdsa_from_scalar_and_public_key_panic_free using rind.x86_64.witness.p521EcdsaFromScalar
#check_witness rind.x86_64.p521_ecdsa_from_pkcs8 using rind.x86_64.witness.p521EcdsaLoad
#check_witness rind.x86_64.p521_ecdsa_from_sec1 using rind.x86_64.witness.p521EcdsaLoad
#check_witness rind.x86_64.p521_ecdsa_sign using discharge_witness_p521EcdsaSign with [sysv_x86_64_call.vghmac]
#check_witness rind.x86_64.p521_ecdsa_key_pair_public_key using rind.x86_64.witness.p521EcdsaPublic
#check_witness rind.x86_64.p521_ecdsa_key_pair_verify using rind.x86_64.witness.p521EcdsaVerify
#check_witness rind.x86_64.p521_ecdsa_public_key_new using rind.x86_64.witness.p521EcdsaNew
#check_witness rind.x86_64.p521_ecdsa_public_key_new_uncompressed using rind.x86_64.witness.p521EcdsaNew
#check_witness rind.x86_64.p521_ecdsa_spki_panic_free using rind.x86_64.witness.p521EcdsaNew
#check_witness rind.x86_64.p521_ecdsa_public_key_new_asn1 using rind.x86_64.witness.p521EcdsaNew
#check_witness rind.x86_64.P256Base.tabulated using rind.x86_64.witness.assembly.tabulated
#check_witness rind.x86_64.vg_ecdh_p256_ifma_ct using rind.x86_64.vg_ecdh_p256_ifma_ct.witness
#check_witness rind.x86_64.vg_ecdh_p256_adx_ct using rind.x86_64.vg_ecdh_p256_adx_ct.witness
#check_witness rind.x86_64.vg_ec_p256_public_key_adx_ct using rind.x86_64.vg_ec_p256_public_key_adx_ct.witness
#check_witness rind.x86_64.vg_ecdsa_p256_verify_adx_ct using rind.x86_64.vg_ecdsa_p256_verify_adx_ct.witness
#check_witness rind.x86_64.vg_ecdsa_p256_verify_ifma_ct using rind.x86_64.vg_ecdsa_p256_verify_ifma_ct.witness
#check_witness rind.x86_64.vg_ec_p384_public_key_ct using rind.x86_64.vg_ec_p384_public_key_ct.witness
#check_witness rind.x86_64.vg_ec_p384_public_key_avx2_ct using rind.x86_64.vg_ec_p384_public_key_avx2_ct.witness
#check_witness rind.x86_64.vg_ecdsa_p384_verify_avx2_ct using rind.x86_64.vg_ecdsa_p384_verify_avx2_ct.witness
#check_witness rind.x86_64.P521.Field.as_affine_spec using rind.x86_64.witness.p521AffineOfJacobian
#check_witness rind.x86_64.p256_ecdsa_from_pkcs8_panic_free using rind.x86_64.witness.p256EcdsaLoad
#check_witness rind.x86_64.p256_ecdsa_from_sec1_panic_free using rind.x86_64.witness.p256EcdsaLoad
#check_witness rind.x86_64.p384_ecdsa_from_pkcs8_panic_free using rind.x86_64.witness.p384EcdsaLoad
#check_witness rind.x86_64.p384_ecdsa_from_sec1_panic_free using rind.x86_64.witness.p384EcdsaLoad
#check_witness rind.x86_64.p521_ecdsa_from_pkcs8_panic_free using rind.x86_64.witness.p521EcdsaLoad
#check_witness rind.x86_64.p521_ecdsa_from_sec1_panic_free using rind.x86_64.witness.p521EcdsaLoad
#check_witness rind.x86_64.p256_ecdsa_verify_panic_free using rind.x86_64.witness.p256EcdsaNew
#check_witness rind.x86_64.p256_ecdsa_verify_asn1_panic_free using rind.x86_64.witness.p256EcdsaNew
#check_witness rind.x86_64.p384_ecdsa_verify_panic_free using rind.x86_64.witness.p384EcdsaNew
#check_witness rind.x86_64.p384_ecdsa_verify_asn1_panic_free using rind.x86_64.witness.p384EcdsaNew
#check_witness rind.x86_64.p521_ecdsa_verify_panic_free using rind.x86_64.witness.p521EcdsaNew
#check_witness rind.x86_64.p521_ecdsa_verify_asn1_panic_free using rind.x86_64.witness.p521EcdsaNew
#check_witness rind.x86_64.p256_ecdsa_sha512_verify_panic_free using rind.x86_64.witness.p256EcdsaSha512Safe
#check_witness rind.x86_64.p256_ecdsa_sha512_spki_panic_free using rind.x86_64.witness.p256EcdsaSha512Safe
#check_witness rind.x86_64.p384_ecdsa_sha256_verify_panic_free using rind.x86_64.witness.p384EcdsaSha256Safe
#check_witness rind.x86_64.p384_ecdsa_sha256_spki_panic_free using rind.x86_64.witness.p384EcdsaSha256Safe
#check_witness rind.x86_64.p384_ecdsa_sha512_verify_panic_free using rind.x86_64.witness.p384EcdsaNew
#check_witness rind.x86_64.p384_ecdsa_sha512_spki_panic_free using rind.x86_64.witness.p384EcdsaNew
#check_witness rind.x86_64.p521_ecdsa_sha256_verify_panic_free using rind.x86_64.witness.p521EcdsaSha256Safe
#check_witness rind.x86_64.p521_ecdsa_sha256_spki_panic_free using rind.x86_64.witness.p521EcdsaSha256Safe
#check_witness rind.x86_64.p521_ecdsa_sha384_verify_panic_free using rind.x86_64.witness.p521EcdsaNew
#check_witness rind.x86_64.p521_ecdsa_sha384_spki_panic_free using rind.x86_64.witness.p521EcdsaNew
#check_witness rind.x86_64.p256_signing_pkcs8_panic_free using rind.x86_64.witness.p256SigningPkcs8
#check_witness rind.x86_64.p256_signing_sec1_panic_free using rind.x86_64.witness.p256SigningSec1
#check_witness rind.x86_64.p256_signing_scalar_panic_free using rind.x86_64.witness.p256SigningScalar
#check_witness rind.x86_64.p384_signing_pkcs8_panic_free using rind.x86_64.witness.p384SigningPkcs8
#check_witness rind.x86_64.p384_signing_sec1_panic_free using rind.x86_64.witness.p384SigningSec1
#check_witness rind.x86_64.p384_signing_scalar_panic_free using rind.x86_64.witness.p384SigningScalar
#check_witness rind.x86_64.p521_signing_pkcs8_panic_free using rind.x86_64.witness.p521SigningPkcs8
#check_witness rind.x86_64.p521_signing_sec1_panic_free using rind.x86_64.witness.p521SigningSec1
#check_witness rind.x86_64.p521_signing_scalar_panic_free using rind.x86_64.witness.p521SigningScalar
#check_witness rind.x86_64.ecdsa_signing_pkcs8_panic_free using rind.x86_64.witness.ecdsaSigningPkcs8
#check_witness rind.x86_64.ecdsa_signing_sec1_panic_free using rind.x86_64.witness.ecdsaSigningSec1
#check_witness rind.x86_64.ecdsa_signing_scalar_panic_free using rind.x86_64.witness.ecdsaSigningScalar
