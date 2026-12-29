module
import Rind.Aarch64.AgreementWitnesses
import Rind.Aarch64.EcdsaPublicWitnesses
import Rind.Aarch64.Generated.S2nNist
import Rind.Aarch64.RngWitnesses
import Rind.Aarch64.VgCurveAudit
import Rind.Aarch64.VgP256Ct
import Rind.Aarch64.VgP384Ct
import Rind.Aarch64.VgSha512Audit
import Rind.Aarch64.WitnessMarks
import Rind.BvWitness
import Rind.SpecWitnesses
import all Rind.Aarch64.Checks.BvCertificates
import all Rind.Aarch64.FunsExternal
import all Rind.Aarch64.Nist.AssemblyExternal
import all Rind.FunsExternal

open rind.aarch64

private theorem discharge_witness_p256Generate (h : Runs) (hc : P256Checks)
    (hf : getrandom.Returns 32#usize) :
    hypotheses_of% p256_generate := witness.p256Generate h (runsP256 hc) hf

private theorem discharge_witness_p256FromScalar (h : Runs) (hc : P256Checks) :
    hypotheses_of% p256_from_scalar := witness.p256FromScalar h (runsP256 hc)

private theorem discharge_witness_p256Agree (h : Runs) (hc : P256Checks) :
    hypotheses_of% p256_agree := witness.p256Agree h (runsP256 hc)

private theorem discharge_witness_p384Generate (h : Runs) (hc : P384Checks)
    (hf : getrandom.Returns 48#usize) :
    hypotheses_of% p384_generate := witness.p384Generate h (runsP384 hc) hf

private theorem discharge_witness_p384FromScalar (h : Runs) (hc : P384Checks) :
    hypotheses_of% p384_from_scalar := witness.p384FromScalar h (runsP384 hc)

private theorem discharge_witness_p256EcdsaGenerate (h : Runs) (hv : P256Checks) (held : Held)
    (hf : getrandom.Returns 32#usize) :
    hypotheses_of% p256_ecdsa_generate := witness.p256EcdsaGenerate h (runsP256 hv) held hf

private theorem discharge_witness_p256EcdsaFromScalar (h : Runs) (hv : P256Checks) (held : Held) :
    hypotheses_of% p256_ecdsa_from_scalar_and_public_key :=
  witness.p256EcdsaFromScalar h (runsP256 hv) held

private theorem discharge_witness_p256EcdsaLoad (h : Runs) (hv : P256Checks) (held : Held) :
    hypotheses_of% p256_ecdsa_from_pkcs8 := witness.p256EcdsaLoad h (runsP256 hv) held

private theorem discharge_witness_p256EcdsaSign (h : Runs) (hv : P256Checks) (hs : witness.Sha256Checks)
    (hf : getrandom.Returns 16#usize) :
    hypotheses_of% p256_ecdsa_sign := witness.p256EcdsaSign h (runsP256 hv) hs hf

private theorem discharge_witness_p256EcdsaVerify (h : Runs) (hv : P256Checks) (hs : witness.Sha256Checks) :
    hypotheses_of% p256_ecdsa_key_pair_verify := witness.p256EcdsaVerify h (runsP256 hv) hs

private theorem discharge_witness_p256EcdsaNew (h : Runs) (hv : P256Checks) (hs : witness.Sha256Checks) :
    hypotheses_of% p256_ecdsa_public_key_new := witness.p256EcdsaNew h (runsP256 hv) hs

private theorem discharge_witness_p256EcdsaNewAsn1 (h : Runs) (hv : P256Checks) (hs : witness.Sha256Checks) :
    hypotheses_of% p256_ecdsa_public_key_new_asn1 := witness.p256EcdsaNewAsn1 h (runsP256 hv) hs

private theorem discharge_witness_p384EcdsaGenerate (h : Runs) (hv : P384Checks) (held : Held)
    (hf : getrandom.Returns 48#usize) :
    hypotheses_of% p384_ecdsa_generate := witness.p384EcdsaGenerate h (runsP384 hv) held hf

private theorem discharge_witness_p384EcdsaFromScalar (h : Runs) (hv : P384Checks) (held : Held) :
    hypotheses_of% p384_ecdsa_from_scalar_and_public_key :=
  witness.p384EcdsaFromScalar h (runsP384 hv) held

private theorem discharge_witness_p384EcdsaLoad (h : Runs) (hv : P384Checks) (held : Held) :
    hypotheses_of% p384_ecdsa_from_pkcs8 := witness.p384EcdsaLoad h (runsP384 hv) held

private theorem discharge_witness_p384EcdsaSign (h : Runs) (hv : P384Checks) (hs : Sha512Checks)
    (hf : getrandom.Returns 16#usize) :
    hypotheses_of% p384_ecdsa_sign := witness.p384EcdsaSign h (runsP384 hv) (runsSha512 hs) hf

private theorem discharge_witness_p384EcdsaVerify (h : Runs) (hv : P384Checks) (hs : Sha512Checks) :
    hypotheses_of% p384_ecdsa_key_pair_verify := witness.p384EcdsaVerify h (runsP384 hv) (runsSha512 hs)

private theorem discharge_witness_p384EcdsaNew (h : Runs) (hv : P384Checks) (hs : Sha512Checks) :
    hypotheses_of% p384_ecdsa_public_key_new := witness.p384EcdsaNew h (runsP384 hv) (runsSha512 hs)

private theorem discharge_witness_p384EcdsaNewAsn1 (h : Runs) (hv : P384Checks) (hs : Sha512Checks) :
    hypotheses_of% p384_ecdsa_public_key_new_asn1 := witness.p384EcdsaNewAsn1 h (runsP384 hv) (runsSha512 hs)

private theorem discharge_witness_p521EcdsaSign (h : Runs) (hs : Sha512Checks)
    (hf : getrandom.Returns 16#usize) :
    hypotheses_of% p521_ecdsa_sign := witness.p521EcdsaSign h (runsSha512 hs) hf

private theorem discharge_witness_p521EcdsaVerify (h : Runs) (hs : Sha512Checks) :
    hypotheses_of% p521_ecdsa_key_pair_verify := witness.p521EcdsaVerify h (runsSha512 hs)

private theorem discharge_witness_p521EcdsaNew (h : Runs) (hs : Sha512Checks) :
    hypotheses_of% p521_ecdsa_public_key_new := witness.p521EcdsaNew h (runsSha512 hs)

private theorem discharge_witness_p256EcdsaSha512Safe (h : Runs) (hv : P256Checks)
    (hs : Sha512Checks) :
    hypotheses_of% p256_ecdsa_sha512_verify_panic_free :=
  witness.p256EcdsaSha512Safe h (runsP256 hv) (runsSha512 hs)

private theorem discharge_witness_p384EcdsaSha256Safe (h : Runs) (hv : P384Checks)
    (hs : witness.Sha256Checks) :
    hypotheses_of% p384_ecdsa_sha256_verify_panic_free :=
  witness.p384EcdsaSha256Safe h (runsP384 hv) hs

private theorem discharge_witness_p256SigningPkcs8 (h : Runs) (hv : P256Checks) (held : Held) :
    hypotheses_of% p256_signing_pkcs8_panic_free := witness.p256SigningPkcs8 h (runsP256 hv) held

private theorem discharge_witness_p256SigningSec1 (h : Runs) (hv : P256Checks) (held : Held) :
    hypotheses_of% p256_signing_sec1_panic_free := witness.p256SigningSec1 h (runsP256 hv) held

private theorem discharge_witness_p256SigningScalar (h : Runs) (hv : P256Checks) (held : Held) :
    hypotheses_of% p256_signing_scalar_panic_free := witness.p256SigningScalar h (runsP256 hv) held

private theorem discharge_witness_p384SigningPkcs8 (h : Runs) (hv : P384Checks) (held : Held) :
    hypotheses_of% p384_signing_pkcs8_panic_free := witness.p384SigningPkcs8 h (runsP384 hv) held

private theorem discharge_witness_p384SigningSec1 (h : Runs) (hv : P384Checks) (held : Held) :
    hypotheses_of% p384_signing_sec1_panic_free := witness.p384SigningSec1 h (runsP384 hv) held

private theorem discharge_witness_p384SigningScalar (h : Runs) (hv : P384Checks) (held : Held) :
    hypotheses_of% p384_signing_scalar_panic_free := witness.p384SigningScalar h (runsP384 hv) held

private theorem discharge_witness_ecdsaSigningPkcs8 (h : Runs) (hv256 : P256Checks)
    (hv384 : P384Checks) (held : Held) :
    hypotheses_of% ecdsa_signing_pkcs8_panic_free :=
  witness.ecdsaSigningPkcs8 h (runsP256 hv256) (runsP384 hv384) held

private theorem discharge_witness_ecdsaSigningSec1 (h : Runs) (hv256 : P256Checks)
    (hv384 : P384Checks) (held : Held) :
    hypotheses_of% ecdsa_signing_sec1_panic_free :=
  witness.ecdsaSigningSec1 h (runsP256 hv256) (runsP384 hv384) held

private theorem discharge_witness_ecdsaSigningScalar (h : Runs) (hv256 : P256Checks)
    (hv384 : P384Checks) (held : Held) :
    hypotheses_of% ecdsa_signing_scalar_panic_free :=
  witness.ecdsaSigningScalar h (runsP256 hv256) (runsP384 hv384) held

#bv_witness rind.aarch64.p256_generate using discharge_witness_p256Generate with [rind.aarch64.aapcs64_call.vgp256]
#bv_witness rind.aarch64.p256_from_scalar using discharge_witness_p256FromScalar with [rind.aarch64.aapcs64_call.vgp256]
#bv_witness rind.aarch64.p256_from_scalar_panic_free using discharge_witness_p256FromScalar with [rind.aarch64.aapcs64_call.vgp256]
#bv_witness rind.aarch64.p256_from_pkcs8 using discharge_witness_p256FromScalar with [rind.aarch64.aapcs64_call.vgp256]
#bv_witness rind.aarch64.p256_from_sec1 using discharge_witness_p256FromScalar with [rind.aarch64.aapcs64_call.vgp256]
#bv_witness rind.aarch64.p256_agree using discharge_witness_p256Agree with [rind.aarch64.aapcs64_call.vgp256]
#bv_witness rind.aarch64.p384_generate using discharge_witness_p384Generate with [rind.aarch64.aapcs64_call.vgp384]
#bv_witness rind.aarch64.p384_from_scalar using discharge_witness_p384FromScalar with [rind.aarch64.aapcs64_call.vgp384]
#bv_witness rind.aarch64.p384_from_scalar_panic_free using discharge_witness_p384FromScalar with [rind.aarch64.aapcs64_call.vgp384]
#bv_witness rind.aarch64.p384_from_pkcs8 using discharge_witness_p384FromScalar with [rind.aarch64.aapcs64_call.vgp384]
#bv_witness rind.aarch64.p384_from_sec1 using discharge_witness_p384FromScalar with [rind.aarch64.aapcs64_call.vgp384]
#bv_witness rind.aarch64.p256_ecdsa_generate using discharge_witness_p256EcdsaGenerate with [rind.aarch64.aapcs64_call.vgp256]
#bv_witness rind.aarch64.p256_ecdsa_from_scalar_and_public_key using discharge_witness_p256EcdsaFromScalar with [
    rind.aarch64.aapcs64_call.vgp256]
#bv_witness rind.aarch64.p256_ecdsa_from_scalar_and_public_key_panic_free using discharge_witness_p256EcdsaFromScalar with [
    rind.aarch64.aapcs64_call.vgp256]
#bv_witness rind.aarch64.p256_ecdsa_from_pkcs8 using discharge_witness_p256EcdsaLoad with [rind.aarch64.aapcs64_call.vgp256]
#bv_witness rind.aarch64.p256_ecdsa_from_sec1 using discharge_witness_p256EcdsaLoad with [rind.aarch64.aapcs64_call.vgp256]
#bv_witness rind.aarch64.p256_ecdsa_sign using discharge_witness_p256EcdsaSign with [rind.aarch64.aapcs64_call.vgp256]
#check_witness rind.aarch64.p256_ecdsa_key_pair_public_key using rind.aarch64.witness.p256EcdsaPublic
#bv_witness rind.aarch64.p256_ecdsa_key_pair_verify using discharge_witness_p256EcdsaVerify with [
    rind.aarch64.bignum_add_p256_spec_generated, rind.aarch64.aapcs64_call.vgp256]
#bv_witness rind.aarch64.p256_ecdsa_public_key_new using discharge_witness_p256EcdsaNew with [rind.aarch64.aapcs64_call.vgp256]
#bv_witness rind.aarch64.p256_ecdsa_public_key_new_uncompressed using discharge_witness_p256EcdsaNew with [rind.aarch64.aapcs64_call.vgp256]
#bv_witness rind.aarch64.p256_ecdsa_spki_panic_free using discharge_witness_p256EcdsaNew with [rind.aarch64.aapcs64_call.vgp256]
#check_witness rind.der.der_to_fixed_correct using rind.witness.derToFixed
#bv_witness rind.aarch64.p256_ecdsa_public_key_new_asn1 using discharge_witness_p256EcdsaNewAsn1 with [
    rind.aarch64.aapcs64_call.vgp256]
#bv_witness rind.aarch64.p384_ecdsa_generate using discharge_witness_p384EcdsaGenerate with [rind.aarch64.aapcs64_call.vgp384]
#bv_witness rind.aarch64.p384_ecdsa_from_scalar_and_public_key using discharge_witness_p384EcdsaFromScalar with [
    rind.aarch64.aapcs64_call.vgp384]
#bv_witness rind.aarch64.p384_ecdsa_from_scalar_and_public_key_panic_free using discharge_witness_p384EcdsaFromScalar with [
    rind.aarch64.aapcs64_call.vgp384]
#bv_witness rind.aarch64.p384_ecdsa_from_pkcs8 using discharge_witness_p384EcdsaLoad with [rind.aarch64.aapcs64_call.vgp384]
#bv_witness rind.aarch64.p384_ecdsa_from_sec1 using discharge_witness_p384EcdsaLoad with [rind.aarch64.aapcs64_call.vgp384]
#bv_witness rind.aarch64.p384_ecdsa_sign using discharge_witness_p384EcdsaSign with [
    rind.aarch64.aapcs64_call.vgp384, rind.aarch64.aapcs64_call.vgsha512]
#check_witness rind.aarch64.p384_ecdsa_key_pair_public_key using rind.aarch64.witness.p384EcdsaPublic
#bv_witness rind.aarch64.p384_ecdsa_key_pair_verify using discharge_witness_p384EcdsaVerify with [
    rind.aarch64.bignum_add_p384_spec_generated, rind.aarch64.aapcs64_call.vgp384,
    rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.p384_ecdsa_public_key_new using discharge_witness_p384EcdsaNew with [
    rind.aarch64.aapcs64_call.vgp384, rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.p384_ecdsa_public_key_new_uncompressed using discharge_witness_p384EcdsaNew with [
    rind.aarch64.aapcs64_call.vgp384, rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.p384_ecdsa_spki_panic_free using discharge_witness_p384EcdsaNew with [
    rind.aarch64.aapcs64_call.vgp384, rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.p384_ecdsa_public_key_new_asn1 using discharge_witness_p384EcdsaNewAsn1 with [
    rind.aarch64.aapcs64_call.vgp384, rind.aarch64.aapcs64_call.vgsha512]
#check_witness rind.aarch64.p521_ecdsa_generate using rind.aarch64.witness.p521EcdsaGenerate
#check_witness rind.aarch64.p521_ecdsa_from_scalar_and_public_key using rind.aarch64.witness.p521EcdsaFromScalar
#check_witness rind.aarch64.p521_ecdsa_from_scalar_and_public_key_panic_free using rind.aarch64.witness.p521EcdsaFromScalar
#check_witness rind.aarch64.p521_ecdsa_from_pkcs8 using rind.aarch64.witness.p521EcdsaLoad
#check_witness rind.aarch64.p521_ecdsa_from_sec1 using rind.aarch64.witness.p521EcdsaLoad
#bv_witness rind.aarch64.p521_ecdsa_sign using discharge_witness_p521EcdsaSign with [aapcs64_call.vgsha512]
#check_witness rind.aarch64.p521_ecdsa_key_pair_public_key using rind.aarch64.witness.p521EcdsaPublic
#bv_witness rind.aarch64.p521_ecdsa_key_pair_verify using discharge_witness_p521EcdsaVerify with [rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.p521_ecdsa_public_key_new using discharge_witness_p521EcdsaNew with [rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.p521_ecdsa_public_key_new_uncompressed using discharge_witness_p521EcdsaNew with [rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.p521_ecdsa_spki_panic_free using discharge_witness_p521EcdsaNew with [rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.p521_ecdsa_public_key_new_asn1 using discharge_witness_p521EcdsaNew with [
    rind.aarch64.aapcs64_call.vgsha512]
#check_witness rind.aarch64.vg_ec_p256_public_key_ct using rind.aarch64.vg_ec_p256_public_key_ct.witness
#check_witness rind.aarch64.vg_ecdh_p256_ct using rind.aarch64.vg_ecdh_p256_ct.witness
#check_witness rind.aarch64.vg_ecdsa_p256_verify_ct using rind.aarch64.vg_ecdsa_p256_verify_ct.witness
#check_witness rind.aarch64.vg_ec_p384_public_key_ct using rind.aarch64.vg_ec_p384_public_key_ct.witness
#check_witness rind.aarch64.vg_ecdsa_p384_verify_ct using rind.aarch64.vg_ecdsa_p384_verify_ct.witness
#check_witness rind.aarch64.P521.Field.as_affine_spec using rind.aarch64.witness.p521AffineOfJacobian
#bv_witness rind.aarch64.p256_from_pkcs8_panic_free using discharge_witness_p256FromScalar with [rind.aarch64.aapcs64_call.vgp256]
#bv_witness rind.aarch64.p256_from_sec1_panic_free using discharge_witness_p256FromScalar with [rind.aarch64.aapcs64_call.vgp256]
#bv_witness rind.aarch64.p384_from_pkcs8_panic_free using discharge_witness_p384FromScalar with [rind.aarch64.aapcs64_call.vgp384]
#bv_witness rind.aarch64.p384_from_sec1_panic_free using discharge_witness_p384FromScalar with [rind.aarch64.aapcs64_call.vgp384]
#bv_witness rind.aarch64.p256_ecdsa_from_pkcs8_panic_free using discharge_witness_p256EcdsaLoad with [
    rind.aarch64.aapcs64_call.vgp256]
#bv_witness rind.aarch64.p256_ecdsa_from_sec1_panic_free using discharge_witness_p256EcdsaLoad with [
    rind.aarch64.aapcs64_call.vgp256]
#bv_witness rind.aarch64.p384_ecdsa_from_pkcs8_panic_free using discharge_witness_p384EcdsaLoad with [
    rind.aarch64.aapcs64_call.vgp384]
#bv_witness rind.aarch64.p384_ecdsa_from_sec1_panic_free using discharge_witness_p384EcdsaLoad with [
    rind.aarch64.aapcs64_call.vgp384]
#check_witness rind.aarch64.p521_ecdsa_from_pkcs8_panic_free using rind.aarch64.witness.p521EcdsaLoad
#check_witness rind.aarch64.p521_ecdsa_from_sec1_panic_free using rind.aarch64.witness.p521EcdsaLoad
#bv_witness rind.aarch64.p256_ecdsa_verify_panic_free using discharge_witness_p256EcdsaNew with [rind.aarch64.aapcs64_call.vgp256]
#bv_witness rind.aarch64.p256_ecdsa_verify_asn1_panic_free using discharge_witness_p256EcdsaNew with [
    rind.aarch64.aapcs64_call.vgp256]
#bv_witness rind.aarch64.p384_ecdsa_verify_panic_free using discharge_witness_p384EcdsaNew with [
    rind.aarch64.aapcs64_call.vgp384, rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.p384_ecdsa_verify_asn1_panic_free using discharge_witness_p384EcdsaNew with [
    rind.aarch64.aapcs64_call.vgp384, rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.p521_ecdsa_verify_panic_free using discharge_witness_p521EcdsaNew with [rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.p521_ecdsa_verify_asn1_panic_free using discharge_witness_p521EcdsaNew with [
    rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.p256_ecdsa_sha512_verify_panic_free using discharge_witness_p256EcdsaSha512Safe with [
    rind.aarch64.aapcs64_call.vgp256, rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.p256_ecdsa_sha512_spki_panic_free using discharge_witness_p256EcdsaSha512Safe with [
    rind.aarch64.aapcs64_call.vgp256, rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.p384_ecdsa_sha256_verify_panic_free using discharge_witness_p384EcdsaSha256Safe with [
    rind.aarch64.aapcs64_call.vgp384]
#bv_witness rind.aarch64.p384_ecdsa_sha256_spki_panic_free using discharge_witness_p384EcdsaSha256Safe with [
    rind.aarch64.aapcs64_call.vgp384]
#bv_witness rind.aarch64.p384_ecdsa_sha512_verify_panic_free using discharge_witness_p384EcdsaNew with [
    rind.aarch64.aapcs64_call.vgp384, rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.p384_ecdsa_sha512_spki_panic_free using discharge_witness_p384EcdsaNew with [
    rind.aarch64.aapcs64_call.vgp384, rind.aarch64.aapcs64_call.vgsha512]
#check_witness rind.aarch64.p521_ecdsa_sha256_verify_panic_free using rind.aarch64.witness.p521EcdsaSha256Safe
#check_witness rind.aarch64.p521_ecdsa_sha256_spki_panic_free using rind.aarch64.witness.p521EcdsaSha256Safe
#bv_witness rind.aarch64.p521_ecdsa_sha384_verify_panic_free using discharge_witness_p521EcdsaNew with [
    rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.p521_ecdsa_sha384_spki_panic_free using discharge_witness_p521EcdsaNew with [
    rind.aarch64.aapcs64_call.vgsha512]
#bv_witness rind.aarch64.p256_agree_panic_free using discharge_witness_p256Agree with [rind.aarch64.aapcs64_call.vgp256]
#bv_witness rind.aarch64.p256_signing_pkcs8_panic_free using discharge_witness_p256SigningPkcs8 with [
    rind.aarch64.aapcs64_call.vgp256]
#bv_witness rind.aarch64.p256_signing_sec1_panic_free using discharge_witness_p256SigningSec1 with [rind.aarch64.aapcs64_call.vgp256]
#bv_witness rind.aarch64.p256_signing_scalar_panic_free using discharge_witness_p256SigningScalar with [
    rind.aarch64.aapcs64_call.vgp256]
#bv_witness rind.aarch64.p384_signing_pkcs8_panic_free using discharge_witness_p384SigningPkcs8 with [
    rind.aarch64.aapcs64_call.vgp384]
#bv_witness rind.aarch64.p384_signing_sec1_panic_free using discharge_witness_p384SigningSec1 with [rind.aarch64.aapcs64_call.vgp384]
#bv_witness rind.aarch64.p384_signing_scalar_panic_free using discharge_witness_p384SigningScalar with [
    rind.aarch64.aapcs64_call.vgp384]
#check_witness rind.aarch64.p521_signing_pkcs8_panic_free using rind.aarch64.witness.p521SigningPkcs8
#check_witness rind.aarch64.p521_signing_sec1_panic_free using rind.aarch64.witness.p521SigningSec1
#check_witness rind.aarch64.p521_signing_scalar_panic_free using rind.aarch64.witness.p521SigningScalar
#bv_witness rind.aarch64.ecdsa_signing_pkcs8_panic_free using discharge_witness_ecdsaSigningPkcs8 with [
    rind.aarch64.aapcs64_call.vgp256, rind.aarch64.aapcs64_call.vgp384]
#bv_witness rind.aarch64.ecdsa_signing_sec1_panic_free using discharge_witness_ecdsaSigningSec1 with [
    rind.aarch64.aapcs64_call.vgp256, rind.aarch64.aapcs64_call.vgp384]
#bv_witness rind.aarch64.ecdsa_signing_scalar_panic_free using discharge_witness_ecdsaSigningScalar with [
    rind.aarch64.aapcs64_call.vgp256, rind.aarch64.aapcs64_call.vgp384]
