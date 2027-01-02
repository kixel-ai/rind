module
import Rind.Portable.MlDsaApiWitnesses
import Rind.Portable.WitnessMarks
import all Rind.FunsExternal
import all Rind.Portable.FunsExternal

theorem rind.portable.witness.dsa.ownedNewRoot :
    hypotheses_of% rind.portable.MlDsaVerify.Owned.new := by trivial
#check_witness rind.portable.MlDsaVerify.Owned.new using rind.portable.witness.dsa.ownedNewRoot

theorem rind.portable.witness.dsa.signs44Root :
    hypotheses_of% rind.portable.witness.dsa.signs44 := by trivial
#check_witness rind.portable.witness.dsa.signs44 using rind.portable.witness.dsa.signs44Root
theorem rind.portable.witness.dsa.signs65Root :
    hypotheses_of% rind.portable.witness.dsa.signs65 := by trivial
#check_witness rind.portable.witness.dsa.signs65 using rind.portable.witness.dsa.signs65Root
theorem rind.portable.witness.dsa.signs87Root :
    hypotheses_of% rind.portable.witness.dsa.signs87 := by trivial
#check_witness rind.portable.witness.dsa.signs87 using rind.portable.witness.dsa.signs87Root

#check_witness rind.portable.MlDsaKeygen.keygen_44 using rind.portable.witness.dsa.keygen44
#check_witness rind.portable.MlDsaKeygen.keygen_65 using rind.portable.witness.dsa.keygen65
#check_witness rind.portable.MlDsaKeygen.keygen_87 using rind.portable.witness.dsa.keygen87
#check_witness rind.portable.MlDsaKeyPair.from_seed_44 using rind.portable.witness.dsa.seeded44
#check_witness rind.portable.MlDsaKeyPair.from_seed_65 using rind.portable.witness.dsa.seeded65
#check_witness rind.portable.MlDsaKeyPair.from_seed_87 using rind.portable.witness.dsa.seeded87
#check_witness rind.portable.MlDsaKeyPair.generate_44 using rind.portable.witness.dsa.generateExact44
#check_witness rind.portable.MlDsaKeyPair.generate_65 using rind.portable.witness.dsa.generateExact65
#check_witness rind.portable.MlDsaKeyPair.generate_87 using rind.portable.witness.dsa.generateExact87
#check_witness rind.portable.MlDsaKeyPair.from_seed_44_returns using rind.portable.witness.dsa.fromSeed44
#check_witness rind.portable.MlDsaKeyPair.from_seed_65_returns using rind.portable.witness.dsa.fromSeed65
#check_witness rind.portable.MlDsaKeyPair.from_seed_87_returns using rind.portable.witness.dsa.fromSeed87
#check_witness rind.portable.MlDsaKeyPair.generate_44_returns using rind.portable.witness.dsa.generate44
#check_witness rind.portable.MlDsaKeyPair.generate_65_returns using rind.portable.witness.dsa.generate65
#check_witness rind.portable.MlDsaKeyPair.generate_87_returns using rind.portable.witness.dsa.generate87
#check_witness rind.portable.MlDsaLoad.from_secret_key_44 using rind.portable.witness.dsa.loadSecret44
#check_witness rind.portable.MlDsaLoad.from_secret_key_65 using rind.portable.witness.dsa.loadSecret65
#check_witness rind.portable.MlDsaLoad.from_secret_key_87 using rind.portable.witness.dsa.loadSecret87
#check_witness rind.portable.MlDsaLoad.from_secret_key_44_returns using rind.portable.witness.dsa.fromSecret44
#check_witness rind.portable.MlDsaLoad.from_secret_key_65_returns using rind.portable.witness.dsa.fromSecret65
#check_witness rind.portable.MlDsaLoad.from_secret_key_87_returns using rind.portable.witness.dsa.fromSecret87
#check_witness rind.portable.MlDsaLoad.keyGen_loads using rind.portable.witness.dsa.loadsKey
#check_witness rind.portable.MlDsaStream.sign_mu using rind.portable.witness.dsa.streamSign
#check_witness rind.portable.MlDsaStream.verify_mu using rind.portable.witness.dsa.streamVerify
#check_witness rind.portable.MlDsaStream.sign_eq using rind.portable.witness.dsa.streamSignEq
#check_witness rind.portable.MlDsaStream.verify_eq using rind.portable.witness.dsa.streamEq
#check_witness rind.portable.MlDsaPkcs8.from_pkcs8_44 using rind.portable.witness.dsa.pkcs44
#check_witness rind.portable.MlDsaPkcs8.from_pkcs8_65 using rind.portable.witness.dsa.pkcs65
#check_witness rind.portable.MlDsaPkcs8.from_pkcs8_87 using rind.portable.witness.dsa.pkcs87
#check_witness rind.portable.MlDsaSpki.from_spki_44 using rind.portable.witness.dsa.spki44
#check_witness rind.portable.MlDsaSpki.from_spki_65 using rind.portable.witness.dsa.spki65
#check_witness rind.portable.MlDsaSpki.from_spki_87 using rind.portable.witness.dsa.spki87
#check_witness rind.portable.MlDsaSpki.loads_der using rind.portable.witness.dsa.loadsDer
#check_witness rind.portable.MlDsaSpki.holds_verifies using rind.portable.witness.dsa.holdsVerifies
#check_witness rind.portable.MlDsaSignFips.sign_mu_44 using rind.portable.witness.dsa.signMuExact44
#check_witness rind.portable.MlDsaSignFips.sign_mu_65 using rind.portable.witness.dsa.signMuExact65
#check_witness rind.portable.MlDsaSignFips.sign_mu_87 using rind.portable.witness.dsa.signMuExact87
#check_witness rind.portable.MlDsaSignFips.sign_mu_44_returns using rind.portable.witness.dsa.signMuReturns44
#check_witness rind.portable.MlDsaSignFips.sign_mu_65_returns using rind.portable.witness.dsa.signMuReturns65
#check_witness rind.portable.MlDsaSignFips.sign_mu_87_returns using rind.portable.witness.dsa.signMuReturns87
#check_witness rind.portable.MlDsaSignApi.sign_44 using rind.portable.witness.dsa.signContext44
#check_witness rind.portable.MlDsaSignApi.sign_65 using rind.portable.witness.dsa.signContext65
#check_witness rind.portable.MlDsaSignApi.sign_87 using rind.portable.witness.dsa.signContext87
#check_witness rind.portable.MlDsaSignApi.sign_44_returns using rind.portable.witness.dsa.signReturns44
#check_witness rind.portable.MlDsaSignApi.sign_65_returns using rind.portable.witness.dsa.signReturns65
#check_witness rind.portable.MlDsaSignApi.sign_87_returns using rind.portable.witness.dsa.signReturns87
#check_witness rind.portable.MlDsaVerifyFips.verify_mu_44 using rind.portable.witness.dsa.verifyMu44
#check_witness rind.portable.MlDsaVerifyFips.verify_mu_65 using rind.portable.witness.dsa.verifyMu65
#check_witness rind.portable.MlDsaVerifyFips.verify_mu_87 using rind.portable.witness.dsa.verifyMu87
#check_witness rind.portable.MlDsaVerifyFips.verify_internal_44 using rind.portable.witness.dsa.internal44
#check_witness rind.portable.MlDsaVerifyFips.verify_internal_44_returns using rind.portable.witness.dsa.internalReturns44
#check_witness rind.portable.MlDsaVerifyFips.verify_internal_65 using rind.portable.witness.dsa.internal65
#check_witness rind.portable.MlDsaVerifyFips.verify_internal_65_returns using rind.portable.witness.dsa.internalReturns65
#check_witness rind.portable.MlDsaVerifyFips.verify_internal_87 using rind.portable.witness.dsa.internal87
#check_witness rind.portable.MlDsaVerifyFips.verify_internal_87_returns using rind.portable.witness.dsa.internalReturns87
#check_witness rind.portable.MlDsaApi.verify_44 using rind.portable.witness.dsa.verify44
#check_witness rind.portable.MlDsaApi.verify_44_returns using rind.portable.witness.dsa.verifyReturns44
#check_witness rind.portable.MlDsaApi.verify_65 using rind.portable.witness.dsa.verify65
#check_witness rind.portable.MlDsaApi.verify_65_returns using rind.portable.witness.dsa.verifyReturns65
#check_witness rind.portable.MlDsaApi.verify_87 using rind.portable.witness.dsa.verify87
#check_witness rind.portable.MlDsaApi.verify_87_returns using rind.portable.witness.dsa.verifyReturns87
#check_witness rind.portable.MlDsaApi.new_44 using rind.portable.witness.dsa.newKey44
#check_witness rind.portable.MlDsaApi.new_65 using rind.portable.witness.dsa.newKey65
#check_witness rind.portable.MlDsaApi.new_87 using rind.portable.witness.dsa.newKey87
#check_witness rind.portable.mldsa_public_key_new_panic_free using rind.portable.witness.dsa.newPanicFree
#check_witness rind.portable.mldsa_public_key_from_spki_panic_free using rind.portable.witness.dsa.spkiPanicFree
#check_witness rind.portable.mldsa44_verify_panic_free using rind.portable.witness.dsa.verifyReturns44
#check_witness rind.portable.mldsa65_verify_panic_free using rind.portable.witness.dsa.verifyReturns65
#check_witness rind.portable.mldsa87_verify_panic_free using rind.portable.witness.dsa.verifyReturns87
#check_witness rind.portable.mldsa44_stream_verify_panic_free using rind.portable.witness.dsa.streamSafe44
#check_witness rind.portable.mldsa65_stream_verify_panic_free using rind.portable.witness.dsa.streamSafe65
#check_witness rind.portable.mldsa87_stream_verify_panic_free using rind.portable.witness.dsa.streamSafe87
#check_witness rind.portable.mldsa44_from_secret_key_panic_free using rind.portable.witness.dsa.fromSecret44
#check_witness rind.portable.mldsa65_from_secret_key_panic_free using rind.portable.witness.dsa.fromSecret65
#check_witness rind.portable.mldsa87_from_secret_key_panic_free using rind.portable.witness.dsa.fromSecret87
#check_witness rind.portable.mldsa44_from_pkcs8_panic_free using rind.portable.witness.dsa.pkcs44
#check_witness rind.portable.mldsa65_from_pkcs8_panic_free using rind.portable.witness.dsa.pkcs65
#check_witness rind.portable.mldsa87_from_pkcs8_panic_free using rind.portable.witness.dsa.pkcs87

#check_witness rind.portable.MlDsaApi.context_new_spec using rind.portable.witness.dsa.contextNew
