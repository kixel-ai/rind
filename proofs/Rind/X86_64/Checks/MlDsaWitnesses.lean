module
import Rind.X86_64.AssemblyWitnesses
import Rind.X86_64.MlDsaApiWitnesses
import Rind.X86_64.MlDsaWitnesses
import Rind.X86_64.WitnessMarks
import all Rind.FunsExternal
import all Rind.X86_64.FunsExternal

theorem rind.x86_64.witness.dsa.ownedNewRoot :
    hypotheses_of% rind.x86_64.MlDsaVerify.Owned.new := by trivial
#check_witness rind.x86_64.MlDsaVerify.Owned.new using rind.x86_64.witness.dsa.ownedNewRoot

theorem rind.x86_64.witness.dsa.signs44Root :
    hypotheses_of% rind.x86_64.witness.dsa.signs44 := by trivial
#check_witness rind.x86_64.witness.dsa.signs44 using rind.x86_64.witness.dsa.signs44Root
theorem rind.x86_64.witness.dsa.signs65Root :
    hypotheses_of% rind.x86_64.witness.dsa.signs65 := by trivial
#check_witness rind.x86_64.witness.dsa.signs65 using rind.x86_64.witness.dsa.signs65Root
theorem rind.x86_64.witness.dsa.signs87Root :
    hypotheses_of% rind.x86_64.witness.dsa.signs87 := by trivial
#check_witness rind.x86_64.witness.dsa.signs87 using rind.x86_64.witness.dsa.signs87Root

#check_witness rind.x86_64.MlDsaPortable.montgomery_reduce_spec using rind.x86_64.witness.mlDsa.portableMontgomery
#check_witness rind.x86_64.MlDsaPortable.mldsa_caddq_spec using rind.x86_64.witness.mlDsa.portableCaddq
#check_witness rind.x86_64.MlDsaPortable.mldsa_reduce_spec using rind.x86_64.witness.mlDsa.portableReduce
#check_witness rind.x86_64.MlDsaPortable.mldsa_chknorm_spec using rind.x86_64.witness.mlDsa.portableCheckNorm
#check_witness rind.x86_64.MlDsaPortable.mldsa_decompose_32_spec using rind.x86_64.witness.mlDsa.portableDecompose32
#check_witness rind.x86_64.MlDsaPortable.mldsa_decompose_88_spec using rind.x86_64.witness.mlDsa.portableDecompose88
#check_witness rind.x86_64.MlDsaPortable.mldsa_poly_use_hint_32_spec using rind.x86_64.witness.mlDsa.portableUseHint32
#check_witness rind.x86_64.MlDsaPortable.mldsa_poly_use_hint_88_spec using rind.x86_64.witness.mlDsa.portableUseHint88
#check_witness rind.x86_64.MlDsaPortable.mldsa_polyz_unpack_17_spec using rind.x86_64.witness.mlDsa.portableUnpack17
#check_witness rind.x86_64.MlDsaPortable.mldsa_polyz_unpack_19_spec using rind.x86_64.witness.mlDsa.portableUnpack19
#check_witness rind.x86_64.MlDsaPortable.mldsa_ntt_spec using rind.x86_64.witness.mlDsa.portableNtt
#check_witness rind.x86_64.MlDsaPortable.mldsa_intt_spec using rind.x86_64.witness.mlDsa.portableIntt
#check_witness rind.x86_64.MlDsaPortable.mldsa_nttunpack_spec using rind.x86_64.witness.mlDsa.portableNttUnpack
#check_witness rind.x86_64.MlDsaPortable.mldsa_pointwise_spec using rind.x86_64.witness.mlDsa.portablePointwise
#check_witness rind.x86_64.MlDsaPortable.mldsa_pointwise_acc_spec using rind.x86_64.witness.mlDsa.portablePointwiseAcc
#check_witness rind.x86_64.MlDsaCt.ntt_ct using rind.x86_64.witness.assembly.ntt_ct
#check_witness rind.x86_64.MlDsaCt.intt_ct using rind.x86_64.witness.assembly.intt_ct
#check_witness rind.x86_64.MlDsaCt.reduce_ct using rind.x86_64.witness.assembly.reduce_ct
#check_witness rind.x86_64.MlDsaCt.pointwise_ct using rind.x86_64.witness.assembly.pointwise_ct
#check_witness rind.x86_64.MlDsaCt.pointwise_acc_l4_ct using rind.x86_64.witness.assembly.pointwise_acc_l4_ct
#check_witness rind.x86_64.MlDsaCt.pointwise_acc_l5_ct using rind.x86_64.witness.assembly.pointwise_acc_l5_ct
#check_witness rind.x86_64.MlDsaCt.pointwise_acc_l7_ct using rind.x86_64.witness.assembly.pointwise_acc_l7_ct
#check_witness rind.x86_64.MlDsaRoutines.decompose32_spec using rind.x86_64.witness.mlDsa.decompose32
#check_witness rind.x86_64.MlDsaRoutines.decompose88_spec using rind.x86_64.witness.mlDsa.decompose88
#check_witness rind.x86_64.MlDsaRoutines.useHint32_spec using rind.x86_64.witness.mlDsa.useHint32
#check_witness rind.x86_64.MlDsaRoutines.useHint88_spec using rind.x86_64.witness.mlDsa.useHint88
#check_witness rind.x86_64.MlDsaRoutines.pointwiseAcc_spec using rind.x86_64.witness.mlDsa.pointwiseAcc
#check_witness rind.x86_64.MlDsaRoutines.rej_uniform_table_spec using rind.x86_64.witness.mlDsa.rejUniformTable
#check_witness rind.x86_64.MlDsaKeygen.keygen_44 using rind.x86_64.witness.dsa.keygen44
#check_witness rind.x86_64.MlDsaKeygen.keygen_65 using rind.x86_64.witness.dsa.keygen65
#check_witness rind.x86_64.MlDsaKeygen.keygen_87 using rind.x86_64.witness.dsa.keygen87
#check_witness rind.x86_64.MlDsaKeyPair.from_seed_44 using rind.x86_64.witness.dsa.seeded44
#check_witness rind.x86_64.MlDsaKeyPair.from_seed_65 using rind.x86_64.witness.dsa.seeded65
#check_witness rind.x86_64.MlDsaKeyPair.from_seed_87 using rind.x86_64.witness.dsa.seeded87
#check_witness rind.x86_64.MlDsaKeyPair.generate_44 using rind.x86_64.witness.dsa.generateExact44
#check_witness rind.x86_64.MlDsaKeyPair.generate_65 using rind.x86_64.witness.dsa.generateExact65
#check_witness rind.x86_64.MlDsaKeyPair.generate_87 using rind.x86_64.witness.dsa.generateExact87
#check_witness rind.x86_64.MlDsaKeyPair.from_seed_44_returns using rind.x86_64.witness.dsa.fromSeed44
#check_witness rind.x86_64.MlDsaKeyPair.from_seed_65_returns using rind.x86_64.witness.dsa.fromSeed65
#check_witness rind.x86_64.MlDsaKeyPair.from_seed_87_returns using rind.x86_64.witness.dsa.fromSeed87
#check_witness rind.x86_64.MlDsaKeyPair.generate_44_returns using rind.x86_64.witness.dsa.generate44
#check_witness rind.x86_64.MlDsaKeyPair.generate_65_returns using rind.x86_64.witness.dsa.generate65
#check_witness rind.x86_64.MlDsaKeyPair.generate_87_returns using rind.x86_64.witness.dsa.generate87
#check_witness rind.x86_64.MlDsaLoad.from_secret_key_44 using rind.x86_64.witness.dsa.loadSecret44
#check_witness rind.x86_64.MlDsaLoad.from_secret_key_65 using rind.x86_64.witness.dsa.loadSecret65
#check_witness rind.x86_64.MlDsaLoad.from_secret_key_87 using rind.x86_64.witness.dsa.loadSecret87
#check_witness rind.x86_64.MlDsaLoad.from_secret_key_44_returns using rind.x86_64.witness.dsa.fromSecret44
#check_witness rind.x86_64.MlDsaLoad.from_secret_key_65_returns using rind.x86_64.witness.dsa.fromSecret65
#check_witness rind.x86_64.MlDsaLoad.from_secret_key_87_returns using rind.x86_64.witness.dsa.fromSecret87
#check_witness rind.x86_64.MlDsaLoad.keyGen_loads using rind.x86_64.witness.dsa.loadsKey
#check_witness rind.x86_64.MlDsaStream.sign_mu using rind.x86_64.witness.dsa.streamSign
#check_witness rind.x86_64.MlDsaStream.verify_mu using rind.x86_64.witness.dsa.streamVerify
#check_witness rind.x86_64.MlDsaStream.sign_eq using rind.x86_64.witness.dsa.streamSignEq
#check_witness rind.x86_64.MlDsaStream.verify_eq using rind.x86_64.witness.dsa.streamEq
#check_witness rind.x86_64.MlDsaPkcs8.from_pkcs8_44 using rind.x86_64.witness.dsa.pkcs44
#check_witness rind.x86_64.MlDsaPkcs8.from_pkcs8_65 using rind.x86_64.witness.dsa.pkcs65
#check_witness rind.x86_64.MlDsaPkcs8.from_pkcs8_87 using rind.x86_64.witness.dsa.pkcs87
#check_witness rind.x86_64.MlDsaSpki.from_spki_44 using rind.x86_64.witness.dsa.spki44
#check_witness rind.x86_64.MlDsaSpki.from_spki_65 using rind.x86_64.witness.dsa.spki65
#check_witness rind.x86_64.MlDsaSpki.from_spki_87 using rind.x86_64.witness.dsa.spki87
#check_witness rind.x86_64.MlDsaSpki.loads_der using rind.x86_64.witness.dsa.loadsDer
#check_witness rind.x86_64.MlDsaSpki.holds_verifies using rind.x86_64.witness.dsa.holdsVerifies
#check_witness rind.x86_64.MlDsaSignFips.sign_mu_44 using rind.x86_64.witness.dsa.signMuExact44
#check_witness rind.x86_64.MlDsaSignFips.sign_mu_65 using rind.x86_64.witness.dsa.signMuExact65
#check_witness rind.x86_64.MlDsaSignFips.sign_mu_87 using rind.x86_64.witness.dsa.signMuExact87
#check_witness rind.x86_64.MlDsaSignFips.sign_mu_44_returns using rind.x86_64.witness.dsa.signMuReturns44
#check_witness rind.x86_64.MlDsaSignFips.sign_mu_65_returns using rind.x86_64.witness.dsa.signMuReturns65
#check_witness rind.x86_64.MlDsaSignFips.sign_mu_87_returns using rind.x86_64.witness.dsa.signMuReturns87
#check_witness rind.x86_64.MlDsaSignApi.sign_44 using rind.x86_64.witness.dsa.signContext44
#check_witness rind.x86_64.MlDsaSignApi.sign_65 using rind.x86_64.witness.dsa.signContext65
#check_witness rind.x86_64.MlDsaSignApi.sign_87 using rind.x86_64.witness.dsa.signContext87
#check_witness rind.x86_64.MlDsaSignApi.sign_44_returns using rind.x86_64.witness.dsa.signReturns44
#check_witness rind.x86_64.MlDsaSignApi.sign_65_returns using rind.x86_64.witness.dsa.signReturns65
#check_witness rind.x86_64.MlDsaSignApi.sign_87_returns using rind.x86_64.witness.dsa.signReturns87
#check_witness rind.x86_64.MlDsaVerifyFips.verify_mu_44 using rind.x86_64.witness.dsa.verifyMu44
#check_witness rind.x86_64.MlDsaVerifyFips.verify_mu_65 using rind.x86_64.witness.dsa.verifyMu65
#check_witness rind.x86_64.MlDsaVerifyFips.verify_mu_87 using rind.x86_64.witness.dsa.verifyMu87
#check_witness rind.x86_64.MlDsaVerifyFips.verify_internal_44 using rind.x86_64.witness.dsa.internal44
#check_witness rind.x86_64.MlDsaVerifyFips.verify_internal_44_returns using rind.x86_64.witness.dsa.internalReturns44
#check_witness rind.x86_64.MlDsaVerifyFips.verify_internal_65 using rind.x86_64.witness.dsa.internal65
#check_witness rind.x86_64.MlDsaVerifyFips.verify_internal_65_returns using rind.x86_64.witness.dsa.internalReturns65
#check_witness rind.x86_64.MlDsaVerifyFips.verify_internal_87 using rind.x86_64.witness.dsa.internal87
#check_witness rind.x86_64.MlDsaVerifyFips.verify_internal_87_returns using rind.x86_64.witness.dsa.internalReturns87
#check_witness rind.x86_64.MlDsaApi.verify_44 using rind.x86_64.witness.dsa.verify44
#check_witness rind.x86_64.MlDsaApi.verify_44_returns using rind.x86_64.witness.dsa.verifyReturns44
#check_witness rind.x86_64.MlDsaApi.verify_65 using rind.x86_64.witness.dsa.verify65
#check_witness rind.x86_64.MlDsaApi.verify_65_returns using rind.x86_64.witness.dsa.verifyReturns65
#check_witness rind.x86_64.MlDsaApi.verify_87 using rind.x86_64.witness.dsa.verify87
#check_witness rind.x86_64.MlDsaApi.verify_87_returns using rind.x86_64.witness.dsa.verifyReturns87
#check_witness rind.x86_64.MlDsaApi.new_44 using rind.x86_64.witness.dsa.newKey44
#check_witness rind.x86_64.MlDsaApi.new_65 using rind.x86_64.witness.dsa.newKey65
#check_witness rind.x86_64.MlDsaApi.new_87 using rind.x86_64.witness.dsa.newKey87
#check_witness rind.x86_64.mldsa_public_key_new_panic_free using rind.x86_64.witness.dsa.newPanicFree
#check_witness rind.x86_64.mldsa_public_key_from_spki_panic_free using rind.x86_64.witness.dsa.spkiPanicFree
#check_witness rind.x86_64.mldsa44_verify_panic_free using rind.x86_64.witness.dsa.verifyReturns44
#check_witness rind.x86_64.mldsa65_verify_panic_free using rind.x86_64.witness.dsa.verifyReturns65
#check_witness rind.x86_64.mldsa87_verify_panic_free using rind.x86_64.witness.dsa.verifyReturns87
#check_witness rind.x86_64.mldsa44_stream_verify_panic_free using rind.x86_64.witness.dsa.streamSafe44
#check_witness rind.x86_64.mldsa65_stream_verify_panic_free using rind.x86_64.witness.dsa.streamSafe65
#check_witness rind.x86_64.mldsa87_stream_verify_panic_free using rind.x86_64.witness.dsa.streamSafe87
#check_witness rind.x86_64.mldsa44_from_secret_key_panic_free using rind.x86_64.witness.dsa.fromSecret44
#check_witness rind.x86_64.mldsa65_from_secret_key_panic_free using rind.x86_64.witness.dsa.fromSecret65
#check_witness rind.x86_64.mldsa87_from_secret_key_panic_free using rind.x86_64.witness.dsa.fromSecret87
#check_witness rind.x86_64.mldsa44_from_pkcs8_panic_free using rind.x86_64.witness.dsa.pkcs44
#check_witness rind.x86_64.mldsa65_from_pkcs8_panic_free using rind.x86_64.witness.dsa.pkcs65
#check_witness rind.x86_64.mldsa87_from_pkcs8_panic_free using rind.x86_64.witness.dsa.pkcs87

#check_witness rind.x86_64.MlDsaApi.context_new_spec using rind.x86_64.witness.dsa.contextNew
