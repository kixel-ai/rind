module
import Rind.Aarch64.AssemblyWitnesses
import Rind.Aarch64.MlKemApiWitnesses
import Rind.Aarch64.MlKemPolyWitnesses
import Rind.Aarch64.MlKemWitnesses
import Rind.Aarch64.PanicFree
import Rind.Aarch64.VgMlKem768Ct
import Rind.Aarch64.WitnessMarks
import all Rind.Aarch64.FunsExternal
import all Rind.FunsExternal

open rind.aarch64

#check_witness rind.aarch64.MlKemCompress.d4_constant_time using rind.aarch64.witness.assembly.d4_constant_time
#check_witness rind.aarch64.MlKemCompress.d5_constant_time using rind.aarch64.witness.assembly.d5_constant_time
#check_witness rind.aarch64.MlKemCompress.d10_constant_time using rind.aarch64.witness.assembly.d10_constant_time
#check_witness rind.aarch64.MlKemCompress.d11_constant_time using rind.aarch64.witness.assembly.d11_constant_time
#check_witness rind.aarch64.MlKemCoding.decompress_spec using rind.aarch64.witness.mlkemDecompress
#check_witness rind.aarch64.MlKemCoding.to_message_bits_spec using rind.aarch64.witness.mlkemToMessage
#check_witness rind.aarch64.MlKemCoding.sample_cbd2_spec using rind.aarch64.witness.mlkemCbd2
#check_witness rind.aarch64.MlKemCoding.sample_cbd3_spec using rind.aarch64.witness.mlkemCbd3
#check_witness rind.aarch64.MlKemGeneric.mlkem_frombytes_spec using rind.aarch64.witness.mlkemFromBytes
#check_witness rind.aarch64.MlKemPke.kpke_decrypt_fips using rind.aarch64.witness.mlkemDecrypt
#check_witness rind.aarch64.MlKemCbd.sample_poly_cbd_spec using rind.aarch64.witness.mlkemSample
#check_witness rind.aarch64.MlKemEncrypt.kpke_encrypt_fips using rind.aarch64.witness.mlkemEncrypt with [mlkem_rej_uniform_vartime_generated]
#check_witness rind.aarch64.MlKemSample.decoded_new_spec using rind.aarch64.witness.mlkemDecoded
#check_witness rind.aarch64.MlKemKeygen.kpke_keygen_fips using rind.aarch64.witness.mlkemKpkeKeygen
#check_witness rind.aarch64.MlKemKem.encaps_rind_fips using rind.aarch64.witness.mlkemEncapsRind with [mlkem_rej_uniform_vartime_generated]
#check_witness rind.aarch64.MlKemKem.decaps_rind_fips using rind.aarch64.witness.mlkemDecapsRind with [mlkem_rej_uniform_vartime_generated]
#check_witness rind.aarch64.MlKemKem.decaps_mitigated_fips using rind.aarch64.witness.mlkemDecaps with [mlkem_rej_uniform_vartime_generated]
#check_witness rind.aarch64.MlKemKem.encaps_mitigated_fips using rind.aarch64.witness.mlkemEncap
#check_witness rind.aarch64.MlKemKem.parse_mitigated_fips using rind.aarch64.witness.mlkemParse
#check_witness rind.aarch64.MlKemDecapKey.from_bytes_mitigated_fips using rind.aarch64.witness.mlkemDecapLoad
#check_witness rind.aarch64.MlKemDecapKey.parse_mitigated_fips using rind.aarch64.witness.mlkemDecapParse
#check_witness rind.aarch64.MlKemDecapKey.keygen_mitigated_fips using rind.aarch64.witness.mlkemKeygen
#check_witness rind.aarch64.MlKemDecapKey.decaps_undecoded_fips using rind.aarch64.witness.kem.undecoded
#check_witness rind.aarch64.MlKemDecapKey.decaps_parsed_fips using rind.aarch64.witness.mlkemDecapsParsed
#check_witness rind.aarch64.MlKemDecapKey.encode_spec using rind.aarch64.witness.kem.encode
#check_witness rind.aarch64.MlKemApi.from_seed_fips using rind.aarch64.witness.kem.fromSeed
#check_witness rind.aarch64.MlKemApi.generate_fips using rind.aarch64.witness.kem.generate
#check_witness rind.aarch64.MlKemApi.decapsulate_fips using rind.aarch64.witness.kem.decapsulate
#check_witness rind.aarch64.MlKemApi.new_fips using rind.aarch64.witness.kem.newKey
#check_witness rind.aarch64.MlKemApi.encapsulation_key_new_fips using rind.aarch64.witness.kem.newPublic
#check_witness rind.aarch64.MlKemApi.encapsulate_fips using rind.aarch64.witness.kem.encapsulate
#check_witness rind.aarch64.MlKemApi.message_encapsulate_fips using rind.aarch64.witness.kem.message
#check_witness rind.aarch64.MlKemPoly.to_bytes_spec using rind.aarch64.witness.mlkemToBytes
#check_witness rind.aarch64.MlKemPoly.inverse_ntt_spec using rind.aarch64.witness.mlkemInverseNtt
#check_witness rind.aarch64.MlKemPoly.reduce_in_place_spec using rind.aarch64.witness.mlkemReduce
#check_witness rind.aarch64.MlKemPoly.add1_spec using rind.aarch64.witness.mlkemAdd
#check_witness rind.aarch64.MlKemRoutines.mlkem_tomont_spec using rind.aarch64.witness.mlkemToMont
#check_witness rind.aarch64.MlKemRoutines.mlkem_compress_d10_spec using rind.aarch64.witness.mlkemCompress10
#check_witness rind.aarch64.MlKemRoutines.mlkem_compress_d4_spec using rind.aarch64.witness.mlkemCompress4
#check_witness rind.aarch64.vg_mlkem768_encaps_x2_sha3_keccak_sha3_ct using rind.aarch64.vg_mlkem768_encaps_x2_sha3_keccak_sha3_ct.witness
#check_witness rind.aarch64.vg_mlkem768_encaps_h_x2_sha3_keccak_sha3_ct using rind.aarch64.vg_mlkem768_encaps_h_x2_sha3_keccak_sha3_ct.witness
#check_witness rind.aarch64.vg_mlkem768_check_ek_ct using rind.aarch64.vg_mlkem768_check_ek_ct.witness
#check_witness rind.aarch64.mlkem_ciphertext_new_panic_free using rind.aarch64.witness.kem.ciphertextNew
#check_witness rind.aarch64.mlkem_encapsulation_key_new_panic_free using rind.aarch64.witness.kem.newPublic
#check_witness rind.aarch64.mlkem_decapsulation_key_new_panic_free using rind.aarch64.witness.kem.newKey
