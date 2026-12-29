module
import Rind.Portable.MlKemApiWitnesses
import Rind.Portable.WitnessMarks
import all Rind.FunsExternal
import all Rind.Portable.FunsExternal

#check_witness rind.portable.MlKemApi.portable_dispatch using rind.portable.witness.kem.dispatch
#check_witness rind.portable.MlKemApi.from_seed_fips using rind.portable.witness.kem.fromSeed
#check_witness rind.portable.MlKemApi.generate_fips using rind.portable.witness.kem.generate
#check_witness rind.portable.MlKemApi.new_fips using rind.portable.witness.kem.newKey
#check_witness rind.portable.MlKemApi.decapsulate_fips using rind.portable.witness.kem.decapsulate
#check_witness rind.portable.MlKemApi.encapsulation_key_new_fips using rind.portable.witness.kem.newPublic
#check_witness rind.portable.MlKemApi.encapsulate_fips using rind.portable.witness.kem.encapsulate
#check_witness rind.portable.MlKemApi.message_encapsulate_fips using rind.portable.witness.kem.message
#check_witness rind.portable.MlKemApi.to_bytes_spec using rind.portable.witness.kem.toBytes
#check_witness rind.portable.MlKemApi.to_seed_spec using rind.portable.witness.kem.toSeed
#check_witness rind.portable.MlKemApi.public_key_spec using rind.portable.witness.kem.publicKey
#check_witness rind.portable.MlKemApi.encapsulation_key_as_ref_spec using rind.portable.witness.kem.keyRef
#check_witness rind.portable.MlKemApi.ciphertext_new_spec using rind.portable.witness.kem.ciphertextNew
#check_witness rind.portable.MlKemApi.ciphertext_as_ref_spec using rind.portable.witness.kem.cipherRef
#check_witness rind.portable.MlKemApi.shared_secret_as_ref_spec using rind.portable.witness.kem.secretRef
#check_witness rind.portable.mlkem_ciphertext_new_panic_free using rind.portable.witness.kem.ciphertextNew
#check_witness rind.portable.mlkem_encapsulation_key_new_panic_free using rind.portable.witness.kem.loadSafe
#check_witness rind.portable.mlkem_decapsulation_key_new_panic_free using rind.portable.witness.kem.loadSafe
#check_witness rind.portable.mlkem_decapsulate_panic_free using rind.portable.witness.kem.decapsulateSafe
