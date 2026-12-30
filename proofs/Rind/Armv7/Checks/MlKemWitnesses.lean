module
import Rind.Armv7.MlKemApiWitnesses
import Rind.Armv7.WitnessMarks
import all Rind.Armv7.FunsExternal
import all Rind.FunsExternal

#check_witness rind.armv7.MlKemApi.portable_dispatch using rind.armv7.witness.kem.dispatch
#check_witness rind.armv7.MlKemApi.from_seed_fips using rind.armv7.witness.kem.fromSeed
#check_witness rind.armv7.MlKemApi.generate_fips using rind.armv7.witness.kem.generate
#check_witness rind.armv7.MlKemApi.new_fips using rind.armv7.witness.kem.newKey
#check_witness rind.armv7.MlKemApi.decapsulate_fips using rind.armv7.witness.kem.decapsulate
#check_witness rind.armv7.MlKemApi.encapsulation_key_new_fips using rind.armv7.witness.kem.newPublic
#check_witness rind.armv7.MlKemApi.encapsulate_fips using rind.armv7.witness.kem.encapsulate
#check_witness rind.armv7.MlKemApi.message_encapsulate_fips using rind.armv7.witness.kem.message
#check_witness rind.armv7.MlKemApi.to_bytes_spec using rind.armv7.witness.kem.toBytes
#check_witness rind.armv7.MlKemApi.to_seed_spec using rind.armv7.witness.kem.toSeed
#check_witness rind.armv7.MlKemApi.public_key_spec using rind.armv7.witness.kem.publicKey
#check_witness rind.armv7.MlKemApi.encapsulation_key_as_ref_spec using rind.armv7.witness.kem.keyRef
#check_witness rind.armv7.MlKemApi.ciphertext_new_spec using rind.armv7.witness.kem.ciphertextNew
#check_witness rind.armv7.MlKemApi.ciphertext_as_ref_spec using rind.armv7.witness.kem.cipherRef
#check_witness rind.armv7.MlKemApi.shared_secret_as_ref_spec using rind.armv7.witness.kem.secretRef
#check_witness rind.armv7.mlkem_ciphertext_new_panic_free using rind.armv7.witness.kem.ciphertextNew
#check_witness rind.armv7.mlkem_encapsulation_key_new_panic_free using rind.armv7.witness.kem.loadSafe
#check_witness rind.armv7.mlkem_decapsulation_key_new_panic_free using rind.armv7.witness.kem.loadSafe
#check_witness rind.armv7.mlkem_decapsulate_panic_free using rind.armv7.witness.kem.decapsulateSafe
