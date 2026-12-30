module
import Rind.Portable.PanicFree
import Rind.Portable.WitnessMarks
import Rind.Portable.XWingWitnesses
import all Rind.FunsExternal
import all Rind.Portable.FunsExternal

open rind.portable

#check_witness rind.portable.XWingApi.keygen using rind.portable.witness.xwingApi.generate
#check_witness rind.portable.XWingApi.from_seed using rind.portable.witness.xwingApi.fromSeed
#check_witness rind.portable.XWingApi.parse_encapsulation_key using rind.portable.witness.xwingApi.parse
#check_witness rind.portable.XWingApi.encapsulate using rind.portable.witness.xwingApi.encapsulate
#check_witness rind.portable.XWingApi.decapsulate using rind.portable.witness.xwingApi.decapsulate
  with [fiat_25519_carry_spec, fiat_25519_opp_spec]
#check_witness rind.portable.XWingApi.from_seed_panic_free using rind.portable.witness.xwingApi.fromSeed
#check_witness rind.portable.XWingApi.encapsulation_key_new_panic_free using rind.portable.witness.xwingApi.parse
#check_witness rind.portable.XWingApi.decapsulate_panic_free using rind.portable.witness.xwingApi.decapsulate
  with [fiat_25519_carry_spec, fiat_25519_opp_spec]
#check_witness rind.portable.XWing.ciphertext_new using rind.portable.witness.xwingApi.ciphertext
#check_witness rind.portable.xwing_ciphertext_new_panic_free using rind.portable.witness.xwingApi.ciphertext
