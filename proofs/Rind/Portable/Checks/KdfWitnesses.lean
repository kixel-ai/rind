module
import Rind.Portable.KdfWitnesses
import Rind.Portable.WitnessMarks
import all Rind.FunsExternal
import all Rind.Portable.FunsExternal

#check_witness rind.portable.kdf.prk_fill_spec using rind.portable.witness.prk
#check_witness rind.portable.kdf.hkdf_fill using rind.portable.witness.expand
#check_witness rind.portable.kdf.expand_hmac_spec using rind.portable.witness.expandHmac
#check_witness rind.portable.kdf.prk_new_fill using rind.portable.witness.newPrk
#check_witness rind.portable.kdf.secret_new_spec using rind.portable.witness.secretNew
#check_witness rind.portable.kdf.derive_spec using rind.portable.witness.derive
#check_witness rind.portable.kdf.verify_spec using rind.portable.witness.derive
