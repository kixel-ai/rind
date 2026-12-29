module
import Rind.Armv7.KdfWitnesses
import Rind.Armv7.WitnessMarks
import all Rind.Armv7.FunsExternal
import all Rind.FunsExternal

#check_witness rind.armv7.kdf.salt_extract_spec using rind.armv7.witness.extract
#check_witness rind.armv7.kdf.prk_fill_spec using rind.armv7.witness.prk
#check_witness rind.armv7.kdf.hkdf_fill using rind.armv7.witness.expand
#check_witness rind.armv7.kdf.expand_hmac_spec using rind.armv7.witness.expandHmac
#check_witness rind.armv7.kdf.prk_new_fill using rind.armv7.witness.newPrk
