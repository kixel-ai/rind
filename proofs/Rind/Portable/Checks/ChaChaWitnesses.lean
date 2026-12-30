module
import Rind.Portable.ChaChaWitnesses
import Rind.Portable.WitnessMarks
import Rind.Portable.X25519Agreement
import all Rind.FunsExternal
import all Rind.Portable.FunsExternal

#check_witness rind.portable.chacha20_new using rind.portable.witness.chachaKey
#check_witness rind.portable.chacha20_mask using rind.portable.witness.mask
#check_witness rind.portable.x25519_shared_secret using rind.portable.witness.bytes32
