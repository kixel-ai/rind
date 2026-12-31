module
import Rind.Portable.ChaCha20StreamApi
import Rind.Portable.ChaChaWitnesses
import Rind.Portable.WitnessMarks
import Rind.Portable.X25519Agreement
import all Rind.FunsExternal
import all Rind.Portable.FunsExternal

#check_witness rind.portable.chacha20_apply_keystream using rind.portable.witness.chachaCipherApi
#check_witness rind.portable.chacha20_stream using rind.portable.witness.chachaStream
#check_witness rind.portable.chacha20_stream_apply_spec using rind.portable.witness.chachaStreamApply
#check_witness rind.portable.chacha20_stream_wiped using rind.portable.witness.chachaStreamWiped
#check_witness rind.portable.chacha20_new using rind.portable.witness.chachaKey
#check_witness rind.portable.chacha20_mask using rind.portable.witness.mask
#check_witness rind.portable.x25519_shared_secret using rind.portable.witness.bytes32
