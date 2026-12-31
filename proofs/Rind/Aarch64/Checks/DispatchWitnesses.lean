module
import Rind.Aarch64.DispatchWitnesses
import Rind.Aarch64.WitnessMarks
import all Rind.Aarch64.FunsExternal
import all Rind.FunsExternal

#check_witness rind.aarch64.bignum_aff_point_select_p384_spec using rind.aarch64.witness.p384Select
#check_witness rind.aarch64.bignum_aff_point_select_p521_spec using rind.aarch64.witness.p521Select
