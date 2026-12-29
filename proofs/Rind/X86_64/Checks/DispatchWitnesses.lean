module
import Rind.X86_64.DispatchWitnesses
import Rind.X86_64.WitnessMarks
import all Rind.FunsExternal
import all Rind.X86_64.FunsExternal

#check_witness Rind.X86_64.CopyRow.correct using rind.x86_64.witness.rowCopy
#check_witness Rind.X86_64.CopyRow.constantTime using rind.x86_64.witness.rowCopyCt
#check_witness rind.x86_64.bignum_aff_point_select_p256_spec using rind.x86_64.witness.p256Select
#check_witness rind.x86_64.bignum_aff_point_select_p384_spec using rind.x86_64.witness.p384Select
#check_witness rind.x86_64.bignum_aff_point_select_p521_spec using rind.x86_64.witness.p521Select
#check_witness rind.x86_64.bignum_aff_point_select_p384_rows16 using rind.x86_64.witness.p384Select16
#check_witness rind.x86_64.P256Base.first_row using rind.x86_64.witness.p256FirstRow
#check_witness rind.x86_64.P256Base.jac_base_multiply_spec using rind.x86_64.witness.p256JacBase
#check_witness rind.x86_64.P256Base.base_multiply_spec using rind.x86_64.witness.p256Base
