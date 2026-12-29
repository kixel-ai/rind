module
import Rind.Aarch64.AssemblyWitnesses
import Rind.Aarch64.WitnessMarks
import all Rind.Aarch64.FunsExternal
import all Rind.FunsExternal

#check_witness rind.aarch64.bignumEq.constant_time using rind.aarch64.witness.assembly.bignum_eq_constant_time
#check_witness rind.aarch64.bignumCmpLt.constant_time using rind.aarch64.witness.assembly.bignum_cmp_lt_constant_time
#check_witness rind.aarch64.bignumMux.constant_time using rind.aarch64.witness.assembly.bignum_mux_constant_time
#check_witness rind.aarch64.bignumModAdd.constant_time using rind.aarch64.witness.assembly.bignum_modadd_constant_time
#check_witness rind.aarch64.bignumModSub.constant_time using rind.aarch64.witness.assembly.bignum_modsub_constant_time
#check_witness rind.aarch64.bignumDemont.constant_time using rind.aarch64.witness.assembly.bignum_demont_constant_time
#check_witness rind.aarch64.bignumMontmul.constant_time using rind.aarch64.witness.assembly.bignum_montmul_constant_time
#check_witness rind.aarch64.bignumModinv.constant_time using rind.aarch64.witness.assembly.bignum_modinv_constant_time
