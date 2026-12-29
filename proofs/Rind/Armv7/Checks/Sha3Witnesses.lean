module
import Rind.Armv7.Sha3Witnesses
import Rind.Armv7.WitnessMarks
import all Rind.Armv7.FunsExternal
import all Rind.FunsExternal

#check_witness rind.armv7.sha3_family_digest using rind.armv7.witness.sha3Digest
#check_witness rind.armv7.sha3_family_context using rind.armv7.witness.sha3Context
#check_witness rind.armv7.sha3_family_finish_reset using rind.armv7.witness.sha3FinishReset
#check_witness rind.armv7.sha3Family_fips202 using rind.witness.noArguments
#check_witness rind.armv7.sponge_new_spec using rind.armv7.witness.spongeNew
#check_witness rind.armv7.sponge_absorb_spec using rind.armv7.witness.absorb
#check_witness rind.armv7.sponge_finish_spec using rind.armv7.witness.spongeFinish
#check_witness rind.armv7.squeezing_squeeze_spec using rind.armv7.witness.squeeze
#check_witness rind.armv7.shake128x4_new_spec using rind.armv7.witness.shake128New
#check_witness rind.armv7.shake128x4_squeeze_spec using rind.armv7.witness.shake128Squeeze
#check_witness rind.armv7.shake256_batch_spec using rind.armv7.witness.shake256Batch
